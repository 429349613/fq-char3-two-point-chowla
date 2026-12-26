#!/usr/bin/env python3
"""Strict standard-library validator for the Goldbach literature archive.

Usage (from repository root):
    python3 -B -I literature/scripts/validate_literature.py
    python3 -B -I literature/scripts/validate_literature.py --skip-large-zips

Zero third-party dependencies; requires Python 3.10+.
Exits 0 when all 7 invariants pass, and 1 otherwise.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any
from urllib.parse import unquote, urlparse

# ---------------------------------------------------------------------------
# Controlled vocabularies & canonical constants
# ---------------------------------------------------------------------------

REQUIRED_TOP_LEVEL_KEYS = frozenset(
    {
        "schema_version",
        "as_of_date",
        "repository",
        "baseline_release",
        "coverage_summary",
        "entries",
    }
)

VALID_ID_NAMESPACES = frozenset(
    {
        "arXiv",
        "hexagon",
        "zenodo",
        "doi",
        "github",
        "goldbach_tech",
    }
)

VALID_DOMAINS = frozenset(
    {
        "fq_char2",
        "fq_char3",
        "fq_odd",
        "fq_general",
        "z_binary",
        "z_ternary",
        "z_chen_almost_prime",
        "z_exceptional_set",
        "z_linnik_additive",
        "z_sieve_parity",
        "z_primes_ap",
        "z_chowla_mobius",
        "z_kloosterman_automorphic",
        "z_grh_zero_density",
        "lean_formalization",
        "computational",
    }
)

VALID_STATUSES = frozenset(
    {
        "active",
        "withdrawn",
        "superseded",
        "erratum_noted",
        "flagged_unrefereed",
    }
)

VALID_EPISTEMIC_TIERS = frozenset(
    {
        "PR",
        "LEAN_UNCOND",
        "LEAN_COND",
        "PP",
        "PY_CERT",
        "COMPUTATIONAL",
        "OBSTRUCTION",
        "WITHDRAWN",
    }
)

VALID_VERIFICATION_DEPTHS = frozenset(
    {
        "statement",
        "abstract",
        "metadata",
        "reproduced",
        "lean_audited",
    }
)

VALID_RELATIONS = frozenset(
    {
        "in_repo_primary",
        "in_repo_companion",
        "sibling_repo",
        "direct_competitor",
        "foundational_input",
        "external_frontier",
        "formalization_ecosystem",
        "obstruction_reference",
        "retraction_firewall",
    }
)

VALID_OPEN_FRONTIERS = frozenset({"OF-1", "OF-2", "OF-3", "OF-4"})
EXPECTED_FRONTIER_IDS = ("OF-1", "OF-2", "OF-3", "OF-4")
EXPECTED_FIREWALL_IDS = tuple(f"FW-{i:02d}" for i in range(1, 18))

RE_BIB_KEY = re.compile(r"^[A-Za-z][A-Za-z0-9_-]+$")
RE_ENTRY_ID = re.compile(
    r"^(arXiv|hexagon|zenodo|doi|github|goldbach_tech):[^\s]+$"
)
RE_ALIAS = re.compile(r"^[a-zA-Z_]+:[^\s]+$")
RE_ENTRY_DATE = re.compile(r"^(\d{4})(?:-(\d{2})(?:-(\d{2}))?)?$")
RE_AS_OF_DATE = re.compile(r"^\d{4}-\d{2}-\d{2}")
RE_FIREWALL_ID = re.compile(r"^FW-(0[1-9]|1[0-7])$")

# Protected v0.6.0 artifacts recorded in
# paper/all-finite-fields-twin-goldbach/SUBMITTED.md (2026-12-23 receipt v4).
# Tuple fields: (relative_path, expected_sha256, is_large_zip)
PROTECTED_V060_ARTIFACTS: tuple[tuple[str, str, bool], ...] = (
    (
        "paper/all-finite-fields-twin-goldbach/main.tex",
        "818c432eaedcb2bf47f0cb8acda2cbae30ad31bd099cd2dc880e6d85fbf4af55",
        False,
    ),
    (
        "paper/all-finite-fields-twin-goldbach/refs.bib",
        "e4bb384ed898dd0492ea085552a4a734209f0954ef7ed86467d513b4f452a46f",
        False,
    ),
    (
        "paper/all-finite-fields-twin-goldbach/main.pdf",
        "9a561824aa207ee7b530d64069813155c982cc469b8895983aca147bd38e9095",
        False,
    ),
    (
        "paper/all-finite-fields-twin-goldbach/main_zh.pdf",
        "09b4b12fa9911b88f741beda65e0df9d94385251a1e8feb7e78753d6215566c7",
        False,
    ),
    (
        "paper/all-finite-fields-twin-goldbach/FullPaper11.zip",
        "84ce9321e07aa0f2b26f4df4f87c77d8fd8946d7f01fa5f6eb586ae0406d94dd",
        True,
    ),
    (
        "paper/all-finite-fields-twin-goldbach/AdditionalProofs.zip",
        "b3acf170716cf95c77c88e7f20193a8ad48ed2331fb8ba64e59b1f5b83600d5f",
        True,
    ),
)

SUBMITTED_MD_REL = "paper/all-finite-fields-twin-goldbach/SUBMITTED.md"

SURVEY_05_REL = "surveys/05_open_frontiers_and_fq_z_bridge.md"
SURVEY_06_REL = "surveys/06_obstructions_errata_retractions.md"


# ---------------------------------------------------------------------------
# Hygiene patterns (constructed dynamically so this validator itself stays
# completely free of literal local paths or token prefixes)
# ---------------------------------------------------------------------------

def _build_hygiene_patterns() -> tuple[tuple[str, re.Pattern[str]], ...]:
    bs = chr(92)  # single backslash
    bs_re = bs * 2  # regex literal backslash
    bs2_re = bs * 4  # regex literal double-backslash
    latex_cmds = (
        "mathbb|mathcal|mathfrak|mathrm|mathbf|mathsf|mathtt|operatorname|"
        "text|to|mapsto|in|notin|subset|subseteq|supset|equiv|approx|sim|"
        "le|leq|ge|geq|ne|neq|cdot|cdots|ldots|dots|times|pm|mp|frac|sum|"
        "prod|int|log|ln|exp|lim|sup|inf|max|min|deg|gcd|mod|pmod|bmod|"
        "alpha|beta|gamma|delta|epsilon|varepsilon|zeta|eta|theta|vartheta|"
        "iota|kappa|lambda|mu|nu|xi|pi|rho|sigma|tau|phi|varphi|chi|psi|"
        "omega|Gamma|Delta|Theta|Lambda|Xi|Pi|Sigma|Phi|Psi|Omega|ell|"
        "infty|partial|nabla|forall|exists|neg|land|lor|implies|iff|"
        "langle|rangle|left|right|quad|qquad"
    )
    return (
        (
            "Unix home directory path",
            re.compile("/" + "(?:h" + "ome|U" + "sers)/"),
        ),
        (
            "Local file URI scheme",
            re.compile("f" + "ile:///"),
        ),
        (
            "Windows escaped drive path",
            re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:" + bs2_re),
        ),
        (
            "Windows C-drive local path",
            re.compile(
                r"(?<![A-Za-z0-9_])C:"
                + bs_re
                + rf"(?!(?:{latex_cmds})(?![A-Za-z])|\s|$)"
            ),
        ),
        (
            "Windows drive directory path",
            re.compile(
                r"(?<![A-Za-z0-9_])[A-Za-z]:"
                + bs_re
                + r"(?:Users|Windows|Program|AppData|Desktop|Documents|"
                + r"Temp|tmp|work|dev|src|repos|projects)",
                re.IGNORECASE,
            ),
        ),
        (
            "GitHub personal access token",
            re.compile("(?:gh" + "[pousr]_|github_pat_)[A-Za-z0-9_]{20,}"),
        ),
        (
            "API secret key (sk-*)",
            re.compile("sk" + "-(?:proj-|ant-)?[A-Za-z0-9_-]{24,}"),
        ),
        (
            "Google API key",
            re.compile("AI" + "za[0-9A-Za-z_-]{35}"),
        ),
        (
            "AWS access key ID",
            re.compile("AK" + "IA[0-9A-Z]{16}"),
        ),
        (
            "Slack token",
            re.compile("xo" + "x[baprs]-[0-9A-Za-z-]{10,}"),
        ),
        (
            "HuggingFace token",
            re.compile("hf" + "_[A-Za-z0-9]{20,}"),
        ),
        (
            "PEM private key header",
            re.compile(
                "-----BEG" + "IN (?:RSA |EC |OPENSSH |DSA |PGP )?PRIVATE KEY-----"
            ),
        ),
        (
            "Bearer credential token",
            re.compile("Bear" + "er [A-Za-z0-9._~+/-]{28,}=*"),
        ),
    )


HYGIENE_PATTERNS = _build_hygiene_patterns()


# ---------------------------------------------------------------------------
# Lightweight stdlib JSON Schema checker (Draft 2020-12 / Draft-07 subset)
# ---------------------------------------------------------------------------

def _resolve_json_pointer(root: dict[str, Any], ref: str) -> dict[str, Any] | None:
    if not ref.startswith("#/"):
        return None
    node: Any = root
    for raw_part in ref[2:].split("/"):
        part = raw_part.replace("~1", "/").replace("~0", "~")
        if isinstance(node, dict) and part in node:
            node = node[part]
        else:
            return None
    return node if isinstance(node, dict) else None


def _matches_json_type(value: Any, expected: str) -> bool:
    if expected == "object":
        return isinstance(value, dict)
    if expected == "array":
        return isinstance(value, list)
    if expected == "string":
        return isinstance(value, str)
    if expected == "boolean":
        return isinstance(value, bool)
    if expected == "null":
        return value is None
    if expected == "integer":
        return isinstance(value, int) and not isinstance(value, bool)
    if expected == "number":
        return isinstance(value, (int, float)) and not isinstance(value, bool)
    return True


def _validate_against_schema(
    instance: Any,
    schema: Any,
    root_schema: dict[str, Any],
    path: str,
    errors: list[str],
) -> None:
    if isinstance(schema, bool):
        if not schema:
            errors.append(f"schema({path}): value disallowed by false schema")
        return
    if not isinstance(schema, dict):
        return

    if "$ref" in schema and isinstance(schema["$ref"], str):
        target = _resolve_json_pointer(root_schema, schema["$ref"])
        if target is None:
            errors.append(f"schema({path}): unresolvable $ref {schema['$ref']!r}")
        else:
            _validate_against_schema(instance, target, root_schema, path, errors)

    if "type" in schema:
        expected_types = (
            [schema["type"]] if isinstance(schema["type"], str) else schema["type"]
        )
        if isinstance(expected_types, list) and not any(
            _matches_json_type(instance, t) for t in expected_types
        ):
            errors.append(
                f"schema({path}): expected type {expected_types}, "
                f"got {type(instance).__name__}"
            )
            return

    if "const" in schema and instance != schema["const"]:
        errors.append(f"schema({path}): expected const {schema['const']!r}")

    if "enum" in schema and isinstance(schema["enum"], list):
        if instance not in schema["enum"]:
            errors.append(f"schema({path}): value {instance!r} not in enum")

    if isinstance(instance, str):
        if "minLength" in schema and len(instance) < schema["minLength"]:
            errors.append(
                f"schema({path}): string length {len(instance)} < "
                f"minLength {schema['minLength']}"
            )
        if "maxLength" in schema and len(instance) > schema["maxLength"]:
            errors.append(
                f"schema({path}): string length {len(instance)} > "
                f"maxLength {schema['maxLength']}"
            )
        if "pattern" in schema and isinstance(schema["pattern"], str):
            try:
                if re.search(schema["pattern"], instance) is None:
                    errors.append(
                        f"schema({path}): value {instance!r} does not match "
                        f"pattern {schema['pattern']!r}"
                    )
            except re.error:
                pass

    if isinstance(instance, (int, float)) and not isinstance(instance, bool):
        if "minimum" in schema and instance < schema["minimum"]:
            errors.append(
                f"schema({path}): {instance} < minimum {schema['minimum']}"
            )
        if "maximum" in schema and instance > schema["maximum"]:
            errors.append(
                f"schema({path}): {instance} > maximum {schema['maximum']}"
            )
        if "exclusiveMinimum" in schema and instance <= schema["exclusiveMinimum"]:
            errors.append(
                f"schema({path}): {instance} <= exclusiveMinimum "
                f"{schema['exclusiveMinimum']}"
            )
        if "exclusiveMaximum" in schema and instance >= schema["exclusiveMaximum"]:
            errors.append(
                f"schema({path}): {instance} >= exclusiveMaximum "
                f"{schema['exclusiveMaximum']}"
            )

    if isinstance(instance, list):
        if "minItems" in schema and len(instance) < schema["minItems"]:
            errors.append(
                f"schema({path}): array length {len(instance)} < "
                f"minItems {schema['minItems']}"
            )
        if "maxItems" in schema and len(instance) > schema["maxItems"]:
            errors.append(
                f"schema({path}): array length {len(instance)} > "
                f"maxItems {schema['maxItems']}"
            )
        if schema.get("uniqueItems"):
            seen_items: list[Any] = []
            for item in instance:
                if item in seen_items:
                    errors.append(f"schema({path}): duplicate item {item!r}")
                    break
                seen_items.append(item)
        if "items" in schema and isinstance(schema["items"], (dict, bool)):
            for idx, item in enumerate(instance):
                _validate_against_schema(
                    item, schema["items"], root_schema, f"{path}[{idx}]", errors
                )

    if isinstance(instance, dict):
        required = schema.get("required")
        if isinstance(required, list):
            for req_key in required:
                if req_key not in instance:
                    errors.append(
                        f"schema({path}): missing required property {req_key!r}"
                    )
        properties = schema.get("properties")
        prop_dict = properties if isinstance(properties, dict) else {}
        for k, v in instance.items():
            if k in prop_dict:
                _validate_against_schema(
                    v, prop_dict[k], root_schema, f"{path}.{k}", errors
                )
            elif "additionalProperties" in schema:
                add_prop = schema["additionalProperties"]
                if add_prop is False:
                    errors.append(
                        f"schema({path}): unexpected additional property {k!r}"
                    )
                elif isinstance(add_prop, dict):
                    _validate_against_schema(
                        v, add_prop, root_schema, f"{path}.{k}", errors
                    )

    if "allOf" in schema and isinstance(schema["allOf"], list):
        for sub in schema["allOf"]:
            _validate_against_schema(instance, sub, root_schema, path, errors)

    if "anyOf" in schema and isinstance(schema["anyOf"], list):
        matched_any = False
        for sub in schema["anyOf"]:
            sub_err: list[str] = []
            _validate_against_schema(instance, sub, root_schema, path, sub_err)
            if not sub_err:
                matched_any = True
                break
        if not matched_any:
            errors.append(f"schema({path}): did not satisfy anyOf constraint")

    if "oneOf" in schema and isinstance(schema["oneOf"], list):
        match_count = 0
        for sub in schema["oneOf"]:
            sub_err = []
            _validate_against_schema(instance, sub, root_schema, path, sub_err)
            if not sub_err:
                match_count += 1
        if match_count != 1:
            errors.append(
                f"schema({path}): expected 1 match for oneOf, got {match_count}"
            )

    if "if" in schema and isinstance(schema["if"], dict):
        cond_err: list[str] = []
        _validate_against_schema(instance, schema["if"], root_schema, path, cond_err)
        if not cond_err:
            if "then" in schema:
                _validate_against_schema(
                    instance, schema["then"], root_schema, path, errors
                )
        elif "else" in schema:
            _validate_against_schema(
                instance, schema["else"], root_schema, path, errors
            )


# ---------------------------------------------------------------------------
# Helpers for file discovery, BibTeX parsing, and Markdown link extraction
# ---------------------------------------------------------------------------

def _iter_literature_files(lit_dir: Path) -> list[Path]:
    if not lit_dir.is_dir():
        return []
    files: list[Path] = []
    for path in sorted(lit_dir.rglob("*")):
        if not path.is_file():
            continue
        if "__pycache__" in path.parts or path.suffix == ".pyc":
            continue
        files.append(path)
    return files


def _read_utf8_lf(path: Path, rel_label: str, errors: list[str]) -> str | None:
    try:
        raw = path.read_bytes()
    except OSError as exc:
        errors.append(f"{rel_label}: cannot read file ({exc})")
        return None
    if b"\r\n" in raw:
        errors.append(f"{rel_label}: contains CRLF (\\r\\n) line endings; LF required")
    elif b"\r" in raw:
        errors.append(f"{rel_label}: contains bare CR (\\r) line endings; LF required")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        errors.append(f"{rel_label}: invalid UTF-8 ({exc})")
        return None


def _parse_bibtex(text: str, rel_label: str) -> tuple[list[str], list[str]]:
    """Parse @type{key, entries and verify balanced braces across the file."""
    errors: list[str] = []
    keys: list[str] = []
    seen_keys: dict[str, int] = {}

    n = len(text)
    i = 0
    line = 1
    brace_stack: list[int] = []  # line numbers of open '{'

    while i < n:
        ch = text[i]

        if ch == "\n":
            line += 1
            i += 1
            continue

        # At top level (depth 0), '%' starts a BibTeX line comment.
        if not brace_stack and ch == "%":
            nl = text.find("\n", i)
            if nl == -1:
                break
            i = nl + 1
            line += 1
            continue

        # Backslash escape: consume '\' and next character (handles \\, \{, \}, \").
        if ch == "\\" and i + 1 < n:
            if text[i + 1] == "\n":
                line += 1
            i += 2
            continue

        # Top-level '@' starts a BibTeX entry or directive.
        if not brace_stack and ch == "@":
            entry_line = line
            m = re.match(r"@([A-Za-z]+)([ \t\n]*)", text[i:])
            if not m:
                errors.append(f"{rel_label}:{entry_line}: malformed '@' entry header")
                i += 1
                continue
            entry_type = m.group(1).lower()
            ws = m.group(2)
            line += ws.count("\n")
            i += m.end()

            if i >= n:
                errors.append(
                    f"{rel_label}:{entry_line}: unexpected EOF after @{m.group(1)}"
                )
                break

            # Special BibTeX directives (@comment, @preamble, @string) carry no cite key.
            if entry_type in {"comment", "preamble", "string"}:
                continue

            if text[i] != "{":
                errors.append(
                    f"{rel_label}:{entry_line}: @{m.group(1)} must use "
                    f"'{{key,' syntax (found {text[i]!r})"
                )
                continue

            # Consume opening '{' of entry.
            brace_stack.append(line)
            i += 1

            # Skip whitespace before citation key.
            while i < n and text[i] in " \t\n":
                if text[i] == "\n":
                    line += 1
                i += 1

            # Capture citation key up to ','.
            key_start = i
            while i < n and text[i] not in ",{}\n":
                i += 1
            raw_key = text[key_start:i].strip()

            if i >= n or text[i] != ",":
                errors.append(
                    f"{rel_label}:{entry_line}: @{m.group(1)} entry missing "
                    f"comma after key {raw_key!r}"
                )
                continue

            if not raw_key:
                errors.append(
                    f"{rel_label}:{entry_line}: @{m.group(1)} entry has empty key"
                )
            elif any(c.isspace() for c in raw_key):
                errors.append(
                    f"{rel_label}:{entry_line}: @{m.group(1)} key contains "
                    f"whitespace: {raw_key!r}"
                )
            else:
                if raw_key in seen_keys:
                    errors.append(
                        f"{rel_label}:{entry_line}: duplicate BibTeX key "
                        f"{raw_key!r} (first seen at line {seen_keys[raw_key]})"
                    )
                else:
                    seen_keys[raw_key] = entry_line
                    keys.append(raw_key)

            # Consume ',' and continue scanning inside entry (depth 1).
            i += 1
            continue

        if ch == "{":
            brace_stack.append(line)
            i += 1
            continue

        if ch == "}":
            if not brace_stack:
                errors.append(f"{rel_label}:{line}: unmatched closing brace '}}'")
            else:
                brace_stack.pop()
            i += 1
            continue

        i += 1

    if brace_stack:
        sample = ", ".join(str(ln) for ln in brace_stack[:5])
        suffix = "..." if len(brace_stack) > 5 else ""
        errors.append(
            f"{rel_label}: {len(brace_stack)} unclosed '{{' brace(s) "
            f"(opened at line(s): {sample}{suffix})"
        )

    return keys, errors


def _mask_inline_code_spans(line: str) -> str:
    """Replace CommonMark inline code spans with placeholder 'CODE'."""
    out: list[str] = []
    n = len(line)
    i = 0
    while i < n:
        if line[i] == "`":
            j = i
            while j < n and line[j] == "`":
                j += 1
            tick_len = j - i
            # Find matching closing backtick run of exact length tick_len.
            k = j
            found = -1
            while k < n:
                if line[k] == "`":
                    m = k
                    while m < n and line[m] == "`":
                        m += 1
                    if m - k == tick_len:
                        found = m
                        break
                    k = m
                else:
                    k += 1
            if found != -1:
                out.append("CODE")
                i = found
                continue
            out.append(line[i:j])
            i = j
        else:
            out.append(line[i])
            i += 1
    return "".join(out)


RE_INLINE_MATH = re.compile(r"(?<!\\)\$(?!\s)(?:\\.|[^$\\])+(?<!\s)(?<!\\)\$")
RE_DISPLAY_MATH_INLINE = re.compile(r"(?<!\\)\$\$(?:\\.|[^$])+\$\$")
RE_FENCE_OPEN = re.compile(r"^[ ]{0,3}(`{3,}|~{3,})")
RE_REF_LINK_DEF = re.compile(r"^[ ]{0,3}\[([^\]]+)\]:[ \t]*<?([^\s>]+)>?")


def _extract_markdown_links(text: str) -> list[tuple[int, str]]:
    """Extract (line_no, raw_target) links from Markdown, skipping code & math."""
    links: list[tuple[int, str]] = []
    in_fence_char: str | None = None
    in_fence_len = 0
    in_display_math = False

    for line_no, raw_line in enumerate(text.splitlines(), start=1):
        # Track fenced code blocks (``` or ~~~).
        if in_fence_char is not None:
            close_pat = re.match(
                rf"^[ ]{{0,3}}{re.escape(in_fence_char)}{{{in_fence_len},}}[ \t]*$",
                raw_line,
            )
            if close_pat:
                in_fence_char = None
                in_fence_len = 0
            continue

        fence_m = RE_FENCE_OPEN.match(raw_line)
        if fence_m:
            fence_str = fence_m.group(1)
            in_fence_char = fence_str[0]
            in_fence_len = len(fence_str)
            continue

        # Track multi-line $$ display math blocks.
        stripped = raw_line.strip()
        if stripped == "$$":
            in_display_math = not in_display_math
            continue
        if in_display_math:
            continue

        # Mask inline code spans first, then inline/display math spans.
        masked = _mask_inline_code_spans(raw_line)
        masked = RE_DISPLAY_MATH_INLINE.sub("MATH", masked)
        masked = RE_INLINE_MATH.sub("MATH", masked)

        # Check reference-style link definitions: [label]: target
        ref_m = RE_REF_LINK_DEF.match(masked)
        if ref_m:
            links.append((line_no, ref_m.group(2)))
            continue

        # Scan inline links: [...](target)
        n = len(masked)
        i = 0
        while i < n:
            if masked[i] == "]" and i + 1 < n and masked[i + 1] == "(":
                # Ignore escaped closing bracket '\]'.
                bs_count = 0
                b_idx = i - 1
                while b_idx >= 0 and masked[b_idx] == "\\":
                    bs_count += 1
                    b_idx -= 1
                if bs_count % 2 == 1:
                    i += 2
                    continue
                # Confirm there is an unescaped '[' earlier on this line.
                if "[" not in masked[:i]:
                    i += 2
                    continue
                j = i + 2
                while j < n and masked[j] in " \t":
                    j += 1
                if j >= n:
                    break
                if masked[j] == "<":
                    end_gt = masked.find(">", j + 1)
                    if end_gt != -1:
                        target = masked[j + 1 : end_gt].strip()
                        links.append((line_no, target))
                        close_p = masked.find(")", end_gt + 1)
                        i = close_p + 1 if close_p != -1 else end_gt + 1
                        continue
                # Parse balanced parentheses until closing ')'.
                start = j
                depth = 1
                while j < n and depth > 0:
                    if masked[j] == "\\" and j + 1 < n:
                        j += 2
                        continue
                    if masked[j] == "(":
                        depth += 1
                    elif masked[j] == ")":
                        depth -= 1
                        if depth == 0:
                            break
                    j += 1
                if depth == 0:
                    raw_inside = masked[start:j].strip()
                    # Strip optional Markdown link title after whitespace.
                    target = raw_inside.split(None, 1)[0] if raw_inside else ""
                    links.append((line_no, target))
                    i = j + 1
                    continue
            i += 1

    return links


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while chunk := fh.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# The 7 validation checks
# ---------------------------------------------------------------------------

def check_1_required_files_and_encoding(
    repo_root: Path, lit_dir: Path
) -> tuple[list[str], dict[str, str], str]:
    """Invariant 1: Required files exist, valid UTF-8, LF line endings."""
    errors: list[str] = []
    contents: dict[str, str] = {}

    if not lit_dir.is_dir():
        errors.append("literature/: directory does not exist")
        return errors, contents, "0 files checked"

    required_fixed = [
        "README.md",
        "index.json",
        "bibliography.bib",
        "schema/index.schema.json",
    ]
    for rel in required_fixed:
        p = lit_dir / rel
        if not p.is_file():
            errors.append(f"literature/{rel}: required file missing")

    surveys_dir = lit_dir / "surveys"
    if not surveys_dir.is_dir():
        errors.append("literature/surveys/: required directory missing")
    else:
        for num in range(1, 7):
            pattern = f"0{num}_*.md"
            matches = sorted(surveys_dir.glob(pattern))
            if not matches:
                errors.append(
                    f"literature/surveys/{pattern}: required survey file missing"
                )
            elif len(matches) > 1:
                names = ", ".join(m.name for m in matches)
                errors.append(
                    f"literature/surveys/{pattern}: expected 1 survey, found "
                    f"{len(matches)} ({names})"
                )

    all_files = _iter_literature_files(lit_dir)
    for fpath in all_files:
        rel_from_lit = fpath.relative_to(lit_dir).as_posix()
        rel_from_repo = fpath.relative_to(repo_root).as_posix()
        text = _read_utf8_lf(fpath, rel_from_repo, errors)
        if text is not None:
            contents[rel_from_lit] = text

    # Ensure schema/index.schema.json parses as valid JSON object.
    schema_text = contents.get("schema/index.schema.json")
    if schema_text is not None:
        try:
            schema_obj = json.loads(schema_text)
            if not isinstance(schema_obj, dict):
                errors.append(
                    "literature/schema/index.schema.json: top-level must be a JSON object"
                )
        except json.JSONDecodeError as exc:
            errors.append(
                f"literature/schema/index.schema.json: invalid JSON ({exc})"
            )

    detail = f"{len(all_files)} files checked"
    return errors, contents, detail


def check_2_index_json(
    lit_dir: Path, contents: dict[str, str]
) -> tuple[list[str], list[str], str]:
    """Invariant 2: Strict index.json validation matching schema & logical rules."""
    errors: list[str] = []
    json_bib_keys: list[str] = []

    raw_index = contents.get("index.json")
    if raw_index is None:
        errors.append("literature/index.json: missing or unreadable")
        return errors, json_bib_keys, "skipped (missing index.json)"

    try:
        data = json.loads(raw_index)
    except json.JSONDecodeError as exc:
        errors.append(f"literature/index.json: invalid JSON ({exc})")
        return errors, json_bib_keys, "invalid JSON"

    if not isinstance(data, dict):
        errors.append("literature/index.json: top-level JSON value must be an object")
        return errors, json_bib_keys, "invalid root type"

    # Cross-check against schema/index.schema.json if readable.
    raw_schema = contents.get("schema/index.schema.json")
    if raw_schema is not None:
        try:
            schema_obj = json.loads(raw_schema)
            if isinstance(schema_obj, dict):
                _validate_against_schema(data, schema_obj, schema_obj, "$", errors)
        except json.JSONDecodeError:
            pass

    # Top-level required keys.
    missing_top = sorted(REQUIRED_TOP_LEVEL_KEYS - set(data.keys()))
    for key in missing_top:
        errors.append(f"index.json: missing required top-level key {key!r}")

    for str_key in ("schema_version", "repository"):
        if str_key in data:
            val = data[str_key]
            if not isinstance(val, str) or not val.strip():
                errors.append(f"index.json.{str_key}: must be a non-empty string")

    if "as_of_date" in data:
        aod = data["as_of_date"]
        if not isinstance(aod, str) or not RE_AS_OF_DATE.match(aod):
            errors.append(
                f"index.json.as_of_date: must be an ISO date/timestamp string "
                f"(got {aod!r})"
            )

    if "baseline_release" in data:
        br = data["baseline_release"]
        if isinstance(br, str):
            if not br.strip():
                errors.append("index.json.baseline_release: must be non-empty")
        elif isinstance(br, dict):
            if not br:
                errors.append("index.json.baseline_release: object must be non-empty")
        else:
            errors.append(
                "index.json.baseline_release: must be a non-empty string or object"
            )

    if "coverage_summary" in data:
        cs = data["coverage_summary"]
        if not isinstance(cs, (dict, str)) or not cs:
            errors.append(
                "index.json.coverage_summary: must be a non-empty object or string"
            )

    entries = data.get("entries")
    if not isinstance(entries, list) or len(entries) == 0:
        errors.append("index.json.entries: must be a non-empty list")
        return errors, json_bib_keys, "0 entries"

    lit_resolved = lit_dir.resolve()
    seen_ids: dict[str, int] = {}
    seen_bib_keys: dict[str, int] = {}
    ordered_ids: list[str] = []

    for idx, entry in enumerate(entries):
        ctx = f"entries[{idx}]"
        if not isinstance(entry, dict):
            errors.append(f"index.json.{ctx}: entry must be a JSON object")
            continue

        entry_id = entry.get("id")
        if isinstance(entry_id, str) and entry_id:
            ctx = f"entries[{idx}]({entry_id})"

        # bib_key
        bib_key = entry.get("bib_key")
        if not isinstance(bib_key, str) or not RE_BIB_KEY.fullmatch(bib_key):
            errors.append(
                f"{ctx}.bib_key: must match ^[A-Za-z][A-Za-z0-9_-]+$ "
                f"(got {bib_key!r})"
            )
        else:
            if bib_key in seen_bib_keys:
                errors.append(
                    f"{ctx}.bib_key: duplicate bib_key {bib_key!r} "
                    f"(first seen at entries[{seen_bib_keys[bib_key]}])"
                )
            else:
                seen_bib_keys[bib_key] = idx
                json_bib_keys.append(bib_key)

        # id
        id_valid = isinstance(entry_id, str) and bool(RE_ENTRY_ID.fullmatch(entry_id))
        if not id_valid:
            errors.append(
                f"{ctx}.id: must match "
                f"^(arXiv|hexagon|zenodo|doi|github|goldbach_tech):[^\\s]+$ "
                f"(got {entry_id!r})"
            )
        else:
            assert isinstance(entry_id, str)
            ordered_ids.append(entry_id)
            if entry_id in seen_ids:
                errors.append(
                    f"{ctx}.id: duplicate id {entry_id!r} "
                    f"(first seen at entries[{seen_ids[entry_id]}])"
                )
            else:
                seen_ids[entry_id] = idx

        # id_namespace
        id_ns = entry.get("id_namespace")
        if not isinstance(id_ns, str) or id_ns not in VALID_ID_NAMESPACES:
            errors.append(
                f"{ctx}.id_namespace: must be one of {sorted(VALID_ID_NAMESPACES)} "
                f"(got {id_ns!r})"
            )
        elif id_valid:
            assert isinstance(entry_id, str)
            prefix = entry_id.split(":", 1)[0]
            if id_ns != prefix:
                errors.append(
                    f"{ctx}.id_namespace: {id_ns!r} does not match id prefix "
                    f"{prefix!r}"
                )

        # url
        url = entry.get("url")
        url_valid = (
            isinstance(url, str)
            and url.startswith("https://")
            and len(url) > len("https://")
            and not any(ch.isspace() for ch in url)
        )
        if not url_valid:
            errors.append(
                f"{ctx}.url: must be a non-empty https:// URL without whitespace "
                f"(got {url!r})"
            )

        # Namespace <-> URL separation firewall
        if url_valid:
            assert isinstance(url, str)
            host = (urlparse(url).hostname or "").lower()
            url_lower = url.lower()
            is_arxiv_id = id_ns == "arXiv" or (
                isinstance(entry_id, str) and entry_id.startswith("arXiv:")
            )
            is_hexagon_id = id_ns == "hexagon" or (
                isinstance(entry_id, str) and entry_id.startswith("hexagon:")
            )
            if is_arxiv_id and (
                host == "hexagonmath.org"
                or host.endswith(".hexagonmath.org")
                or "hexagonmath.org" in url_lower
            ):
                errors.append(
                    f"{ctx}: namespace violation — arXiv ID paired with "
                    f"hexagonmath.org URL ({url!r})"
                )
            if is_hexagon_id and (
                host == "arxiv.org"
                or host.endswith(".arxiv.org")
                or "arxiv.org" in url_lower
            ):
                errors.append(
                    f"{ctx}: namespace violation — hexagon ID paired with "
                    f"arxiv.org URL ({url!r})"
                )

        # aliases
        aliases = entry.get("aliases")
        if not isinstance(aliases, list):
            errors.append(f"{ctx}.aliases: must be a list of strings")
        else:
            for a_idx, alias in enumerate(aliases):
                if not isinstance(alias, str) or not RE_ALIAS.fullmatch(alias):
                    errors.append(
                        f"{ctx}.aliases[{a_idx}]: must match ^[a-zA-Z_]+:[^\\s]+$ "
                        f"(got {alias!r})"
                    )

        # authors
        authors = entry.get("authors")
        if not isinstance(authors, list) or len(authors) == 0:
            errors.append(f"{ctx}.authors: must be a non-empty list of strings")
        else:
            for a_idx, author in enumerate(authors):
                if not isinstance(author, str) or not author.strip():
                    errors.append(
                        f"{ctx}.authors[{a_idx}]: must be a non-empty string"
                    )

        # title, hypotheses, summary
        for text_field in ("title", "hypotheses", "summary"):
            val = entry.get(text_field)
            if not isinstance(val, str) or not val.strip():
                errors.append(f"{ctx}.{text_field}: must be a non-empty string")

        # date
        date_val = entry.get("date")
        if not isinstance(date_val, str):
            errors.append(f"{ctx}.date: must be a string (got {date_val!r})")
        else:
            dm = RE_ENTRY_DATE.fullmatch(date_val)
            if not dm:
                errors.append(
                    f"{ctx}.date: must match ^\\d{{4}}(-\\d{{2}}(-\\d{{2}})?)?$ "
                    f"(got {date_val!r})"
                )
            else:
                if dm.group(2) is not None:
                    month = int(dm.group(2))
                    if not (1 <= month <= 12):
                        errors.append(f"{ctx}.date: invalid month in {date_val!r}")
                if dm.group(3) is not None:
                    day = int(dm.group(3))
                    if not (1 <= day <= 31):
                        errors.append(f"{ctx}.date: invalid day in {date_val!r}")

        # domain
        domain = entry.get("domain")
        if not isinstance(domain, list) or len(domain) == 0:
            errors.append(f"{ctx}.domain: must be a non-empty list")
        else:
            for d_idx, dom in enumerate(domain):
                if not isinstance(dom, str) or dom not in VALID_DOMAINS:
                    errors.append(
                        f"{ctx}.domain[{d_idx}]: invalid domain {dom!r}"
                    )

        # status, epistemic_tier, verification_depth, relation_to_repo
        status = entry.get("status")
        if not isinstance(status, str) or status not in VALID_STATUSES:
            errors.append(
                f"{ctx}.status: must be one of {sorted(VALID_STATUSES)} "
                f"(got {status!r})"
            )

        tier = entry.get("epistemic_tier")
        if not isinstance(tier, str) or tier not in VALID_EPISTEMIC_TIERS:
            errors.append(
                f"{ctx}.epistemic_tier: must be one of "
                f"{sorted(VALID_EPISTEMIC_TIERS)} (got {tier!r})"
            )

        # Biconditional withdrawn sanity check
        if status == "withdrawn" and tier != "WITHDRAWN":
            errors.append(
                f"{ctx}: status is 'withdrawn' so epistemic_tier MUST be "
                f"'WITHDRAWN' (got {tier!r})"
            )
        if tier == "WITHDRAWN" and status != "withdrawn":
            errors.append(
                f"{ctx}: epistemic_tier is 'WITHDRAWN' so status MUST be "
                f"'withdrawn' (got {status!r})"
            )

        vdepth = entry.get("verification_depth")
        if not isinstance(vdepth, str) or vdepth not in VALID_VERIFICATION_DEPTHS:
            errors.append(
                f"{ctx}.verification_depth: must be one of "
                f"{sorted(VALID_VERIFICATION_DEPTHS)} (got {vdepth!r})"
            )

        relation = entry.get("relation_to_repo")
        if not isinstance(relation, str) or relation not in VALID_RELATIONS:
            errors.append(
                f"{ctx}.relation_to_repo: must be one of "
                f"{sorted(VALID_RELATIONS)} (got {relation!r})"
            )

        # open_frontiers
        frontiers = entry.get("open_frontiers")
        if not isinstance(frontiers, list):
            errors.append(f"{ctx}.open_frontiers: must be a list")
        else:
            for f_idx, of_id in enumerate(frontiers):
                if not isinstance(of_id, str) or of_id not in VALID_OPEN_FRONTIERS:
                    errors.append(
                        f"{ctx}.open_frontiers[{f_idx}]: invalid frontier "
                        f"{of_id!r} (allowed: OF-1..OF-4)"
                    )

        # firewall_ids
        fw_ids = entry.get("firewall_ids")
        if not isinstance(fw_ids, list):
            errors.append(f"{ctx}.firewall_ids: must be a list")
        else:
            for fw_idx, fw_id in enumerate(fw_ids):
                if not isinstance(fw_id, str) or not RE_FIREWALL_ID.fullmatch(fw_id):
                    errors.append(
                        f"{ctx}.firewall_ids[{fw_idx}]: must match "
                        f"^FW-(0[1-9]|1[0-7])$ (got {fw_id!r})"
                    )

        # survey_refs
        survey_refs = entry.get("survey_refs")
        if not isinstance(survey_refs, list) or len(survey_refs) == 0:
            errors.append(f"{ctx}.survey_refs: must be a non-empty list")
        else:
            for s_idx, ref in enumerate(survey_refs):
                if not isinstance(ref, str) or not ref.strip():
                    errors.append(
                        f"{ctx}.survey_refs[{s_idx}]: must be a non-empty string"
                    )
                    continue
                path_part = ref.split("#", 1)[0]
                if (
                    not path_part
                    or path_part.startswith("/")
                    or re.match(r"^[A-Za-z]:", path_part)
                ):
                    errors.append(
                        f"{ctx}.survey_refs[{s_idx}]: must be a relative path "
                        f"under literature/ (got {ref!r})"
                    )
                    continue
                resolved = (lit_dir / path_part).resolve()
                if not resolved.is_relative_to(lit_resolved):
                    errors.append(
                        f"{ctx}.survey_refs[{s_idx}]: path escapes literature/ "
                        f"({ref!r})"
                    )
                elif not resolved.is_file():
                    errors.append(
                        f"{ctx}.survey_refs[{s_idx}]: target does not exist "
                        f"under literature/ ({ref!r})"
                    )

    # Check lexicographical sorting of entries by id.
    for i in range(1, len(ordered_ids)):
        if ordered_ids[i - 1] > ordered_ids[i]:
            errors.append(
                f"index.json.entries: not sorted lexicographically by id at "
                f"position {i} ({ordered_ids[i - 1]!r} > {ordered_ids[i]!r})"
            )

    detail = f"{len(entries)} entries validated"
    return errors, json_bib_keys, detail


def check_3_bibtex_parity(
    contents: dict[str, str], json_bib_keys: list[str]
) -> tuple[list[str], str]:
    """Invariant 3: 1-to-1 BibTeX <-> index.json parity and balanced braces."""
    errors: list[str] = []
    bib_text = contents.get("bibliography.bib")
    if bib_text is None:
        errors.append("literature/bibliography.bib: missing or unreadable")
        return errors, "skipped (missing bibliography.bib)"

    bib_keys, parse_errors = _parse_bibtex(bib_text, "literature/bibliography.bib")
    errors.extend(parse_errors)

    bib_set = set(bib_keys)
    json_set = set(json_bib_keys)

    missing_in_bib = sorted(json_set - bib_set)
    extra_in_bib = sorted(bib_set - json_set)

    for key in missing_in_bib:
        errors.append(
            f"BibTeX parity: key {key!r} present in index.json but missing in "
            f"bibliography.bib"
        )
    for key in extra_in_bib:
        errors.append(
            f"BibTeX parity: key {key!r} present in bibliography.bib but missing "
            f"in index.json"
        )

    detail = (
        f"{len(bib_keys)} BibTeX keys vs {len(json_bib_keys)} index.json keys"
    )
    return errors, detail


def check_4_frontier_and_firewall_integrity(
    contents: dict[str, str],
) -> tuple[list[str], str]:
    """Invariant 4: OF-1..OF-4 in survey 05 and FW-01..FW-17 in survey 06."""
    errors: list[str] = []

    text_05 = contents.get(SURVEY_05_REL)
    found_of = 0
    if text_05 is None:
        errors.append(f"literature/{SURVEY_05_REL}: missing or unreadable")
    else:
        for of_id in EXPECTED_FRONTIER_IDS:
            pat = re.compile(
                rf"(?<![A-Za-z0-9_-]){re.escape(of_id)}(?![A-Za-z0-9])"
            )
            if pat.search(text_05):
                found_of += 1
            else:
                errors.append(
                    f"literature/{SURVEY_05_REL}: missing required frontier "
                    f"identifier {of_id}"
                )

    text_06 = contents.get(SURVEY_06_REL)
    found_fw = 0
    if text_06 is None:
        errors.append(f"literature/{SURVEY_06_REL}: missing or unreadable")
    else:
        for fw_id in EXPECTED_FIREWALL_IDS:
            pat = re.compile(
                rf"(?<![A-Za-z0-9_-]){re.escape(fw_id)}(?![A-Za-z0-9])"
            )
            if pat.search(text_06):
                found_fw += 1
            else:
                errors.append(
                    f"literature/{SURVEY_06_REL}: missing required firewall "
                    f"identifier {fw_id}"
                )

    detail = (
        f"OF {found_of}/{len(EXPECTED_FRONTIER_IDS)}, "
        f"FW {found_fw}/{len(EXPECTED_FIREWALL_IDS)}"
    )
    return errors, detail


def check_5_markdown_links(
    repo_root: Path, lit_dir: Path, contents: dict[str, str]
) -> tuple[list[str], str]:
    """Invariant 5: Every relative Markdown link under literature/ resolves inside repo."""
    errors: list[str] = []
    repo_resolved = repo_root.resolve()
    md_count = 0
    rel_links_checked = 0

    for rel_from_lit, text in sorted(contents.items()):
        if not rel_from_lit.endswith(".md"):
            continue
        md_count += 1
        md_path = lit_dir / rel_from_lit
        md_label = f"literature/{rel_from_lit}"

        for line_no, raw_target in _extract_markdown_links(text):
            low = raw_target.lower()
            if (
                low.startswith("http://")
                or low.startswith("https://")
                or low.startswith("mailto:")
                or raw_target.startswith("#")
            ):
                continue

            if not raw_target:
                errors.append(f"{md_label}:{line_no}: empty Markdown link target")
                continue

            if low.startswith("file:"):
                errors.append(
                    f"{md_label}:{line_no}: forbidden file URI link ({raw_target!r})"
                )
                continue

            rel_links_checked += 1
            path_part = unquote(raw_target.split("#", 1)[0].split("?", 1)[0])
            if not path_part:
                continue

            if path_part.startswith("/") or re.match(r"^[A-Za-z]:", path_part):
                errors.append(
                    f"{md_label}:{line_no}: absolute path not allowed in Markdown "
                    f"link ({raw_target!r})"
                )
                continue

            resolved = (md_path.parent / path_part).resolve()
            if not resolved.is_relative_to(repo_resolved):
                errors.append(
                    f"{md_label}:{line_no}: relative link escapes repository root "
                    f"({raw_target!r})"
                )
            elif not resolved.exists():
                errors.append(
                    f"{md_label}:{line_no}: broken relative link ({raw_target!r})"
                )

    detail = f"{rel_links_checked} relative links across {md_count} markdown files"
    return errors, detail


def check_6_zero_pii_and_local_paths(
    contents: dict[str, str],
) -> tuple[list[str], str]:
    """Invariant 6: Zero local filesystem paths or leaked credential tokens."""
    errors: list[str] = []
    for rel_from_lit, text in sorted(contents.items()):
        file_label = f"literature/{rel_from_lit}"
        for line_no, line in enumerate(text.splitlines(), start=1):
            for desc, pattern in HYGIENE_PATTERNS:
                m = pattern.search(line)
                if m:
                    snippet = m.group(0)
                    if len(snippet) > 32:
                        snippet = snippet[:16] + "..."
                    errors.append(
                        f"{file_label}:{line_no}: forbidden {desc} matched "
                        f"({snippet!r})"
                    )

    detail = f"{len(contents)} files scanned"
    return errors, detail


def check_7_protected_v060_artifacts(
    repo_root: Path, skip_large_zips: bool
) -> tuple[list[str], str]:
    """Invariant 7: Verify immutable v0.6.0 artifact SHA-256 hashes match SUBMITTED.md."""
    errors: list[str] = []
    checked = 0
    skipped = 0

    submitted_path = repo_root / SUBMITTED_MD_REL
    submitted_text: str | None = None
    if not submitted_path.is_file():
        errors.append(f"{SUBMITTED_MD_REL}: missing receipt file")
    else:
        try:
            submitted_text = submitted_path.read_text(encoding="utf-8")
        except OSError as exc:
            errors.append(f"{SUBMITTED_MD_REL}: unreadable ({exc})")

    for rel_path, expected_sha, is_large_zip in PROTECTED_V060_ARTIFACTS:
        artifact_path = repo_root / rel_path
        if submitted_text is not None and expected_sha not in submitted_text:
            errors.append(
                f"{SUBMITTED_MD_REL}: expected v0.6.0 SHA-256 {expected_sha} for "
                f"{rel_path} not found in receipt"
            )
        if not artifact_path.is_file():
            errors.append(f"{rel_path}: protected v0.6.0 artifact missing")
            continue
        if skip_large_zips and is_large_zip:
            skipped += 1
            continue
        actual_sha = _sha256_file(artifact_path)
        checked += 1
        if actual_sha != expected_sha:
            errors.append(
                f"{rel_path}: SHA-256 mismatch (expected {expected_sha}, "
                f"got {actual_sha})"
            )

    total = len(PROTECTED_V060_ARTIFACTS)
    if skipped:
        detail = f"{checked}/{total} digests verified ({skipped} large zips skipped)"
    else:
        detail = f"{checked}/{total} digests verified"
    return errors, detail


# ---------------------------------------------------------------------------
# CLI entrypoint
# ---------------------------------------------------------------------------

def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Validate literature archive invariants, BibTeX parity, link "
            "hygiene, zero-PII hygiene, and immutable v0.6.0 artifact SHA-256 "
            "digests."
        )
    )
    parser.add_argument(
        "--skip-large-zips",
        action="store_true",
        help=(
            "Skip SHA-256 hashing of FullPaper11.zip and AdditionalProofs.zip "
            "(still verifies file presence and remaining v0.6.0 digests)."
        ),
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Optional override for repository root (defaults to script ancestor).",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.repo_root is not None:
        repo_root = args.repo_root.resolve()
    else:
        repo_root = Path(__file__).resolve().parent.parent.parent
    lit_dir = repo_root / "literature"

    err1, contents, detail1 = check_1_required_files_and_encoding(repo_root, lit_dir)
    err2, json_bib_keys, detail2 = check_2_index_json(lit_dir, contents)
    err3, detail3 = check_3_bibtex_parity(contents, json_bib_keys)
    err4, detail4 = check_4_frontier_and_firewall_integrity(contents)
    err5, detail5 = check_5_markdown_links(repo_root, lit_dir, contents)
    err6, detail6 = check_6_zero_pii_and_local_paths(contents)
    err7, detail7 = check_7_protected_v060_artifacts(
        repo_root, skip_large_zips=args.skip_large_zips
    )

    results: list[tuple[str, list[str], str]] = [
        ("1. Required files, UTF-8 & LF hygiene", err1, detail1),
        ("2. index.json schema & logical invariants", err2, detail2),
        ("3. BibTeX <-> index.json 1-to-1 parity", err3, detail3),
        ("4. Frontier (OF-1..4) & Firewall (FW-01..17) integrity", err4, detail4),
        ("5. Relative Markdown link hygiene", err5, detail5),
        ("6. Zero-PII & zero-local-path hygiene", err6, detail6),
        ("7. Protected v0.6.0 artifact SHA-256", err7, detail7),
    ]

    print("Literature Archive Validation Summary")
    print("=====================================")
    passed_checks = 0
    total_errors = 0
    for title, errs, detail in results:
        status = "PASS" if not errs else "FAIL"
        if not errs:
            passed_checks += 1
        total_errors += len(errs)
        print(f"[{status}] {title:<54} ({detail})")
        for msg in errs:
            print(f"       - {msg}")

    overall = "PASS" if total_errors == 0 else "FAIL"
    print("")
    print(
        f"OVERALL: {overall} "
        f"({passed_checks}/{len(results)} checks passed, {total_errors} errors)"
    )
    return 0 if total_errors == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
