# Reproducing the formal proofs

Changlong Du, Zihao Shen and Haoyu Wang

*On Twin Primes and Goldbach Representations over Finite Fields*

[English paper](main.pdf) · [中文论文](main_zh.pdf) · [Claim ledger](claim_ledger.md) · [Release v0.6.0](https://github.com/429349613/fq-char3-two-point-chowla/releases/tag/v0.6.0)

## Theorem 1.1

[FullPaper11.zip](FullPaper11.zip) contains the Lean sources, dependency manifests, proof map, audit logs, verification scripts and licenses. Its SHA-256 digest is `84ce9321e07aa0f2b26f4df4f87c77d8fd8946d7f01fa5f6eb586ae0406d94dd`.

Start with `src/Paper11.lean`. The complete statement in `src/Readback11.lean` spells out all the counting functions, Euler factors, suprema, limits and quantifiers. The formal theorem has the following signature.

```lean
theorem Article.theorem_1_1 (F : Type*) [Field F] [Fintype F] : Article.Theorem11 F
```

The source snapshot in `notes/reference-11.tex.txt` records the statement used in the comparison. The theorem environment and numerical macros are unchanged in this edition. The correspondence is as follows.

| Part | What to check | Entry files under `src/` |
|---|---|---|
| (1) | Both uniform limits in characteristic two, including the adjacent-degree normalization | `UnifiedEven23.lean`, `EvenCount23.lean` |
| (2) | All powers of three, all unit slopes and all admissible nonzero shifts | `RealThree.lean` |
| (3) | The stated large odd orders and 625 | `Large20.lean` |
| (4) | General relative error, the elementary error bound and the eight-box lower bound | `AllFieldsQuant.lean`, `Statement11.lean` |
| (4) | The refinements for powers of five and seven | `AllFive.lean`, `AllSeven.lean` |
| Final conclusion | A single threshold for both types of representation at each fixed field | `AllFieldsExist.lean` and `Paper11.lean` |
| Remark 1.2 | The exceptional list contains 189 orders and the stated exact limit holds outside it | `TinyOrders.lean` and `OrderConsequences23.lean` |

The archive proves the stated bounds. In particular, a stronger lower bound implies the displayed eight-box lower bound, and the argument for powers of seven uses different weights. For the 189 orders the theorem gives a relative error bound and uniform existence. The exact limit on the whole list is a separate question.

## Source rebuild and axiom audit

Use Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The compiler and the Mathlib build are external dependencies. From the repository root, set up the pinned dependencies once. A prepared checkout with the same package revisions can be used directly.

```powershell
Set-Location lean
lake exe cache get
$packages = (Resolve-Path -LiteralPath .lake/packages).Path
$lean = (Get-Command lean.exe).Source
Set-Location ..
$paper = (Resolve-Path -LiteralPath paper/all-finite-fields-twin-goldbach).Path
```

Extract the two archives to a short, empty working directory. The commands below use Python 3.14 and PowerShell. Adjust `--jobs` to the available memory. On other platforms use the corresponding Lean and Python 3.14 executables.

```powershell
$work = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $work | Out-Null
Expand-Archive -LiteralPath "$paper/FullPaper11.zip" -DestinationPath $work
Expand-Archive -LiteralPath "$paper/AdditionalProofs.zip" -DestinationPath $work
Set-Location -LiteralPath "$work/FullPaper11"
$build = Join-Path $work 'fresh'
py -3.14 -B parallel_recheck.py --lean $lean --packages $packages --build $build --jobs 4
py -3.14 -B check_export23.py --lean $lean --packages $packages --build $build
py -3.14 -B check_example729.py --lean $lean --packages $packages --build $build
py -3.14 -B checks/run.py
```

The source replay builds 2,223 modules plus the audit module. The receipt in `checks/source-replay.json` records the build and its warnings. The 77,539 declarations counted by the axiom audit belong to the imported project modules. This count includes generated proof declarations. The table of dependencies in `proof-paths.json` separately records the declarations reached by the main proof.

The audit found only `propext`, `Classical.choice` and `Quot.sound`. No executable use of `sorry`, `admit`, `native_decide` or a custom axiom was found in the 2,224 sources. The independent export passed the default Lean kernel check in a fresh environment. See `audit.log`, `replay-audit.log` and `checks/leanchecker.log`. The separate specialization `Article.Verified.shift_one_729` applies the characteristic-three theorem at slope and shift one.

## Additional results

The [Lemma 3.2 supplement](lemma32/) and [AdditionalProofs.zip](AdditionalProofs.zip) reuse the build just produced. They can be checked independently of each other. Each script verifies its source hashes, compiles the additional sources with warnings treated as errors and audits their dependencies.

```powershell
Set-Location -LiteralPath $work
py -3.14 -B "$paper/lemma32/check.py" --lean $lean --packages $packages --build $build --out "$work/lemma32-check"
py -3.14 -B "$paper/lemma32/check_finite.py"
py -3.14 -B AdditionalProofs/check.py --lean $lean --packages $packages --build $build --out "$work/additional-check" --jobs 4
```

The first supplement proves the fixed-product averaged moment estimates. The second gives the four-margin deletion, the hyperbola estimates, the entire $6/7$ strip and the limiting deletion proportion $10217/19551$. It contains 218 modules including the final audit, which checked 3,059 additional declarations with no nonstandard axioms. It does not derive the full operator estimate in Theorem 6.8(3) for arbitrary input vectors. See the separate README inside that archive.

The repository's [conditional assembly](../../lean/OddTwin/Core/UnifiedMainTheoremClosure.lean) records hypotheses for a different proof. The [v3 component archive](OddTwin-Lean436-verification.zip) remains available for the earlier audit. Their counts are independent of the main proof audit.

## Exact finite checks

The [script checksums](scripts/SHA256SUMS) use LF line endings. The [execution record](finite-checks.json) distinguishes the fourteen paper scripts from the seventeen checks in the main proof package. To exercise the paper scripts with no optional packages, run the following commands after setting `$paper` as above.

```powershell
Set-Location -LiteralPath "$paper/scripts"
foreach ($file in Get-ChildItem -File -Filter 'verify_*.py') {
    $arguments = @($file.FullName)
    if ($file.Name -eq 'verify_s309_hyperbola_oracle.py') {
        $arguments += @('--out', (Join-Path $work 'hyperbola.json'))
    }
    py -3.14 -B @arguments
    if ($LASTEXITCODE -ne 0) { throw "Verification failed for $($file.Name)" }
}
```

The twelve original scripts also support `--reverse`. The two additional scripts check the characteristic-specific grid and finite reflection identities. The scripts test finite statements. The asymptotic arguments require proofs.
