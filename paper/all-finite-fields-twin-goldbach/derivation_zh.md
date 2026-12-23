# 全体固定有限域 $\mathbb{F}_q[T]$ 上的一致孪生素数与二元哥德巴赫问题：统一推导与审计手稿

> **新版复核说明**　定理 1.1 的四项结论和统一存在性已在 Lean 4.36.0 中验证。见[复编说明](VERIFICATION.md)和[逐项清单](claim_ledger.md)。以下推导保留研究时的论证路径。引理 3.2 以[新版正文](main_zh.pdf)为准，固定乘积同余和高位后，在内部平衡类上估计 $q^{-b-2z}\sum_c S_c$。命题 3.3 对 $D^*=T^S+Y_0$ 使用仿射条件 $T_\xi(Y_0)=-T_\xi(T^S)$。定理 6.8(3) 的算子式规定 $W_1\le d\le n$、$W_0\le n$。双曲线条带和消去比例另有独立的形式化证明。

> **定位**：本手稿为统一合著预印本 `paper/all-finite-fields-twin-goldbach/` 的独立中文推导档案，汇总全部固定有限域 $\mathbb{F}_q[T]$（$q = p^a \ge 2$，含特征 $2$、特征 $3$ 及全部奇特征 $p \ge 5$）上的一致孪生素数与二元哥德巴赫结果，严格区分已证无条件定理、零浮点计算证书与尚未闭合的前沿障碍，并记录全部独立红队删改（包括剔除存在漏洞的 `Prop 2.11(b)`）。

---

## 1. 问题设定与全体固定有限域统一总定理

设 $\mathbb{F}_q$ 为任意固定有限域（$q = p^a \ge 2$），$R = \mathbb{F}_q[T]$。对整数 $j \ge 0$，记 $\mathcal{V}_j = \{x \in R : \deg x < j\}$，$\mathcal{M}_j = T^j + \mathcal{V}_j$，$\mathcal{P}_j \subset \mathcal{M}_j$ 为 $j$ 次首一不可约多项式集合。对非零 $h \in R$，定义 Hardy–Littlewood 奇异级数
$$\mathfrak{S}_q(h) := \prod_{P \in \mathcal{P}} \sigma_h(P), \qquad \sigma_h(P) := \begin{cases} (1 - |P|^{-1})^{-1}, & P \mid h, \\ 1 - (|P| - 1)^{-2}, & P \nmid h. \end{cases}$$

- **奇特征情形（$p \ge 3$）**：对任意单位斜率 $\lambda \in \mathbb{F}_q^\times$ 与任意容许同次移位 $0 \ne h \in (1 - \lambda)T^n + \mathcal{V}_n$（$\lambda = 1$ 对应同次孪生素数 $P + h$，$\lambda = -1$ 对应同次二元哥德巴赫反射 $h - P$），记
  $$N_{n,\lambda}(q; h) := \#\{P \in \mathcal{P}_n : \lambda P + h \in \mathcal{P}_n\}, \qquad E(q) := \limsup_{n \to \infty} \sup_{\lambda \in \mathbb{F}_q^\times} \sup_{0 \ne h \in (1-\lambda)T^n + \mathcal{V}_n} \left|\frac{n^2 N_{n,\lambda}(q; h)}{q^n \mathfrak{S}_q(h)} - 1\right|.$$
- **特征二情形（$p = 2$）**：在特征二中 $P + Q = h \iff Q = P + h$，同次孪生素数（$h \in \mathcal{J}_n(q)$，$q = 2$ 时要求 $T(T+1) \mid h$）与强二元哥德巴赫表示 $H = P + Q$（$(P, Q) \in \mathcal{P}_n \times \mathcal{P}_{n-1}$，$H \in \mathcal{H}_n(q)$）已由伴随专文（`Du2026Char2`，Zenodo DOI `10.5281/zenodo.25012626`，Lean 4.36 端到端形式化 `v1.0.0`）对全部固定偶素数幂 $q = 2^a \ge 2$ 证明精确 $1 + o(1)$ 一致渐近。

### 统一总定理（全体固定有限域 $q \ge 2$）
1. **全体固定有限域无条件存在性**：对每一个固定有限域 $\mathbb{F}_q$（$q = p^a \ge 2$），充分大 $n \ge n_0(q)$ 时，一致孪生素数猜想与一致二元哥德巴赫猜想均无条件成立。
2. **精确 $1 + o(1)$ 一致渐近的覆盖范围**：
   - 全部特征 $2$ 有限域 $q = 2^a \ge 2$（引用 `Du2026Char2`）；
   - 全部特征 $3$ 有限域 $q = 3^k \ge 3$（本文 §4 证出 $E(3^k) = 0$）；
   - 全部大奇素数幂 $q \ge 1087$ 与 $q = 625$（本文 §6 零私有依赖证出 $E(q) = 0$）。
3. **其余全部小奇特征有限域（$5 \le q < 1087$，$p \ge 5$，$q \ne 625$）的双边一致主项近似（零 `Prop 2.11(b)` 净化版）**：
   - 零自守谱初等基线（`S300`）：$E(q) \le 0.016477$（$>98.35\%$），8 盒初等下界 $> 0.263842$；`S300 + S302`（接入 $5v + 2u > 3$）：$E(q) \le 0.003839$（$>99.616\%$）；
   - 加入无条件 $\mathrm{PGL}_2(\theta=0)$ 双尖点谱界与 $5v + 2u > 3$ 删区（`S302` / 仅用无洞 `Prop 2.11(a)`）、自由双线性核、$3/8$ 下方 12 节点分段线性自由重权与共享因子贪心删减：**$E(q) \le 0.002153$**（有理多项式包络）及 **$E(q) \le 0.002075$**（精确对数标号密度，$>99.7925\%$ 双边一致精度——即便彻底剔除 `Prop 2.11(b)` 后仍反超原 `0.002154`！）；
   - 特征专属短筛 Euler 乘积细化（零 `Prop 2.11(b)`）：**$E(5^a) \le 0.0000130$**（$12{,}983 \times 10^{-9}$），**$E(7^a) \le 0.000134$**（$133{,}169 \times 10^{-9}$）；中等奇特征 $p \in \{11, 13, 17, 19, 23, 29, 43\}$ 依次为 `0.000716`, `0.000885`, `0.001146`, `0.001247`, `0.001407`, `0.001579`, `0.001812`。

---

## 2. 奇特征统一粗糙框架与 `5v + 2u > 3` 临界删区

记 $y = \lfloor \kappa n \rfloor$，$\mathcal{R}_y$ 为 $y$-粗平方自由首一多项式。通过块筛（`S300` / `Chen2026Critical`），将差异测度定义为 $D(f, g) = P(f, g) - (\Lambda \otimes \Lambda)(f, g)$，其中 $Z_I(F) = \sum_{E \mid F,\,\deg E/n \in I} (\deg E/n)\,\mu(F/E)$。

1. **基础删区（全奇特征一致，零自守谱）**：对 $u < 1/3$ 或 $v > 4u - 1$，经典 Hayes–Weil 特征和与基础大筛无条件给出 $D(Z_u, Z_v) = o^*(1)$。
2. **双尖点 $\mathrm{PGL}_2(\theta=0)$ 谱删区与 `5v + 2u > 3`（`S302`，全奇特征一致）**：
   - 先用单侧规则 $U_1$（$v < 1/2$）把 $\mu(A)$ 替换为 $1 + \mu(A)$，保留对侧完整的 $\mu(C)$；
   - 结合 `S281` / Drinfeld $\mathrm{GL}_2(\theta = 0)$ 移位 Kloosterman 界，把 $A$ 压缩为两素半素数 $A = P_1 P_2$（$\deg P_1 = z n \in [\beta n, (1-v)n/2]$，$\beta = (u+v)/3$），并在 $5v + 2u > 3$（即 $\beta > (1-v)/2$）上无条件清空全部半素数窗口，将未删去区域严格压缩至残余小三角
     $$\Delta_{\mathrm{rem}} = \left\{(u, v) : \frac{1}{3} \le u \le v \le \min\!\left(4u - 1,\, \frac{3 - 2u}{5}\right)\right\}, \qquad \operatorname{Area}(\Delta_{\mathrm{rem}}) = \frac{1}{231},$$
     三顶点为 $V_1 = (\frac{1}{3}, \frac{1}{3})$、$V_2 = (\frac{4}{11}, \frac{5}{11})$、$V_3 = (\frac{3}{7}, \frac{3}{7})$。
3. **关于剔除 `Prop 2.11(b)` 的审计记录（`S303` / `S304`）**：
   - 在 $\Delta_{\mathrm{rem}}$ 上，记 $W = 5v + 2u - 3 \le 0$，六条独立解析门槛全部恒等坍缩至 $W \le 0$（例如内点 $(2/5, 109/250)$ 上 $m - 4t = -7/125 < 0$、$v - (t+R/2) = -1/100 < 0$），且由精确 AP 四阶矩恒等式与显式反例权 $\alpha_{\mathrm{adv}}$ 证出无条件反射上限锁死于 $\tau \le \min(a, 2t)$。因此本文彻底移除 `Prop 2.11(b)`，全部无条件数值界严格仅依赖 $5v + 2u > 3$ 及已验证的初等/谱/短筛删区。

---

## 3. 特征三全塔精确渐近 $E(3^k) = 0$（§4）

对任意固定 $q = 3^k$（$k \ge 1$），通过特征三独有的逆 Frobenius 坐标 $F(T) = A_0(T^3) + T A_1(T^3) + T^2 A_2(T^3)$、迹配对与三次核单行估计，得到非对称单行删区 $5v - u < 2$（与 $\mathrm{GL}_2$ 删区和四阶反射在特征三上无缝咬合），辅以低矩形反射和稀疏余项检查，无条件关闭全部 $(u, v) \in (0, 1/2+\xi)^2$，从而证出 $E(3^k) = 0$。

---

## 4. 大奇特征精确渐近 $E(q) = 0$（$q \ge 1087$ 与 $q = 625$，§6）

仅使用公开已发表基础（Sawin 2024 平方自由等差数列等分布、非对称截断与显式多面体网格优化，零私有外部稿件依赖），直接闭合全部固定奇素数幂 $q \ge 1087$ 与 $q = 625$ 上的精确 $1 + o(1)$ 一致渐近 $E(q) = 0$。

---

## 5. 穿透 $5v + 2u = 3$ 的前沿新定理与精确障碍（`S304`–`S306`，§7）

1. **$\Delta_{\mathrm{ABC}} = \Delta_{\mathrm{rem}} \cap \{5u + 23v > 12\}$（面积 $3/7469 = 9/97$ 份 $\Delta_{\mathrm{rem}}$）上的三套全奇域无条件解析定理（`S304`）**：
   - **定理 A（三线性色散）**：利用 `S281 §3` 双指派与 $C_1 \leftrightarrow C_2$ 对称性，无条件消去全部 $C$-子积 $a \in (z, m - z)$（含 $(m/2, m/2)$）；
   - **定理 B（平滑轴双块 $\mathrm{GL}_2$）**：在 $\Delta_{\mathrm{rem}} \cap \{v > 3/7\}$（面积 $1/1078$）上无条件消去全部长 Type I 槽 $k \ge v$；
   - **定理 C（新 $\mathrm{Kl}_3$ 超 Kloosterman 素对定理）**：对三平滑轴卷积 $Y = T_0 D_0 J' E_1 E_2$ 模 $P_1 P_2 W$，经三重首一完成、$(P_1, y)$ 柯西施瓦茨、CRT 拆分（Weil 1948 强制 $S_2(0) = S_3(0) = 0$ 消灭 $k=0$）与不交野分歧点上的 Grothendieck–Ogg–Shafarevich 秩-4 欧拉示性数计算（$\dim H_c^1 = 8$，显式常数 $32$，对全部奇素数 $p \ge 3$ 成立），证出
     $$|\mathcal{D}_3(D_0)|^2 \ll q^{O(\sqrt{\kappa} n) + o(n)}\!\left(q^{(3R + z - 2 + 2\delta_0)n} + q^{(2R - 1 - z/2 + \delta_0)n}\right),$$
     在全部 $\Delta_{\mathrm{ABC}}$ 上消灭二平滑轴跨隙桥 $C' = D_0 E_1 E_2$。
2. **唯一长素槽一行短除子剥离恒等式（`S306 §B`）**：在真平方自由粗 $C$ 上令 $W(C) := -\sum_{D \mid C,\,\deg D \le t n} (\mu * \mu)(D)$；当 $C$ 含次数 $\ge (m - t)n$ 的素因子 $B$ 时，该素因子唯一且 $W(C) = -\mu(C/B) = \mu(C)$，从而 $W(C)$ 落入定理 B 的长平滑轴 Type I 范围，而余项 $\mu - W$ 严格支撑在全部素因子 $< (m - t)n$ 的合数上。
3. **`(C, P)` 联合平滑 Kloosterman 色散、$M_0 > d_{J'}$ 精确归零定理与线性短移位窗省幂（`S305` + `S306 §A`）**：
   - 在 $A = P U$ 上将 $(Z, P)$ 联合置于柯西施瓦茨外层，彻底完成对角、$m=0$、$U_2 \mid v_1$ 奇异层与 $k=0$ 层（余量 $\ge 1/6$），并发现 $M_0 > d_{J'}$ 时非主特征和 $S_{k=0}^{(\chi \ne \chi_0)} \equiv 0$ 恒等归零；
   - 对 $k \ne 0$ 层，发现五种等价代数形式（含消去 $P$ 的单相位 Form IV 与模 $P$ 因子化 Form V），无条件杀掉短移位层，并通过精确碰撞 CRT 分解 $F_1 F_2 = -\ell^2 + Q_0 J$ 在线性短移位窗 $h \in h_0 + \mathcal{V}_{(1-\varepsilon)n}$ 内无条件证出均方幂省；
   - 固定靶情形下，全部七套无条件解析工具均收束于 $5v + 2u = 3$，精确归结为受限球面方差壁垒 $(\star)$（真 Laurent 前缀零浮点实测在 $q^{u-z}=9$ 上比值 `0.9790–1.0096`），而 $8\times 8$ 整数 Walsh–Hadamard 构造证明单靠 $\mathrm{GL}_2(\theta=0)$ 特征值与均匀本征函数质量无法证明 $(\star)$。

---

## 6. 零浮点验证与同步清单
- `scripts/verify_merged_clean_bounds.py`（双跑逐字节一致，`19.27s`/`19.07s`，`source_sha256 = c0258dcfc...`，`payload_sha256 = 905bb850...`：零 `Prop 2.11(b)` 净化全奇域 $E(q) \le 0.002075$ / $0.002153$、$E(5^a) \le 0.0000130$、$E(7^a) \le 0.000134$、及 `S300+S302` $0.003839$）；
- `verify_s300_all_odd_fq_lower_bound.py`（`S300` 零自守谱与 $\mathrm{GL}_2$ 双复核）；
- `verify_s302_full_asymptotic_pocket.py`（`S302` 独立 $5s+2u>3$ 证书）；
- `verify_s304_minor_arc_and_kl3.py`（`S304` 六重坍缩、AP 四阶矩与 $\mathrm{Kl}_3$ GOS 证书）；
- `verify_s305_cp_dispersion.py`（`S305` 真 Laurent 前缀双跑逐字节一致，`payload_sha256 = ad6d8c99...`）；
- `verify_s306_ab_collision_ledger.py`（`S306` 碰撞 CRT 与短除子配对证书）。
