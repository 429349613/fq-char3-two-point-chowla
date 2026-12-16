# S277　固定 $\mathbb{F}_3[T]$ 的高秩零核双极点对偶、双侧大素 $8u+7v<8n$ 突破与单边自相关壁垒

2026-12-16 · 离线攻坚报告 · [独立零浮点验证器](verify_s277_high_rank_and_uu_f3.py)

沿用 [S276](S276_INDEPENDENT_AUDIT_FOUR_FIVE_NET_AND_SIGNED_COFACTOR_F3.md) 记号，并严格以 `S276` 与 `CREATIVE1`–`CREATIVE3` 为只读前置基线（未改动任何已有文件）。所有结论严格标注 **PROVED**（完整书面证明）、**FINITE**（纯整数 / `Fraction` / $\mathbb{Z}[\omega]$ 零浮点有限计算，绝不外推为渐近定理）、**CONDITIONAL** 或 **WALL**（严格证明的障碍或反例）。

---

## 0　总览与严格判决表

| 研究主攻口 / 核心命题 | 判决 | 精确数学结论与边界 |
|---|---|---|
| **主攻口 1(a)：双极点降维与缺陷傅里叶对偶**（S276 §5.3–5.6） | **PROVED** | 对满足 $C'/C \equiv B''/B' \pmod B$ 的唯一升模 $C \bmod B^2$，恒有精确降维 $[C W]_{B^2} = [X W'/B']_B$（$X = C \bmod B$）；且 $\mathcal{B}_g = \widehat{W_{P,Q}}(g)$ 是非齐次三次缺陷函数 $W_{P,Q}(v)$（对应 $(B V H)'' = -B^3 v^3,\ v \in V_{D_0}$）在 $\mathbb{F}_3^{D_0}$ 上的精确傅里叶变换。先做 $C$-平均将局部和精确约化为特征 3 退化二维 Kloosterman 核 $\mathcal{J}_p^\sigma(c_p; \lambda_p)$，具精确 Frobenius 不变性 $S(\gamma^3) = S(\gamma)$ 与非退化 Hessian（$f_{22} \equiv 0 \pmod 3,\ \det H = -f_{12}^2 \ne 0$），满足 Deligne 界 $|\mathcal{J}_p^\sigma| \le 4 q^{-1/2}$。 |
| **主攻口 1(a–c)：高 Hankel 秩残余 (5.8) 与 $11x < 2n$ 对角壁垒** | **WALL（五道精确壁垒）** | (1) **同义反复墙**：因 S276 §5.5 已杀掉低秩，(5.8) 高秩和精确等于原始完整零核 $\mathcal{K}_{P,Q} + O(3^{-n/120})$；不同于 PI Lemma `p1:lem:hankel`（$\ell^2$-Parseval + 外部自由轴 $\pi$ 湮灭），(5.8) 是无外部湮灭变量的 $\ell^1$-和。(2) **$H$-Weyl 差分 $11x < 2n$ 重合墙**：对 $a \in V_m$ 取 $|\cdot|$ 恒亏 $3^{m - h_1/2} = 3^{(2n - 11x)/3} \gg 1$，精确重合 $11x < 2n$。(3) **$H$-外层下限墙**：对 $H$ 取 $|\cdot|$ 至多省 $3^{-D/2}$，不敌 $3^{D_0} = 3^D$ 个高秩 $g$。(4) **$2k$-次 Hölder 对角不变墙**：在 PI Branch I 中以任意 $2k$-次 Hölder 替换 Cauchy–Schwarz，对角指数恒为 $2k\Delta_* - kx = k(11x - 2n)/3$，严格锁死 $11x < 2n$。(5) **桶方差实测（FINITE）**：$x = 2$ ($D_0 = 2, 3$) 上低次 $H$ 强制 $\Lambda(C,H)=0$ 使桶方差超泊松 $58.9\times$–$299.6\times$，且最高 Hankel 秩的 $|\mathcal{B}_g|^2$ 均值与低秩同阶。 |
| **主攻口 2(a)：精确分式加性能量定理** $E_2^{\mathrm{frac}}(a,H;p)$ | **PROVED（突破核心引理）** | 对一切整数 $a, H \ge 1$，精确有理分式四元组数满足 $\mathcal{N}_{\mathrm{exact}}(a,H) \ll 3^{2a + 2H + (H-a)_+ + o(n)}$（在 $H \le a$ 时零超额，直达对角 $3^{2a+2H}$！）。对所有素模 $p \in \mathcal{P}_u$：当 $3a + H \le u$ 时逐素精确相等 $E_2^{\mathrm{frac}}(a,H;p) = \mathcal{N}_{\mathrm{exact}}(a,H)$；对一般 $a, H$ 素模平均满足 $\mathbb{E}_{p \in \mathcal{P}_u}[E_2^{\mathrm{frac}}(a,H;p)] \ll 3^{2a+2H+(H-a)_++o(n)} + 3^{4a+4H-u+o(n)}$，其中非零项 $3^{4a+4H-u}$ 严格达到信息论 Cauchy–Schwarz 下界。 |
| **主攻口 2(a)：双侧大素关联 $C_{u,v}, \widetilde{C}_{u,v}$ 破 $51n/50$ 推进至 $8\min(u,v) + 7\max(u,v) < 8n$** | **PROVED（真正无条件突破）** | 结合多项式环 Heath-Brown 恒等式 + 逐素 1D Weil Kloosterman Type I（$\Delta_I = n - \frac{3}{2}u$）+ $p$-平均四次 Hölder 分式加性能量 Type II（窗口 $(3u+v-2n,\, 4n-4u-3v)$），**无条件删去整个区域 $8\min(u,v) + 7\max(u,v) \le (8-\eta)n$** 上的全部 $C_{u,v}$ 与 $\widetilde{C}_{u,v}$！对称对角 $u=v$ 从 S276 的 $\frac{51}{50}n = 1.02n$ 推进至 **$\frac{16}{15}n \approx 1.0667n$**（超额扩大 $\frac{10}{3} \approx 3.33\times$），边界 $\min(u,v)=n/2$ 推进至 **$\frac{15}{14}n \approx 1.0714n$**（超额扩大 $\frac{25}{7} \approx 3.57\times$），$u+v > n$ 已删总面积由 $\frac{1}{5000}$ 暴增至 $\frac{1}{420}$（精确扩张 **$\frac{250}{21} \approx 11.90\times$**），并证明 $L^4$ 在全部插值矩 $L^{2+2\lambda}$ 中严格最优。 |
| **主攻口 2(a)：深水区角色反转 $p$-侧 Type I 与超深水区极限** | **PROVED + WALL** | **PROVED**：在全深水区 $u \in (n/2, n)$ 与任意 $v \in (n/2, n-T)$ 上，对 $p = P_1 P_2$ 反转取模 $M = P_1 R$（$\deg M = n - u + p_1 < n/2$），仅用函数域 Weil RH + Parseval 无条件解决全部 Type I 项 $p_1 < u - \frac{n}{2}$。**WALL**：(i) 逐素乘性特征 $\chi \bmod p$ 取 $|\cdot|$ 锁死 $u < n/2$；(ii) 二元圆法 $L^\infty \times L^2$ 被 Parseval 下界 $\|F_u\|_\infty \ge 3^{n/2}/\sqrt{u}$ 锁死；(iii) $u, v \to n$ 时 $p$-侧 Type II 退化为移位素数双线性公开问题 $\sum_{A,B}\alpha(A)\beta(B)\Lambda(\lambda_0 AB+h)$。 |
| **主攻口 2(b)：特征 3 自相关单边下界与三行 Hayes 零 $1+1$ 反模型** | **PROVED WALL** | 特征 3 三周期恒等式给出精确单边下界 $\mathbb{E}_F[U(F)U(F+h)] \ge -\frac{1}{2}\mathbb{E}_F[U(F)^2]$，但对 S276 核 $\mathbb{E}[U^2] = (\frac{3}{8}+o(1))n^2$、对最优 Selberg 光滑核 $\mathbb{E}[U_R^2] = (1-\theta)n + O(1) \gg \mathfrak{S}(h)$。更根本地，显式反模型 $\Lambda_{\mathrm{fake}}(F) := 3\,\mathbf{1}_{c_{n-1}(F)=0}\,\Lambda(F) \ge 0$ 对容许目标 $h = T^{n-1}$（移位）和 $h = 2T^n + T^{n-1}$（哥德巴赫）严格满足零 $1+1$（$\Lambda_{\mathrm{fake}}(F)\Lambda_{\mathrm{fake}}(G) \equiv 0$）且由 Hayes Weil RH 精确保持全部半度以内算术级数分布，迫使对**任意**短除数核 $M(F)$ 皆有 $\mathbb{E}_F[U_{\mathrm{fake}}(F)U_{\mathrm{fake}}(G)] = -\mathfrak{S}(h) + O(3^{-cT})$，彻底证死纯单侧/正定自相关绕道方案。 |

---

## 1　主攻口 1：高 Hankel 秩零核 (5.8) 的精确双极点对偶与五道壁垒

沿用 S276 §§5.2–5.6 记号：$B = PQ$（$P \ne Q \in \mathcal{P}_x,\ d = 2x,\ q = 3^x$），
$$
D = d - \frac{n - x}{3} = \frac{7x - n}{3}, \qquad \ell = d + D = \frac{13x - n}{3}, \qquad h_1 = d + 2D = \frac{20x - 2n}{3},
$$
$$
m = d - D = \frac{n - x}{3}, \qquad L = d - 2D = \frac{2n - 8x}{3}, \qquad D_0 = D = \frac{h_1 - m}{3}
$$
（略去 $O(\varepsilon n + r + 1)$ 小标签修正；临界 $x = n/6$ 时 $(x, d, D, \ell, h_1, m, L, D_0) = (\frac{3}{18}, \frac{6}{18}, \frac{1}{18}, \frac{7}{18}, \frac{8}{18}, \frac{5}{18}, \frac{4}{18}, \frac{1}{18})n$）。S276 (5.4) 的对象为
$$
\mathcal{B}_g = \mathbb{E}_C\,\kappa_P^+(c_P/C)\kappa_Q^-(c_Q/C) \sum_{a \in V_m} \mathbb{E}_{H \in V_{h_1}} \mathbf{1}_{(H,B)=1}\,\mathbf{e}\!\left(\left[C H^2\left(\frac{a}{M} + \lfloor g^3 H \rfloor\right)\right]_{B^2}\right), \qquad g = \sum_{i=1}^{D_0} g_i T^{-i}.
\tag{1.1}
$$

### 1.1　特征 3 双极点降维定理与缺陷傅里叶对偶（PROVED）

**定理 1.1（双极点降维，PROVED）。** 设 $B \in R$ 首一平方自由。对每个单位 $X \in (R/B)^\times$，记 $C = C(X) \bmod B^2$ 为满足 $C \equiv X \pmod B$ 与 $C'/C \equiv B''/B' \pmod B$（等价于 $B \mid (BC)''$，故 $(BC)'' = 0$）的唯一升模多项式（$\deg C < 2d$）。则对任意在 $B$ 处局部规整的有理函数 $W$，有特征 3 下的精确恒等式：
$$
[C(X)\, W]_{B^2} \;=\; \sum_{p \mid B} \operatorname{Tr}_p\!\left(\frac{X W'}{(B')^2}\right) \;=\; \left[X\,\frac{W'}{B'}\right]_B .
\tag{1.2}
$$

*证明。* 设 $p \mid B$，$\alpha$ 为 $p$ 的一根，写 $B(T) = (T - \alpha) u(T)$。在特征 3 下 $B'(\alpha) = u(\alpha)$，$B''(\alpha) = 2 u'(\alpha)$，故 $C'/C \equiv B''/B' \equiv 2 u'/u \pmod p$。由双极点留数公式，
$$
\left.\frac{d}{dT}\!\left(\frac{C W}{u^2}\right)\right|_{T=\alpha}
= \frac{C}{u^2}\left(W' + W\left(\frac{C'}{C} - \frac{2 u'}{u}\right)\right)\Big|_{T=\alpha}
= \frac{X(\alpha) W'(\alpha)}{B'(\alpha)^2} .
$$
对所有素位求绝对迹并由 Euler 迹对偶 $\operatorname{Tr}_p(f) = [p' f]_p$ 与 $B' \equiv p'(B/p) \pmod p$，立得 $\sum_{p \mid B} \operatorname{Tr}_p(X W' / (B')^2) = [X W'/B']_B$。$\square$

**定理 1.2（缺陷傅里叶对偶，PROVED）。** 对任意 $C = C(X)$ 与 $H \in V_{h_1}$（$(H, B) = 1$），记 $V_0 := C H^2 \bmod B^2$（$\deg V_0 < 2d$）。由 $B \mid (B V_0 H)''$ 且特征 3 下二阶导数是多项式立方，必有 $B^3 \mid (B V_0 H)''$。定义缺陷向量 $\Lambda(C, H) = \sum_{i=1}^{D_0} \lambda_i(C, H) T^{i-1} \in V_{D_0}$ 满足
$$
\Lambda(C, H)^3 \;=\; -\frac{(B V_0 H)''}{B^3} .
\tag{1.3}
$$
再定义非齐次缺陷和（即把 $(BVH)'' = 0$ 放宽为 $(BVH)'' = -B^3 v^3$）：
$$
W_{P,Q}(v) := \mathbb{E}_C\,\kappa_P^+(c_P/C)\kappa_Q^-(c_Q/C)\,3^{m - h_1}\,N(C, v), \qquad
N(C, v) := \#\left\{H \in V_{h_1} : (H,B)=1,\ C H^2 \bmod B^2 \in M V_b,\ \Lambda(C,H) = v\right\} .
\tag{1.4}
$$
则对所有 $g = (g_1, \dots, g_{D_0}) \in \mathbb{F}_3^{D_0}$，相位 $[C H^2 \lfloor g^3 H \rfloor]_{B^2} = \sum_{i=1}^{D_0} g_i \lambda_i(C, H) = \langle g, \Lambda(C, H) \rangle$ 是 $g$ 的纯 $\mathbb{F}_3$-线性泛函，且有精确 $\mathbb{F}_3^{D_0}$-傅里叶对偶与 Parseval 恒等式：
$$
\mathcal{B}_g \;=\; \sum_{v \in V_{D_0}} W_{P,Q}(v)\,\mathbf{e}(\langle g, v \rangle) \;=\; \widehat{W_{P,Q}}(g),
\qquad
\sum_{g \in \mathbb{F}_3^{D_0}} \mathcal{B}_g \;=\; 3^{D_0} W_{P,Q}(0),
\qquad
\sum_{g \in \mathbb{F}_3^{D_0}} |\mathcal{B}_g|^2 \;=\; 3^{D_0} \sum_{v \in V_{D_0}} |W_{P,Q}(v)|^2 .
\tag{1.5}
$$

*证明。* 在 $\mathbb{F}_3$ 上 $g_i^3 = g_i$，故 $\lfloor g^3 H \rfloor = \sum_{i=1}^{D_0} g_i \lfloor T^{-3i} H \rfloor$。因 $\deg V_0 < 2d$，$V_0 / B^2 \in T^{-1}\mathbb{F}_3[[T^{-1}]]$，故 $[C H^2 \lfloor T^{-3i} H \rfloor]_{B^2} = [T^{-1}](T^{-3i} V_0 H / B^2) = [T^{3i-1}](V_0 H / B^2)$。又因特征 3 下 $(B^{-3})' = 0$，$(V_0 H / B^2)'' = (B V_0 H)'' / B^3$，而 $[T^{3i-3}](f'') = (3i-1)(3i-2)[T^{3i-1}](f) = 2[T^{3i-1}](f) = -[T^{3i-1}](f)$，故 $[T^{3i-1}](V_0 H / B^2) = \lambda_i(C, H)$。最后对 $a \in V_m$ 求和得 $3^m \mathbf{1}_{V_0 \in M V_b}$，即得 (1.5)。$\square$

### 1.2　$C$-平均的特征 3 退化二维 Kloosterman 核（PROVED）

由定理 1.1，在 (1.1) 中先对 $C = C(X)$（$X \in (R/B)^\times$）求平均，局部相位完全按素位 $P, Q$ 因子分解：
$$
\mathcal{B}_g = \sum_{a \in V_m} \mathbb{E}_{H \in V_{h_1}} \mathbf{1}_{(H,B)=1}\, \mathcal{J}_P^+\!\left(c_P;\,\lambda_P(a,H)\right) \mathcal{J}_Q^-\!\left(c_Q;\,\lambda_Q(a,H)\right),
\qquad
\lambda_p(a,H) := \frac{\big(H^2(a/M + \lfloor g^3 H \rfloor)\big)'}{(B')^2} \bmod p .
\tag{1.6}
$$

**命题 1.3（特征 3 二维 Kloosterman 核与非退化 Hessian，PROVED）。** 对素元 $p$（$q = 3^x$）、$\sigma \in \{\pm 1\}$、$c_p \in (R/p)^\times$ 与 $\lambda_p \in R/p$，局部 $C$-平均
$$
\mathcal{J}_p^\sigma(c_p;\,\lambda_p) := \frac{1}{q - 1} \sum_{X \in (R/p)^\times} \kappa_p^\sigma(c_p / X)\,\mathbf{e}\big(\operatorname{Tr}_p(X \lambda_p)\big)
$$
满足：
1. 若 $\lambda_p = 0$，则 $\mathcal{J}_p^\sigma(c_p; 0) = \frac{q^{-1/2}}{q - 1}$；
2. 若 $\lambda_p \ne 0$，令 $\gamma := \sigma c_p \lambda_p / (p')^3 \in (R/p)^\times$，经双射代换 $t = \lambda_p X,\ v = \sigma w / p'$ 得
   $$
   \mathcal{J}_p^\sigma(c_p;\,\lambda_p) = \frac{q^{-1/2}}{q - 1}\,S_p(\gamma), \qquad
   S_p(\gamma) := \sum_{t, v \in \mathbb{F}_q^\times} \mathbf{e}\!\left(\operatorname{Tr}_p\!\left(\frac{\gamma}{t v^2} + v + t\right)\right),
   \tag{1.7}
   $$
   满足精确 Frobenius 不变性 $S_p(\gamma^3) = S_p(\gamma)$。尽管特征 3 下二阶偏导 $f_{22} = 6\gamma t^{-1} v^{-4} \equiv 0 \pmod 3$ 退化，交叉偏导 $f_{12} = 2\gamma t^{-2} v^{-3} \ne 0$ 使临界点（$t = -v,\ v^4 = \gamma$）的 Hessian 行列式 $\det H = -f_{12}^2 \ne 0$ 严格非退化，Deligne 界给出 $|S_p(\gamma)| \le 4 q$，故 $|\mathcal{J}_p^\sigma(c_p; \lambda_p)| \le \frac{4 q^{1/2}}{q - 1} = O(q^{-1/2})$。

*(套件 1B 实测：在 $q = 9$ 上 8 个非零 $\gamma$ 的 $\max |S(\gamma)|^2/q^2 = 100/81 \approx 1.235 \le 16$；在 $q = 27$ 上 26 个非零 $\gamma$ 的 $\max |S(\gamma)|^2/q^2 = 6400/729 \approx 8.779 \le 16$，Frobenius 不变性 0 误差。)*

### 1.3　高 Hankel 秩 (5.8) 与 $11x < 2n$ 对角壁垒的五道精确障碍（WALL）

我们系统检验了主攻口 1(a–c) 的全部新路径，并证明五道精确障碍：

1. **壁垒 1A（高秩残余的同义反复墙，PROVED WALL）：** S276 §5.5 已无条件证明 $\sum_{\operatorname{rank}(g) \le k_*} |\mathcal{B}_g| = O(3^{-n/120})$。由定理 1.2 的反演式 (1.5)，
   $$
   \sum_{\operatorname{rank}(g) > k_*} \mathcal{B}_g \;=\; 3^{D_0} W_{P,Q}(0) - \sum_{\operatorname{rank}(g) \le k_*} \mathcal{B}_g \;=\; \mathcal{K}_{P,Q} + O(3^{-n/120}) .
   $$
   在 PI Lemma `p1:lem:hankel` 中，高秩 $\xi$ 得以被杀是因为目标为 **$\ell^2$-能量** $\sum_\xi |\mathbb{E}_\pi \widehat{\omega_\pi}(\xi)|^2$ 且存在受 $\xi$ 线性湮灭的**外部自由轴 $\pi$**（高秩迫使轴支撑占比 $\le 3^{-d}$）。而在 S276 (5.8) 中，求和是**$\ell^1$-和**且没有任何外部变量受 $g$ 湮灭；保留 $\sum_{\operatorname{rank}(g) > k_*}$ 在内层等价于直接攻克原始零核 $\mathcal{K}_{P,Q}$ 本身。

2. **壁垒 1B（$a$-外层 / $H$-内层 Weyl 差分精确重合 $11x < 2n$，PROVED WALL）：** 尽管三次相位 $f(H) = H^2 \lfloor g^3 H \rfloor$ 的二阶 Weyl 差分 $\Delta_v \Delta_u f(H) = -H(v L_g(u) + u L_g(v)) - u v L_g(H) + \text{const}(H)$ 在高秩 $g$ 上严格非退化，只要把 $a \in V_m$ 取绝对值放在 $H$-和外层，即便对固定 $(C, a, g)$ 在 $H \in V_{h_1}$ 上获得最优平方根消去 $3^{-h_1/2}$，乘以 $3^m$ 个 $a$ 后仍有
   $$
   m - \frac{h_1}{2} \;=\; \frac{n - x}{3} - \frac{10x - n}{3} \;=\; \frac{2n - 11x}{3} \;>\; 0 \quad \Longleftrightarrow \quad 11x < 2n .
   \tag{1.8}
   $$
   这与整个无标记素行的对角壁垒 $11x < 2n$ **精确重合**：在整个窗口 $x \in [1/6, 2/11)$ 上，对 $a$ 取绝对值后 $H$-和永远无法压破 $1$。

3. **壁垒 1C（$H$-外层 / $(C, a)$-内层平方根下限墙，PROVED WALL）：** 反过来若先做 $C$-平均 (1.6) 并固定 $H \in V_{h_1}$（或对 $a$ 沿 $V_Q(H) = \ker(\mathcal{A}_H \bmod Q)$ 分组，$\dim V_Q(H) = m - x = 2n/18 < x$），对固定 $H$ 仅有 $3^{d - m} = 3^D$ 个 $C$ 满足 $C H^2 \bmod B^2 \in M V_b$。即使这 $3^D$ 个 $C$ 获得最优平方根消去，每个固定 $g$ 的最佳可能界也仅为 $3^{-D/2}$，对 $3^{D_0} = 3^D$ 个高秩 $g$ 求绝对值仍给出 $3^{+D/2} = 3^{+n/36} \gg 1$。因此必须同时利用 $H$ 与 $C$ 的耦合消去。

4. **壁垒 1D（$2k$-次 Hölder 对角不变墙与 $G_0$ 算子范数障碍，PROVED WALL）：** 在 PI Branch I 中，设想用 $2k$-次 Hölder（$k \ge 2$）替换 2 次 Cauchy–Schwarz，把 $(U, Q) \in \mathcal{L}$ 放外层、$P \in \mathcal{P}_x$ 放内层。外因子为 $(3^{W - t})^{2k} = 3^{2k \Delta_*}$，而 $P_1, \dots, P_k$ 与 $\widetilde{P}_1, \dots, \widetilde{P}_k$ 配对对角占比 $3^{-kx}$，净对角指数为
   $$
   2k \Delta_* - k x \;=\; k\left(\frac{11x - 2n}{3}\right) \;<\; 0 \quad \Longleftrightarrow \quad 11x < 2n \qquad (\forall\, k \ge 1) .
   \tag{1.9}
   $$
   同样，对 Hermitian PSD 矩阵 $G_{P,Q} = \langle v_P, v_Q \rangle$（CREATIVE1 §2.2），扣除对角阵 $D_G$（$\|D_G\|_{\mathrm{op}} = 3^{x - \Delta_*} \ll 3^x$）得去对角阵 $G_0 = G - D_G$ 后，虽然四圈迹 $\operatorname{Tr}(G_0^4)$ 的退化对角 $P_1 = P_3$ 仅占 $3^{3x} \ll 3^{4x}$（绕过了 $\operatorname{Tr}(G^2)$ 的对角主导），但一旦展开回 $(U_j, Z_j) \in \mathcal{L}$ 对内层 $P$-和取绝对值，仍严格落入 CREATIVE1 的 Schatten 墙 $3^{x + (2n-11x)/6} \gg 3^x$。

5. **壁垒 1E（$C$-正交桶方差精确公式与有限域实测，PROVED + FINITE）：** 若尝试通过 Cauchy–Schwarz 消去 $\kappa_P^+ \kappa_Q^-$（直接比较 $N(C, 0)$ 与 $3^{-D_0}\widehat{N}_C(0)$），由定理 1.1 与 $R/B$ 上精确 Parseval 扣除 $X = 0$ 尖峰（$|\widehat{N}_0(g)|^2 = |S_H|^2$），对任意 $g \in \mathbb{F}_3^{D_0}$ 恒有精确恒等式：
   $$
   \sum_{X \in R/B \setminus \{0\}} \left|\widehat{N}_{C(X)}(g)\right|^2 \;=\; 3^d \sum_{\lambda \in R/B} \big(c_\lambda(g) - \bar{c}\big)^2
   \;=\; \sum_{H_1, H_2 \in S_H} \Big(3^{r(H_1, H_2)}\,\mathbf{1}_{R_g(H_1, H_2) \in U_{H_1, H_2}} - 1\Big) ,
   \tag{1.10}
   $$
   其中 $c_\lambda(g) = 3^{-m}\#\{(a,H) : (H^2(a/M + \lfloor g^3 H \rfloor))'/B' \equiv \lambda \bmod B\}$，$U_{H_1, H_2} = \operatorname{Im}(\Phi_{H_1, H_2})$ 为欠定线性映射 $(a_1, a_2) \mapsto ((H_1^2 a_1 - H_2^2 a_2)/M)' \bmod B$（$2m > d$）之像，$r = d - \dim U$。套件 1C 在 $x = 2$（$D_0 = 2, 3$）上的穷举实测显示：
   - 桶方差 $\mathbb{E}_C[(N(C,0) - 3^{-D_0}\widehat{N}_C(0))^2]$ 远超泊松基准 $\mathbb{E}_C[N(C,0)]$（$D_0 = 2$：`5795.11` vs `98.44` [$58.9\times$]；$D_0 = 3$：`124917.25` vs `417.00` [$299.6\times$]），其直接代数根源是低次 $H$ 强制 $\deg(B V_0 H) < 3d$ 从而 100% 落入 $v = 0$ 桶；
   - 在 $D_0 = 3$ 的 27 个频率中，按 Hankel 秩分层的 $|\mathcal{B}_g|^2$（归一前）均值分别为：**秩 0**：`26,873,856.00`；**秩 1**：`31,439,036.25`；**秩 2（满秩）**：`25,243,650.00`——最高 Hankel 秩并不比低秩有本质衰减，与壁垒 1A 完全吻合。

---

## 2　主攻口 2(a)：双侧大素关联破 $51n/50$ 推进至 $8\min(u,v) + 7\max(u,v) < 8n$（PROVED 突破）

回到 S276 §§2–3 的双侧大素投影分解：
$$
\mathbb{E}_F[\Lambda(F)\Lambda(G)] \;=\; \mathfrak{S}(h) + \sum_{K < u, v < n - T} \widetilde{C}_{u,v} + o(1),
$$
其中 $T = \lfloor n^{1/6} \rfloor,\ K = \lfloor n/2 \rfloor - 2T,\ Y = \lfloor \sqrt{T} \rfloor$，且
$$
C_{u,v} := \frac{u v}{3^n} \sum_{\substack{p \in \mathcal{P}_u,\ q \in \mathcal{P}_v,\ R \in \mathcal{M}_{n-u},\ S \in \mathcal{M}_{n-v} \\ q S = \lambda_0 p R + h,\ (pR, h) = 1}} \Psi_T(R)\Psi_T(S)
$$
（$\widetilde{C}_{u,v}$ 附加 $pR, qS$ 平方自由且 $p^- > Y$）。S276 §3.3 通过对**单枚固定素元 $p$** 与**单个对偶频率 $y \in V_H$**（$H = u + v - n$）分别套绝对值与逆元加能量 (3.1)，无条件删去了 $u + v \le \frac{51}{50} n$。

本节通过三项新工具协同，将无条件删去区域一举扩大至 **$8\min(u, v) + 7\max(u, v) \le (8 - \eta)n$**（超额面积扩张 **$\frac{250}{21} \approx 11.90\times$**）：
1. **保留全部对偶频率 $y \in V_H$ 在内层**，引入**精确分式加性能量** $E_2^{\mathrm{frac}}(a, H; p)$ 并证明其在 $\mathbb{F}_3(T)$ 上对一切 $H \le a$ 零超额达到对角界 $3^{2a + 2H + o(n)}$；
2. **对素模 $p \in \mathcal{P}_u$ 平均**，绕过 $3a + H > u$ 的有理重构损失，以 2 行零/非零分解直达信息论下界 $3^{4a + 4H - u}$；
3. **多项式环 Heath-Brown 恒等式**搭配逐素 1D Weil Kloosterman Type I（$\Delta_I = n - \frac{3}{2}u$），避免 2 因子 Vaughan 的 $\Delta_I / 2$ 折半损失。

### 2.1　精确分式加性能量定理（PROVED）

对整数 $a, H \ge 1$ 及素元 $p \in \mathcal{P}_u$（$u > \max(a, H)$），定义精确有理分式加性能量与模 $p$ 分式加性能量：
$$
\mathcal{N}_{\mathrm{exact}}(a, H) := \#\left\{A_1, A_2, A_3, A_4 \in \mathcal{M}_a,\ y_1, y_2, y_3, y_4 \in V_H \setminus \{0\} : \frac{y_1}{A_1} + \frac{y_2}{A_2} = \frac{y_3}{A_3} + \frac{y_4}{A_4} \text{ 在 } \mathbb{F}_3(T) \text{ 中}\right\},
$$
$$
E_2^{\mathrm{frac}}(a, H;\, p) := \#\left\{A_1, A_2, A_3, A_4 \in \mathcal{M}_a,\ y_1, y_2, y_3, y_4 \in V_H \setminus \{0\} : \frac{y_1}{A_1} + \frac{y_2}{A_2} \equiv \frac{y_3}{A_3} + \frac{y_4}{A_4} \pmod p\right\} .
$$

**定理 2.1（精确分式加性能量，PROVED）。** 对一切正整数 $a, H$ 与 $u > \max(a, H)$：
1. **精确有理界：**
   $$
   \mathcal{N}_{\mathrm{exact}}(a, H) \;\ll\; 3^{\,2a + 2H + (H - a)_+ + o(a + H)} \;=\; 3^{\,2a + 2H + o(a + H)} + 3^{\,a + 3H + o(a + H)} .
   \tag{2.1}
   $$
   特别地，当 $H \le a$ 时 $\mathcal{N}_{\mathrm{exact}}(a, H) \ll 3^{2a + 2H + o(a + H)}$，与平凡对角同阶（零超额）。
2. **逐素精确等式：** 若 $3a + H \le u$，则对**每一枚**素元 $p \in \mathcal{P}_u$，精确有 $E_2^{\mathrm{frac}}(a, H;\, p) = \mathcal{N}_{\mathrm{exact}}(a, H)$。
3. **素模平均最优界：** 对任意 $a, H < u$，
   $$
   \frac{1}{|\mathcal{P}_u|} \sum_{p \in \mathcal{P}_u} E_2^{\mathrm{frac}}(a, H;\, p)
   \;\le\; \mathcal{N}_{\mathrm{exact}}(a, H) \;+\; \left\lfloor \frac{3a + H - 1}{u} \right\rfloor \frac{3^{4a + 4H} - \mathcal{N}_{\mathrm{exact}}(a, H)}{|\mathcal{P}_u|}
   \;\ll\; 3^{\,2a + 2H + (H - a)_+ + o(n)} \;+\; 3^{\,4a + 4H - u + o(n)} .
   \tag{2.2}
   $$
   并且对每一枚 $p \in \mathcal{P}_u$，由 $R/p$ 上的 Cauchy–Schwarz 恒有下界 $E_2^{\mathrm{frac}}(a, H;\, p) \ge (3^a(3^H - 1))^4 / 3^u \asymp 3^{4a + 4H - u}$，故 (2.2) 的非零项已达信息论下界。

*证明。*
**(1) 证 (2.1)：** 对每个分式 $y/A$（$A \in \mathcal{M}_a,\ y \in V_H \setminus \{0\}$），令 $c = \gcd(A, y)$ 首一（次数 $e \in [0, \min(a, H-1)]$），写 $A = c A',\ y = c y'$，其中 $(A', y') = 1$，$A' \in \mathcal{M}_{a - e},\ y' \in V_{H - e} \setminus \{0\}$。每个最简分式 $y'/A'$ 恰有 $3^e$ 个原表示。按 $(e_1, e_2)$ 划分 $S(R) = \sum_{e_1, e_2} S_{e_1, e_2}(R)$（至多 $n^2$ 对），由 Cauchy–Schwarz，
$$
\mathcal{N}_{\mathrm{exact}}(a, H) = \sum_{R \in \mathbb{F}_3(T)} S(R)^2 \;\le\; n^2 \sum_{e_1, e_2} 3^{2 e_1 + 2 e_2} \sum_{R} \widetilde{S}_{e_1, e_2}(R)^2 ,
$$
其中 $\widetilde{S}_{e_1, e_2}(R)$ 计最简分式对 $y_1'/A_1' + y_2'/A_2' = R$（$a_i := a - e_i,\ h_i := H - e_i$，注意 $a_1 - h_1 = a_2 - h_2 = a - H$）。

- 当 $R = 0$ 时，$y_1' A_2' = -y_2' A_1'$ 与互素性迫使 $A_1' = A_2'$ 且 $y_1' = -y_2'$（仅 $a_1 = a_2$ 时有解，共 $3^{a_1 + h_1}$ 个），平方乘 $3^{4e_1}$ 得 $3^{2a + 2H}$。
- 当 $R = N/D \ne 0$（$(N, D) = 1,\ D$ 首一，$d_D = \deg D$）时，令 $g = \gcd(A_1', A_2')$，$A_1' = g U_1,\ A_2' = g U_2$，其中 $(U_1, U_2) = 1$，记 $u_i = \deg U_i$。因 $(y_1', U_1) = (y_2', U_2) = (U_1, U_2) = 1$，分子 $y_1' U_2 + y_2' U_1$ 与 $U_1 U_2$ 互素，故约分仅发生于 $g$ 上：写 $g = g_0 m_0$ 使 $D = g_0 U_1 U_2$ 且 $y_1' U_2 + y_2' U_1 = N m_0$。由此有精确次数恒等式 $d_m := \deg m_0 = a_1 - u_1 - \deg g_0 = a_1 + u_2 - d_D = a_2 + u_1 - d_D$，特别地 $u_1 - u_2 = a_1 - a_2 = h_1 - h_2$。固定 $(u_1, u_2, d_D, d_m)$（共 $O(n^4)$ 档）：
  - **最大重数上界：** 固定 $(N, D)$ 后，$U_1, U_2$ 为 $D$ 的互素因子（至多 $3^{o(a+H)}$ 种选法），$g_0 = D/(U_1 U_2)$ 唯一确定；再选 $m_0 \in \mathcal{M}_{d_m}$（$3^{d_m}$ 种）；线性方程 $y_1' U_2 + y_2' U_1 = N m_0$ 唯一确定 $y_1' \bmod U_1$，故 $(y_1', y_2') \in V_{h_1} \times V_{h_2}$ 至多 $3^{(h_1 - u_1)_+}$ 组解。因此 $\max_{N, D} \widetilde{S}(N/D) \le 3^{d_m + (h_1 - u_1)_+ + o(a + H)}$。
  - **总重数上界：** 固定 $(U_1, U_2, g_0, y_1', y_2')$（共 $3^{u_1 + u_2 + \deg g_0 + h_1 + h_2} = 3^{d_D + h_1 + h_2}$ 组），因 $R \ne 0$，分子 $y_1' U_2 + y_2' U_1 \ne 0$，其因子 $m_0$ 至多 $3^{o(a + H)}$ 种选法！故 $\sum_{N, D \ne 0} \widetilde{S}(N/D) \le 3^{d_D + h_1 + h_2 + o(a + H)}$。
  - **两式相乘并代入 $d_D + d_m = a_1 + u_2$：**
    $$
    \sum_{N, D \ne 0} \widetilde{S}(N/D)^2 \;\le\; 3^{\,a_1 + u_2 + h_1 + h_2 + (h_1 - u_1)_+ + o(a + H)} .
    $$
    若 $u_1 \ge h_1$，由 $u_2 \le a_2$ 得指数 $\le a_1 + a_2 + h_1 + h_2$；若 $u_1 < h_1$，由 $u_2 - u_1 = h_2 - h_1$ 得指数 $= a_1 + h_1 + 2 h_2 = (a_1 + a_2 + h_1 + h_2) + (H - a)$。最后乘回 $3^{2 e_1 + 2 e_2}$，$e_1, e_2$ 精确抵消，得 $3^{2a + 2H + (H - a)_+ + o(a + H)}$。

**(2)–(3) 证逐素等式与 (2.2)：** 通分得 $\frac{y_1}{A_1} + \frac{y_2}{A_2} \equiv \frac{y_3}{A_3} + \frac{y_4}{A_4} \pmod p$ 当且仅当 $p \mid \Delta(A, y)$，其中 $\Delta(A, y) := (y_1 A_2 + y_2 A_1) A_3 A_4 - (y_3 A_4 + y_4 A_3) A_1 A_2$ 的次数严格小于 $3a + H$（最高次至多 $3a + H - 1$）。若 $3a + H \le u$，则 $\deg \Delta < u = \deg p$，故 $p \mid \Delta \iff \Delta = 0$，即得 (2)。一般地，$\Delta = 0$ 的 $\mathcal{N}_{\mathrm{exact}}(a, H)$ 个元组被全部 $|\mathcal{P}_u|$ 枚素元整除，而每个 $\Delta \ne 0$ 的非零多项式至多被 $\lfloor (3a + H - 1)/u \rfloor$ 枚次数 $u$ 的素元整除，交换求和即得 (2.2)。$\square$

### 2.2　多项式环 Heath-Brown 恒等式与 Type I / Type II 覆盖（PROVED）

**引理 2.2（多项式环 Heath-Brown 恒等式，PROVED）。** 在首一多项式卷积代数中，设 $L(N) = \deg N = (1_+ * \Lambda)(N)$。对任意正整数 $v, k, Z$ 满足 $k(Z + 1) > v$，对一切 $q \in \mathcal{M}_v$ 恒有精确恒等式：
$$
\Lambda(q) \;=\; \sum_{j=1}^k (-1)^{j - 1} \binom{k}{j} \big(\mu_{\le Z}^{* j} * 1_+^{* (j - 1)} * L\big)(q) .
\tag{2.3}
$$

*证明。* 因 $(\delta_1 - \mu_{\le Z} * 1_+)(N)$ 在 $\deg N \le Z$ 上恒为零，其 $k$ 重卷积支撑在 $\deg N \ge k(Z + 1) > v$，故 $(\delta_1 - \mu_{\le Z} * 1_+)^{* k} * \Lambda$ 在 $\mathcal{M}_v$ 上恒为零；展开二项式并用 $1_+ * \Lambda = L$ 即得 (2.3)。$\square$

**定理 2.3（无条件 $8\min(u, v) + 7\max(u, v) < 8n$ 消去定理，PROVED）。** 固定任意 $\eta > 0$。对一切容许参数 $(\lambda_0, h)$ 及全部满足
$$
K < u, v < n - T, \qquad 8\min(u, v) + 7\max(u, v) \;\le\; (8 - \eta) n
\tag{2.4}
$$
的次数对 $(u, v)$，存在仅依赖 $\eta$ 的常数 $c > 0$，使对任意首一 $D, E$（$d + e \le \eta_0 n,\ \eta_0 := \eta / 10^4,\ (D, E) = (DE, h) = 1$），有素模平均渐近公式：
$$
\frac{u v}{3^n} \sum_{\substack{p \in \mathcal{P}_u,\ q \in \mathcal{P}_v,\ R \in \mathcal{M}_{n-u},\ S \in \mathcal{M}_{n-v} \\ q S = \lambda_0 p R + h,\ D \mid R,\ E \mid S,\ (pR, h) = 1}} 1
\;=\; \frac{\varphi(h)}{|h|\,|D E|} + O_\eta\!\left(3^{-c_\eta n}\right) .
\tag{2.5}
$$
从而在全部区域 (2.4) 上无条件成立 $C_{u, v} \ll_\eta 3^{-c T}$ 且 $\widetilde{C}_{u, v} = O_{\eta, A}(n^{-A})$（$\forall A > 0$），故 S276 (3.5) 升级为：
$$
\boxed{\;\mathbb{E}_F[\Lambda(F)\Lambda(G)] \;=\; \mathfrak{S}(h) + \sum_{\substack{K < u, v < n - T \\ 8\min(u,v) + 7\max(u,v) > (8 - \eta)n}} \widetilde{C}_{u,v} + o(1) .\;}
\tag{2.6}
$$

*证明。* 由对称性设 $u \le v$（否则用逆变换 $(\lambda_0^{-1}, -\lambda_0^{-1}h)$ 交换两侧）。取 $\delta := \eta / 100$，记 $H_0 := u + v - n$。依 S276 §3.2 容斥 $B \mid (h, S/E)$，$d_B > \eta_0 n$ 的尾在 $R$ 层直接控为 $O(3^{-\eta_0 n + o(n)})$；余下固定 $B$（$b_0 := d_B \le \eta_0 n$），令 $M = p D$（$m = u + d$），$z = n - v - e - b_0$，$H = (m - z)_+ = H_0 + d + e + b_0$。用 $\frac{1}{v}\Lambda(q)$ 代换 $\mathbf{1}_{q \in \mathcal{P}_v}$：删去 $q = p$、$q \mid h$ 及高次素幂 $q = r^k$（$k \ge 2$，总数 $O(3^{v/2})$，每个 $Z$ 至多 $1 + 3^{z - u - d}$ 个解）的相对误差至多 $O(3^{-v/2} + 3^{u + v/2 - n + \eta_0 n})$；在 (2.4) 下 $u + \frac{v}{2} < \frac{1}{8}(8u + 7v) \le (1 - \frac{\eta}{8})n$，故高幂误差指数小。

对 $\Lambda(q)$ 应用引理 2.2，设
$$
a_{\min} := 3u + v - 2n + 3\delta n, \qquad a_{\max} := 4n - 4u - 3v - 3\delta n, \qquad \Delta_I := n - \frac{3}{2} u - 3\delta n .
$$
由 (2.4) 与 $K < u \le v$，验证五条严格不等式：
- $a_{\min} \ge 2\delta n > 0$（因 $3u + v - 2n \ge -8T = o(n)$）；
- $a_{\min} - H = (2u - n) + 3\delta n - (d + e + b_0) \ge 2\delta n > 0$；
- $a_{\min} - (v - u) = (4u - 2n) + 3\delta n \ge 2\delta n > 0$（故凡 $a > a_{\min}$ 皆自动满足 $b' := v - a < u$）；
- $2 a_{\max} - v = (8n - 8u - 7v) - 6\delta n \ge 0.94\eta n > 0$；
- $a_{\max} - 2 a_{\min} = (8n - 8u - 7v) + 2(v - u) - 9\delta n \ge 0.91\eta n > 0$；
- $\Delta_I - a_{\min} = \frac{3}{8}(8n - 8u - 7v) + \frac{13}{8} v - \frac{3}{2} u - 6\delta n > \frac{1}{16} n > 0$。

取 $Z := \lfloor a_{\min} \rfloor$ 与 $k := \lfloor v/(Z+1) \rfloor + 1 = O_\eta(1)$，则 (2.3) 将 $\Lambda(q)$ 分解为 $n^{O_\eta(1)}$ 个定次数档卷积，且每个 $\mu_{\le Z}$ 因子次数 $\le a_{\min}$。对每个次数档：
- **情形 1（Type II）：** 若存在单个光滑因子 $n_i \in (a_{\min}, a_{\max})$，或全部次数 $\le a_{\min}$ 的因子总和 $> a_{\min}$（贪心累加必落入 $(a_{\min}, 2a_{\min}] \subset (a_{\min}, a_{\max})$），则得到分解 $q = A B'$，其中 $a = \deg A \in (a_{\min}, a_{\max})$，$b' = v - a < u$，$|\alpha(A)|, |\beta(B')| \le \tau_{2k} = 3^{o(n)}$。
  按 S276 (3.4) 展开 $Z \in \mathcal{M}_z$，零频给出精确主项。对非零频 $0 \ne y \in V_H$，由 CRT 拆开模 $p D$（因 $d < u$ 必 $(p, D) = 1$）：
  $$
  \psi_{pD}\!\left(y\left(\frac{h}{A B' E B} - T^z\right)\right)
  = \psi_p\!\left(\frac{h}{B' E B D} \cdot \frac{y}{A} - \frac{y T^z}{D}\right) \cdot \psi_D\!\left(y\left(\frac{h}{A B' E B p} - \frac{T^z}{p}\right)\right) .
  $$
  固定剩余类 $(A_0, B_0') \bmod D$（至多 $3^{2d}$ 对，取绝对和），再按 $p \equiv p_0 \pmod D$ 划分 $\mathcal{P}_u$（不交划分，无损）。一旦 $(p_0, A_0, B_0') \bmod D$ 固定，第二因子 $\omega_D(y)$ 仅依赖 $y$。对 $B' \in \mathcal{M}_{b'}$（$B' \equiv B_0' \bmod D$，因 $b' < u$ 映射 $B' \mapsto \frac{h}{B' E B D} \bmod p$ 严格单射！）用四次 Hölder 并扩至全部 $X \in R/p$，随后对 $p \in \mathcal{P}_u$ 做四次幂平均并应用定理 2.1 (2.2)（因 $a > a_{\min} > H$，$(H - a)_+ = 0$）：
  $$
  \left(\frac{1}{|\mathcal{P}_u|}\sum_{p \in \mathcal{P}_u} |\Sigma(p)|\right)^4
  \;\ll\; 3^{3b' + u + o(n)} \cdot \Big(3^{2a + 2H} + 3^{4a + 4H - u}\Big) .
  $$
  两项相对目标 $3^{4v}$ 的指数分别为 $(3u + v - 2n - a) + O(\eta_0 n) \le -2\delta n$ 与 $(a + 4u + 3v - 4n) + O(\eta_0 n) \le -2\delta n$。开四次方并乘回 $3^{2d} \le 3^{2\eta_0 n}$ 及多项式档数，得总相对误差 $O_\eta(3^{-\frac{1}{3}\delta n})$。
- **情形 2（Type I）：** 否则不存在 $(a_{\min}, a_{\max})$ 中的因子且小因子总和 $S_{\mathrm{small}} \le a_{\min}$，剩余因子均为次数 $\ge a_{\max}$ 的光滑盒。因 $2 a_{\max} > v$，剩余光滑盒数 $L$ 只能为 $L = 1$！于是存在唯一光滑盒 $B' \in \mathcal{M}_{v - a}$（$a = S_{\mathrm{small}} \le a_{\min} < \Delta_I$）。逐枚固定 $p \in \mathcal{P}_u$ 与 $A \in \mathcal{M}_a$（$(A, pD) = 1$），按 $B' \equiv B_0' \pmod D$（唯一确定 $Z \equiv Z_0 \pmod D$）将 $B' Z \equiv h(AEB)^{-1} \pmod{pD}$ 降到模 $p$ 上两个仿射线性盒之积：若 $v - a - d \ge u$ 则误差精确为零；否则完成两个仿射盒（归一 Fourier $\ell^1$-范数均为 1）并用 1D Weil Kloosterman 界 $2 \cdot 3^{u/2}$ 逐类控制，对 $\varphi(D)$ 个 $B_0'$ 求和得误差 $\le 2 \cdot 3^{u/2 + d}$。相对主项 $3^{n - a - u - d - e - b_0}$ 的净指数为 $\frac{3}{2}u + a + 2d + e + b_0 - n \le -2\delta n$。

合并全部 Heath-Brown 档，完成 (2.5) 证明。随后完全照搬 S276 §3.3 的 Euler 抵消、Bonferroni 小素筛（$d_{L_i} \le T/8$，并入 $([D, L_1], [E, L_2])$ 后总度仍为 $O(n^{1/6}) \ll \eta_0 n$）与完整层大平方去除，即得 $C_{u,v} \ll_\eta 3^{-cT}$、$\widetilde{C}_{u,v} = O_{\eta, A}(n^{-A})$ 及 (2.6)。$\square$

**注记（$L^4$ 的全局最优性与扩张量，PROVED）：** 若以插值矩 $L^{2 + 2\lambda}$（$\lambda \in [0, 1]$）替代 $L^4$，在 $a = v/2$ 处 $M_2 = 3^{u + a + H}$ 而 $M_4 = 3^{4a + 4H}$，净指数 $E(\lambda) = (1 - \lambda)(2u - n) + \lambda(a + 4u + 3v - 4n)$ 关于 $\lambda$ 严格线性递减（因 $2u - n \ge 0$），故全局最优值严格取在 $\lambda = 1$（即 $L^4$）。面积对比：$u + v > n$ 之上的已删区域由 S276 的 $\frac{1}{2}(1/50)^2 = \frac{1}{5000}$ 跃升为四边形 $[(1/2,1/2), (1/2,4/7), (8/15,8/15), (4/7,1/2)]$ 的面积 $\frac{1}{14}\cdot\frac{1}{30} = \frac{1}{420}$，扩张比精确为 $\frac{250}{21} \approx 11.9048\times$。

### 2.3　深水区角色反转进展与精确极限（PROVED + WALL）

1. **深水区 $p$-侧 Type I 全段打通（PROVED）：** 在深水区（$u$ 接近 $n$，余因子 $R \in \mathcal{M}_{n-u}$ 变短），将 Vaughan / Heath-Brown 应用于较小大素 $p = P_1 P_2$。对于 Type I 项（$P_2 \in \mathcal{M}_{u - p_1}$ 为完整首一盒），方程 $q S - \lambda_0 P_1 P_2 R = h$ 精确等价于同余 $q S \equiv h \pmod{P_1 R}$，其中**模数 $M := P_1 R$ 的次数为 $m = n - u + p_1$**！固定 $P_1, R$ 及短除数 $E \mid S$（$S = E S_0,\ S_0 \in \mathcal{M}_{s - e}$），按乘性特征 $\chi \bmod M$ 展开 $q S_0 \equiv h E^{-1} \pmod M$：
   - 若 $s - e \ge m$，则 $\mathcal{M}_{s-e}$ 覆盖完整模 $M$ 周期，全部非主特征和精确为零；
   - 若 $s - e < m$，用函数域 Weil RH $|\sum_{q \in \mathcal{P}_v} \chi(q)| \ll n 3^{v/2}$ 与 Parseval $\frac{1}{\varphi(M)}\sum_\chi |\sum_{S_0} \chi(S_0)|^2 = 3^{s-e}$，Cauchy–Schwarz 给出误差 $\ll n 3^{(v + s - e)/2} = n 3^{(n - e)/2}$，相对主项 $3^{n - e - m}$ 指数小只要 $m < \frac{n}{2} - \eta n$，即：
     $$
     \boxed{\; p_1 \;<\; u - \frac{n}{2} - \eta n \qquad \big(\forall\, u \in (n/2, n),\ \forall\, v \in (n/2, n - T)\big) .\;}
     \tag{2.7}
     $$
   这是纯粹的「角色反转」：以短余因子 $R$ 吞并 $P_1$ 作半度以内模数，在全深水区（无论 $v$ 多接近 $n$！）一举消除了 $p$-侧全部 Type I 项。

2. **深水区的三道精确极限（WALL）：**
   - **逐素乘性特征墙：** 固定单枚 $p \in \mathcal{P}_u$ 对 $A B S \equiv h \pmod p$ 展开乘性特征 $\chi \bmod p$ 并对 $\chi$ 取绝对值，即使假设全部特征和达 GRH 平方根界 $3^{a/2}, 3^{b/2}, 3^{s/2}$，仍有 $\frac{1}{\varphi(p)} \cdot 3^u \cdot 3^{(a+b+s)/2} = 3^{n/2}$，严格大于主项 $3^{n-u}$ 对一切 $u \ge n/2$。这正是 S276 与定理 2.3 必须使用**加性短频 $y \in V_H$** 而非乘性特征的根本原因。
   - **二元圆法 Parseval 墙：** 将 $C_{u,v}$ 写成 $\mathbb{T}$ 上积分 $\frac{uv}{3^n}\int F_v(\alpha) F_u(-\lambda_0\alpha)\mathbf{e}(-\alpha h)\,d\alpha$，因 $u, v > n/2$ 大素唯一，精确 Parseval 给出 $\|F_u\|_2 = (1+o(1)) 3^{n/2}/\sqrt{u}$，故 $\|F_u\|_\infty \ge \|F_u\|_2 = 3^{n/2}/\sqrt{u}$，任何 $L^\infty \times L^2$ 劣弧估计都至多给 $\sqrt{uv} \asymp n$，无法压破 $1$。
   - **超深水区 Type II 归约：** 当 $u, v \to n$（$r, s \to T$）时，在角点 $r = s = T + 1$ 有 $\Psi_T(R) = -\mu(R)$ 且 $\Psi_T(S) = -\mu(S)$，$p$-侧 Type II（$p = A B,\ \deg A \approx n/2$）连续退化为经典公开的移位素数双线性问题 $\sum_{A, B} \alpha(A)\beta(B)\Lambda(\lambda_0 A B + h)$；而企图保留 $\psi_p(-(y_1+y_2-y_3-y_4)T^s)$ 抵消 $E_2^{\mathrm{frac}}$ 非零项 $3^{4a+4H-u}$ 以突破 $8u+7v<8n$，在物理空间中严格等价于固定 $q = 3$ 下卷积 $f = \alpha * \mathbf{1}_{\mathcal{M}_s}$ 的算术级数四阶中心矩（Hooley 猜想级别）。

---

## 3　主攻口 2(b)：单边下界与平移自相关绕道的严格封顶（PROVED WALL）

### 3.1　特征 3 三周期单边下界与精确 $L^2$ 范数墙（PROVED）

**命题 3.1（特征 3 三周期单边不等式，PROVED）。** 对任意实函数 $U : \mathcal{M}_n \to \mathbb{R}$ 与任意非零移位 $h \in V_n \setminus \{0\}$，恒有精确恒等式：
$$
2\,\mathbb{E}_F\big[U(F) U(F + h)\big] + \mathbb{E}_F\big[U(F)^2\big]
\;=\; \frac{1}{3}\,\mathbb{E}_F\!\left[\big(U(F) + U(F + h) + U(F + 2h)\big)^2\right] \;\ge\; 0,
\tag{3.1}
$$
故 $\mathbb{E}_F[U(F)U(F+h)] \ge -\frac{1}{2}\mathbb{E}_F[U(F)^2]$（傅里叶侧对应 $\cos(\frac{2\pi}{3}\xi(h)) \in \{1, -\frac{1}{2}\}$）。

然而，评估 $\mathbb{E}_F[U(F)^2]$ 立即揭示尺度壁垒：
- 对 S276 的尖锐截断核 $U(N) = \sum_{d_p > K, d_R > T} d_p \Psi_T(R)$：由 $L(x, y) = \prod_p(1 - (x^{d_p} + y^{d_p} - (xy)^{d_p})/|p|) = \frac{(1-x)(1-y)}{1-xy} H(x,y)$ 且 $H(1,1) = 1$，得 $\mathbb{E}_R[\Psi_T(R)^2] = 1 + O(3^{-cT})$，从而
  $$
  \mathbb{E}_F\big[U(F)^2\big] \;=\; \sum_{n/2 < u < n - T} \big(u + O(1)\big) \;=\; \left(\frac{3}{8} + o(1)\right) n^2 \;\gg\; \mathfrak{S}(h) .
  $$
- 即使改用最优 Selberg 光滑截断 $\widetilde{\Lambda}_R(N) := \sum_{d_D \le R} \mu(D)(R - d_D)\mathbf{1}_{D \mid N}$（$R = \theta n < n/2$），同生成函数精确给出 $\mathbb{E}_F[\widetilde{\Lambda}_R(F)^2] = R + O(1)$，结合 $\mathbb{E}_F[\Lambda(F)^2] = n + O(1)$ 与 $\mathbb{E}_F[\Lambda(F)\widetilde{\Lambda}_R(F)] = R + O(1)$，余项 $U_R := \widetilde{\Lambda}_R - \Lambda$ 仍有
  $$
  \mathbb{E}_F\big[U_R(F)^2\big] \;=\; (1 - \theta) n + O(1) \;\ge\; \frac{n}{2} + O(1) \;\gg\; \mathfrak{S}(h) .
  \tag{3.2}
  $$

### 3.2　三行 Hayes 零 $1+1$ 反模型定理（PROVED WALL）

**定理 3.2（单边自相关与短模核改造的普适障碍，PROVED WALL）。** 对任意 $n \ge 4$，取容许移位目标 $h_{\mathrm{shift}} := T^{n-1}$（$\lambda_0 = 1$）或容许哥德巴赫目标 $h_{\mathrm{gb}} := 2T^n + T^{n-1}$（$\lambda_0 = -1$）。在 $\mathcal{M}_n$ 上定义非负实函数：
$$
\Lambda_{\mathrm{fake}}(F) \;:=\; 3 \cdot \mathbf{1}_{c_{n-1}(F) = 0} \cdot \Lambda(F) \;\ge\; 0,
\tag{3.3}
$$
其中 $c_{n-1}(F) = [T^{n-1}](F) \in \mathbb{F}_3$ 为次高项系数。则：
1. **真素支撑与非负性：** $\operatorname{supp}(\Lambda_{\mathrm{fake}}) \subseteq \operatorname{supp}(\Lambda)$ 且 $\Lambda_{\mathrm{fake}}(F) \in \{0, 3\Lambda(F)\}$。
2. **逐点严格零 $1+1$：** 对每一个 $F \in \mathcal{M}_n$，若 $c_{n-1}(F) = 0$ 则 $c_{n-1}(F + T^{n-1}) = 1 \ne 0$ 且 $c_{n-1}(2T^n + T^{n-1} - F) = 1 \ne 0$，故
   $$
   \Lambda_{\mathrm{fake}}(F)\,\Lambda_{\mathrm{fake}}(G) \;\equiv\; 0 \qquad (\forall\, F \in \mathcal{M}_n) .
   $$
3. **半度以内全部算术级数分布精确一致（无条件 Hayes Weil RH）：** 条件 $c_{n-1}(F) = 0$ 由无穷远导子次数为 2 的 Hayes 特征 $\chi_\infty$ 检测（$\mathbf{1}_{c_{n-1}(F)=0} = \frac{1}{3}\sum_{\chi_\infty} \chi_\infty(F)$）。由函数域 Weil 黎曼猜想，对**一切**模 $m$（$d_m \le \lfloor n/2 \rfloor - 2T$）及**一切**剩余类 $a \bmod m$，
   $$
   \mathbb{E}_{F \in \mathcal{M}_n}\big[\mathbf{1}_{F \equiv a \bmod m}\,\Lambda_{\mathrm{fake}}(F)\big]
   \;=\; \frac{\mathbf{1}_{(a, m) = 1}}{\varphi(m)} + O\!\left(n \cdot 3^{-n/2}\right) .
   \tag{3.4}
   $$
4. **对任意短除数核 $M(F)$ 强制击穿单边下界：** 对**任意**截断核 $M(F) = \sum_{d_d \le W} \lambda_d \mathbf{1}_{d \mid F}$（$W \le \lfloor n/2 \rfloor - T$，包括 S276 的 $M(F)$、Selberg 权、任意 GPY 权）并令 $U_{\mathrm{fake}}(F) := M(F) - \Lambda_{\mathrm{fake}}(F)$，由 (3.4) 立即重现 S276 (2.6) 的全部交叉正交，从而
   $$
   0 \;\equiv\; \mathbb{E}_F[\Lambda_{\mathrm{fake}}(F)\Lambda_{\mathrm{fake}}(G)] \;=\; \mathfrak{S}(h) + \mathbb{E}_F\big[U_{\mathrm{fake}}(F) U_{\mathrm{fake}}(G)\big] + O(3^{-cT}),
   $$
   即 $\mathbb{E}_F[U_{\mathrm{fake}}(F) U_{\mathrm{fake}}(G)] = -\mathfrak{S}(h) + O(3^{-cT})$！

*(注：对一般小次数移位如 $h = 1$，将 $c_{n-1}(F)$ 替换为模某素元 $P$（$d_P = W + 1, P \nmid h$）的加性字符 $[AF]_P$（使 $[Ah]_P = 1$）作用于 S276 §4.2 基模 $w_{\mathrm{base}}$，因 $d_m + d_P \le 2W + 1 < n$，同样在全部 $d_m \le W$ 上严格零偏差且零 $1+1$。)*

**结论：** 任何仅使用「$\Lambda \ge 0$、全部半度算术级数分布、以及 $U = M - \Lambda$ 是同一实函数的平移/反射自相关（含 Bochner 正定性、特征 3 三周期、自由调整 $M$ 与 $\Psi_T$）」的方案，在逻辑上均**无法排除 $\Lambda_{\mathrm{fake}}$**，因此绝不可能绕过双侧合数方程 $q S - \lambda_0 p R = h$ 迫出 $\mathbb{E}_F[U(F)U(G)] > -\mathfrak{S}(h)$。这也从反面印证了主攻口 2(a) 的显式双侧分解（利用 $U(P) = 0$ 排除 $\Lambda_{\mathrm{fake}}$ 后直攻 $\widetilde{C}_{u,v}$）是推进真 $1+1$ 的唯一实质战场。

---

## 4　零浮点精确机检与双独立复跑审计记录（FINITE）

独立脚本 [`verify_s277_high_rank_and_uu_f3.py`](verify_s277_high_rank_and_uu_f3.py) 仅使用 Python 3.14 标准库，全篇零浮点（`int` / `Fraction` / 精确 $\mathbb{Z}[\omega]$），经内置 AST 自检确认 0 个浮点字面量、0 个 `/` 除法运算符、0 个禁入模块/调用。

### 4.1　套件汇总表（共 `71,499` 项精确检查，0 失败）

| 套件 | 核验内容 | 精确检查数 | 关键量化输出（均来自精确整数/有理运算） |
|---|---|---:|---|
| **Suite 0** | AST 零浮点自检 | `1` | 0 浮点字面量、0 `/` 运算符、0 警告 |
| **Suite 1** | 主攻口 1：双极点降维、缺陷对偶、Parseval、$C$-正交、二维 Kloosterman 核、$2k$-Hölder 代数账 | `48,293` | 2D 核 $\max |S|^2/q^2$: $q=9$ 为 `100/81` (`1.234567`), $q=27$ 为 `6400/729` (`8.779149`) $\le 16$；$D_0=2$ `var_bucket/mean_N0 = 5795.11/98.44`；$D_0=3$ `var_bucket/mean_N0 = 124917.25/417.00`，秩 0/1/2 $|\mathcal{B}_g|^2$ 均值 `26.87M / 31.44M / 25.24M` |
| **Suite 2** | 主攻口 2(a)：精确分式加性能量 $\mathcal{N}_{\mathrm{exact}}(a,H)$ 与全素模 $E_2^{\mathrm{frac}}(a,H;p)$ | `436` | 全部 $3a+H \le u$ 素元 100% 精确相等（如 `(1,1)` 在 $u=4,5$ 全 18、48 枚素元恒 $= 90$；`(1,2)` 在 $u=5$ 全 48 枚恒 $= 8100$）；全部 $3a+H > u$ 严格满足素模平均上界 (2.2) 与 Cauchy–Schwarz 下界 |
| **Suite 3** | 主攻口 2(a)：多项式环 Heath-Brown 恒等式 (2.3) | `13,116` | 穷举 $v = 1..7$ 全部 $3,279$ 个首一多项式 $\times\ k = 1,2,3,4$（$Z = \lfloor v/k \rfloor$），0 误差 |
| **Suite 4** | 主攻口 2(a)：新区域 $8\min(\alpha,\beta)+7\max(\alpha,\beta) \le 8 - \frac{1}{100}$ 精确有理认证与 $L^4$ 最优性 | `1,331` | 网格 `78` 点全部 6 项余量严格为正；面积由 `1/5000` 扩至 `1/420`（精确扩张 `250/21` = `11.904761x`）；对角/边界超额扩张 `10/3` (`3.333x`) / `25/7` (`3.571x`) |
| **Suite 5** | 主攻口 2(b)：特征 3 三周期恒等式、Selberg $L^2$ 范数与 Hayes 零 $1+1$ 反模型 $\Lambda_{\mathrm{fake}}$ | `8,322` | $n = 4..7$ 穷举全部 $3^n$ 首一多项式：$\Lambda_{\mathrm{fake}}$ 移位/哥德巴赫 $1+1$ 恒为 `0/0`（真 $\Lambda$ 为 `72/136`, `210/410`, `612/1212`, `1666/3332`）；半度全模全类 `max_disc^2 * 3^n` 有界（`2.37`–`7.41`）；$\mathbb{E}[U_{\mathrm{fake}}(F)U_{\mathrm{fake}}(G)]$ 精确匹配 $-\mathbb{E}[MM]$ |

### 4.2　精确分式加性能量实测摘要（Suite 2，FINITE）

| $(a, H)$ | $\mathcal{N}_{\mathrm{exact}}(a, H)$ | 基准 $3^{2a+2H} + 3^{a+3H}$ | 比值 | 代表素模测试 $(u, |\mathcal{P}_u|)$ | 模式 | 实测 $[\min, \max]$ / 均值 vs 理论平均上界 (2.2) |
|---|---:|---:|---:|---|---|---|
| $(1, 1)$ | `90` | `162` | `0.555555` | $(4, 18),\ (5, 48)$ | 精确 ($3a+H \le u$) | 恒为 `90` / `90.00` vs `90.00` |
| $(1, 2)$ | `8,100` | `2,916` | `2.777777` | $(5, 48)$ | 精确 ($3a+H \le u$) | 恒为 `8100` / `8100.00` vs `8100.00` |
| $(2, 1)$ | `990` | `972` | `1.018518` | $(4, 18) \to (6, 116)$ | $p$-平均 ($3a+H > u$) | $u=4$: `[1686, 2166]` 均 `1870.00` $\le$ `6767.00`；$u=6$: `[990, 1086]` 均 `1019.79` $\le$ `1886.43` |
| $(2, 2)$ | `64,044` | `13,122` | `4.880658` | $(5, 48)$ | $p$-平均 ($3a+H > u$) | `131868` / `131868.00` $\le$ `622581.75` |
| $(3, 1)$ | `9,090` | `7,290` | `1.246913` | — | 精确有理 | $H \le a$ 零超额确认 |
| $(3, 2)$ | `517,068` | `78,732` | `6.567443` | — | 精确有理 | $H \le a$ 零超额确认 |

### 4.3　双独立复跑审计记录

执行两次完全独立的 `py -3.14 -I -B E:\AI\research-char2-wall-20261212\theory\scouts\verify_s277_high_rank_and_uu_f3.py`（Python `3.14.4`，PowerShell `Get-FileHash -Algorithm SHA256` 独立复核）：

- **脚本 SHA-256：** `5c8b70f703a5f80e5bd3e41aee2ad914ffb0cd060bc0aac630d3f996aa2e9a38`
- **Run A：** `71,499` 项精确检查全通过，`0` 失败，`0` 警告，退出码 `0`，耗时 `75,063 ms`。
- **Run B：** `71,499` 项精确检查全通过，`0` 失败，`0` 警告，退出码 `0`，耗时 `74,885 ms`（除耗时行外，stdout 逐字节完全一致；SHA-256 一致）。
- **文件边界核查：** 本轮仅在 `E:\AI\research-char2-wall-20261212\theory\scouts\` 新增 [S277_CREATIVE_BREAKTHROUGH_HIGH_RANK_AND_UU_F3.md](S277_CREATIVE_BREAKTHROUGH_HIGH_RANK_AND_UU_F3.md) 与 [verify_s277_high_rank_and_uu_f3.py](verify_s277_high_rank_and_uu_f3.py)，未改动任何既有文件。
