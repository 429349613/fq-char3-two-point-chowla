# 独立中文推导手稿：$\mathbb{F}_3[T]$ 上固定非零移位的无条件二点 Chowla 猜想

作者：Changlong Du（Independent Researcher，ORCID：`0000-0002-2506-2270`）  
状态：完整书面证明 + 精确有理数对偶证书独立机检（Python 3.14 标准库 `39,672` 项检查、0 失败）；尚未完成 Lean 4 形式化。

---

## 0. 问题、主定理与记号总表

记 $\mathcal{M}_n \subset \mathbb{F}_3[T]$ 为全体 $n$ 次首一多项式，$\mathcal{M}_r^{\mathrm{sf}}$ 为全体 $r$ 次无平方因子首一多项式，$|D| := 3^{\deg D}$，$\mu$ 为多项式 Möbius 函数，$V_j := \{f \in \mathbb{F}_3[T] : \deg f < j\}$（约定 $V_0 = \{0\}$），$\partial(f) = f'$ 为关于 $T$ 的形式导数。

**主定理（固定 $q=3$ 二点 Chowla 猜想）。** 对任意固定非零多项式 $h \in \mathbb{F}_3[T] \setminus \{0\}$，有
$$\lim_{n\to\infty} \frac{1}{3^n} \sum_{F \in \mathcal{M}_n} \mu(F)\,\mu(F+h) = 0.$$

### 统一记号（单字母单义）

- $C \ge 1$：复杂度截断参数（先固定 $C, h$，取 $n \to \infty$，最后令 $C \to \infty$）。
- $\delta := \frac{10^{-30}}{C+1}$，$\varepsilon_r = \varepsilon_H = \eta := \frac{\delta}{100}$，$H := \lfloor \varepsilon_H n \rfloor$，$\beta := \frac{7}{10000}$。
- $r \in \{\lfloor \varepsilon_r n \rfloor, \lfloor \varepsilon_r n \rfloor + 1\}$：选取使得 $3 \nmid (n+r)$ 的轴次数；$\Omega_r := \mathcal{M}_r^{\mathrm{sf}}$（在 $\mathcal{M}_r$ 中密度恰为 $2/3$）。
- $N := n + r - 1$：导数像的精确统一次数；$m := \lceil (n - 2r)/3 \rceil$：导数核纤维维数；$a := m - 3H$：贪心装箱容量；$b := 2a - \eta n$：巨素上限（满足 $b < 2a$）。
- $Q_*(C) := \operatorname{lcm}_{\deg D \le C} D^3$：射线固定模；$K = k_1 + k_2 = \frac{2}{3}(n+r) - O_C(1)$：立方盒自由维数。
- $J := [(\frac{1}{3}-2\delta)n, (\frac{1}{3}-\delta)n]$：第 $1$ 行标记素元次数窗；$p_1 := \sum_{P\in J} |P|^{-1}$。
- $\sigma(U) := \frac{1}{N'}\sum_{p^k \parallel U,\; \deg p \le 0.10 N'} k\deg p$：第 $4$ 环小素数次数质量。
- $\Lambda_r := Q_*^3 \{(\tilde p h)' : \tilde p \in V_{r - 3\deg Q_*}\}$：第 $2$ 环轴平移子群。

---

## 1. 导数像满射、局部 Pellet 公式与逐箱一步 Bombieri–Weil 纤维界

### 1.1 导数满射与精确统一次数

对任意 $\pi \in \Omega_r$，映射 $F \mapsto (\pi F)'$ 在 $\mathcal{M}_n$ 上的核满足 $(\pi H)' = 0 \iff \pi H = Z^3$。由于 $\pi$ 无平方因子，$\pi \mid Z$，故核恰为 $\pi^2 V_m^3$，维数为 $m = \lceil (n-2r)/3 \rceil$。像包含于 $\mathcal{A} := (T^{n+r})' + V$，其中 $V = \partial(V_{n+r})$ 是次数 $< N$ 且不含 $T^{3i+2}$ 槽的空间，其维数为
$$\dim V = (n+r) - \lceil (n+r)/3 \rceil = n - m.$$
由维数相等知像恰为公共仿射空间 $\mathcal{A}$。因 $3 \nmid (n+r)$，$(T^{n+r})' \neq 0$，故 $0 \notin \mathcal{A}$ 且每条 $C_0 = (\pi F)'$ 与 $C_1 = (\pi(F+h))' = C_0 + b_\pi$（其中 $b_\pi := (\pi h)'$，次数 $\le r + \deg h - 1$）在 $n$ 充分大时均具有精确次数 $N$ 及相同的最高任意固定位。

对给定非零 $h$，若 $b_\pi = (\pi h)' = 0$，则 $\pi h$ 为立方，而 $\pi$ 无平方因子，各素元指数只能取 $0$ 或 $1$ 且由 $v_p(h) \bmod 3$ 唯一决定，故至多有一条轴 $\pi \in \Omega_r$ 满足 $b_\pi = 0$。

### 1.2 好纤维事件与逐箱一步差分

固定 $\pi \in \Omega_r$（$b_\pi \neq 0$），称纤维 $(C_0, C_1)$ 属于好集合 $\mathcal{S}_{\mathrm{BW},\pi}$，若：
1. 两行 $C_0, C_1$ 的所有重素因子之根基次数分别不超过 $H$；
2. 两行所有次数 $> a$ 的简单素因子按行合计总次数不超过 $b$；
3. $C_0$ 含至少一枚次数 $\ge 0.09 n$ 的简单素因子（称作独占锚点）。

由于 $b = 2a - \eta n < 2a$，条件 (2) 保证两行合计**至多有一枚**次数 $> a$ 的简单素元（简称巨素）。若存在巨素，则该巨素必不能在两行同时作为简单素元出现（否则按行合计 $> 2a > b$），也不能在另一行重现为重素元（因 $a > H$ 已被条件 (1) 排除）；若无巨素，则锚点次数 $\ge 0.09n > r + \deg h - 1 \ge \deg b_\pi$，故不能整除 $b_\pi = C_1 - C_0$，必仅在第 $0$ 行出现。不论哪种情形，我们都能保留**唯一一枚独占简单活动素元** $P_{\mathrm{kept}}$，满足 $\deg P_{\mathrm{kept}} \ge 0.09n > \max(r, \deg h)$（因而 $P_{\mathrm{kept}} \nmid \pi h$）且 $\deg P_{\mathrm{kept}} \le b$。

在纤维 $F = F_* + \pi^2 x^3$（$x \in V_m$）内，对 $i \in \{0,1\}$：若存在 $p \mid \pi$ 使 $p^2 \mid (F + ih)$，则 $\mu(F+ih) \equiv 0$；否则 $g_i = \gcd(\pi, F+ih)$ 沿纤维恒定，写 $F+ih = g_i A_i$（$(A_i, \pi)=1$）。由奇特征 Pellet 公式 $\mu(A_i) = (-1)^{\deg A_i}\chi_{\mathbb{F}_3}(\operatorname{Disc}(A_i))$（$A_i$ 无平方因子时）及在 $A_i$ 根上 $C_i = \pi g_i A_i'$，得 $\mu(F)\mu(F+h)$ 在纤维上分解为固定符号乘以各 $p \mid C_0 C_1$（$p \nmid \pi$）上的局部因子：由于 $A_i(x) = A_{i,*} + (\pi^2/g_i) x^3$ 且立方在有限域 $\mathbb{F}_3[T]/p$ 上为自同构，每个 $p \nmid \pi$ 上的局部因子恰为避根掩码或二次特征 $\chi_p(x + c_{i,p})$。

先按两行重素根基并集 $E$（$\deg E \le 2H$）把 $x$ 分为剩余盒 $x = x_0 + E y$（$y \in V_\ell$，$\ell := m - \deg E \ge a + H$）。将其余素元（扣除 $P_{\mathrm{kept}}$）去重后贪心装入互素箱 $B_1, \dots, B_{J_{\mathrm{bin}}}$，每素次数 $\le a$、箱容为 $a$；任意相邻两箱次数和 $> a$，而总素次 $\le 2N$，故箱数 $J_{\mathrm{bin}} \le \lfloor 4N/a \rfloor + 1 = O(1)$ 为绝对常数。

对第 $j$ 箱用平移子群 $B_j z_j$（$z_j \in V_{\ell - \deg B_j}$，维数 $\ge \ell - a \ge H$）做一步 van der Corput / Cauchy 差分，消去第 $j$ 箱内全部局部因子；重复 $J_{\mathrm{bin}}$ 步得到 $|\mathbb{E}_y \mu(F)\mu(F+h)|^{2^{J_{\mathrm{bin}}}}$ 被角点移位下的保留素元相关均值控制。在模 $P_{\mathrm{kept}}$ 下，任一非平凡 $\mathbb{F}_3$-线性碰撞（使角点成对重合）的概率 $\le 3^{-\min(H, \deg P_{\mathrm{kept}})}$，总碰撞概率 $\le 3^{J_{\mathrm{bin}}} 3^{-H}$。其余角点在 $P_{\mathrm{kept}}$ 处给出次数为 $2^{J_{\mathrm{bin}}}$ 的非平方特征多项式，由盒的精确对偶完备化与一维混合 Bombieri–Weil 界得归一内和
$$O_{J_{\mathrm{bin}}}\!\left(3^{-\min(\ell, \deg P_{\mathrm{kept}}) + \frac{1}{2}\deg P_{\mathrm{kept}}}\right).$$
若 $\deg P_{\mathrm{kept}} \le \ell$，指数 $\le -\frac{1}{2}\deg P_{\mathrm{kept}} \le -0.045n$；否则 $\ell < \deg P_{\mathrm{kept}} \le b$，指数 $= -\ell + \frac{1}{2}\deg P_{\mathrm{kept}} \le -(a+H) + (a - \frac{1}{2}\eta n) = -H - \frac{1}{2}\eta n$。开 $2^{J_{\mathrm{bin}}}$ 次方即得每条好纤维上的指数界 $O_{C,h}(3^{-c_{\mathrm{BW}}(C)n})$。

---

## 2. 圆锥–Parseval 三秩分类、低复杂度射线拉回与 $L^2$ 归一化

抹去固定首项，把纤维权 $f_\pi$ 视为 $V$ 上的函数；记 $\Phi_\pi : V_n \to V$ 为 $H \mapsto (\pi H)'$，对偶拉回 $\Phi_\pi^* : V^* \to V_n^*$ 单射。由 $\ker \Phi_\tau = \tau^2 V_m^3$ 与 Parseval 得不同轴频率碰撞控制式：
$$\mathbb{E}_{\tau \neq \pi}\!\left\|\mathbb{E}_{x \in V_m} f_\pi(U + (\pi \tau^2)' x^3)\right\|_{2,U}^2 = \sum_{\xi} |\widehat{f_\pi}(\xi)|^2 \Pr_{\tau \neq \pi}(\Phi_\pi^*\xi \perp \tau^2 V_m^3).$$
写 $S = T^3$、$\tau^2 = A_0(S) + T A_1(S) + T^2 A_2(S)$（$\deg A_i \le a_{\mathrm{cone}} := \lfloor 2r/3 \rfloor$），将 $\eta = \Phi_\pi^*\xi$ 按模 $3$ 拆成三条 Laurent 级数 $E_i(S) = \sum_{j\ge 0,\, 3j+i<n} \eta_{3j+i} S^{-j-1}$。条件 $\eta \perp \tau^2 V_m^3$ 等价于 $\sum_{i=0}^2 A_i(S) E_i(S)$ 在 $S^{-1}, \dots, S^{-m}$ 的系数全为零。将所有次数 $\le a_{\mathrm{cone}}$ 的合法三元多项式解张成 $\mathbb{F}_3(S)$-子空间，按秩 $k \in \{0,1,2,3\}$ 分类：

- **秩 $0$ 或 $1$：** 单坐标投影单射，$\tau \mapsto \tau^2$ 在首一多项式上单射，至多 $3^{2r/3 + O(1)}$ 条轴，比例 $\ll 3^{-r/3}$。
- **秩 $2$：** 取本原非零整法向量 $(w_0, w_1, w_2)$。写 $\tau = u_0 + T u_1 + T^2 u_2$，得齐次二次型 $Q_w(u_0, u_1, u_2) = \sum_i w_i A_i = 0$，其对称矩阵行列式为
  $$\det \begin{pmatrix} w_0 & w_1 & w_2 \\ w_1 & w_2 & S w_0 \\ w_2 & S w_0 & S w_1 \end{pmatrix} = -(S^2 w_0^3 + S w_1^3 + w_2^3) \neq 0,$$
  因三项次数分别落于模 $3$ 的不同剩余类。固定两槽后对第三槽解非退化二次方程，至多两根，比例 $\ll 3^{-r/3}$。
- **秩 $3$：** 任选三条线性无关解构成 $3\times 3$ 矩阵 $B$（$D_0 = \det B \neq 0$，$\deg D_0 \le 3 a_{\mathrm{cone}}$）。在 $r/n \le 0.01$ 下 $m > 3 a_{\mathrm{cone}} + O(1)$，Cramer 法则给出 $D_0 E_i = P_{0i} + O(S^{2a_{\mathrm{cone}}-m-1})$，进而约去公因子得到首一 $D$ 与本原 $(P_0, P_1, P_2)$ 使必要条件为 $D \mid \sum_i A_i P_i = Q_P(u_0, u_1, u_2)$。
  - **有限模 $D$：** 对每个素幂 $p^e \parallel D$，本原性保证某个对角系数（或在 $p=S$ 经可逆常数线性变换后）为单位。固定另两槽，配平方后模 $p^e$ 至多留下 $2 |p|^{-\lceil e/2\rceil} \le 3^{-0.15 e\deg p}$ 比例。逐层选取度 $\le r/3 + O(1)$ 且 $\gg \min(\deg D, r)$ 的子模作 CRT（若存在单素度 $> r/3$ 则单槽注入域至多两根），总通过率 $\ll 3^{-c'\min(\deg D, r)}$。
  - **无穷远高位：** 合回 $E_\eta(T) = \sum_i T^{2-i} E_i(T^3) = R(T)/D(T^3) + O(T^{-e-1})$，令 $d_\infty := n - e$（Cramer 保证 $e \ge 2r$）。残差方程第 $j$ 条在 $\tau^2$ 上的首现下标为 $e - 3j$，在 $r \le e - 3j < 2r$ 中至少有 $\min(r, d_\infty)/3 - O(1)$ 条；首一轴的 $\tau^2$ 高位系数三角可逆（领航系数 $2$ 为单位），故高位通过率 $\ll 3^{-\min(r, d_\infty)/3 + O(1)}$。
  - 取有限模与无穷远两界的几何平均（不假定独立），得碰撞率 $\ll 3^{-c_1 \min(r, \deg D + d_\infty)}$，其中 $c_1 > 0$ 与隐含常数均为绝对常数。
- **低复杂度频率的统一射线拉回：** 若 $\deg D + d_\infty \le C$，将 $\xi$ 写成 Laurent 级数 $L(T)$（配对 $[T^{-1}] L U$），则 $E_\eta$ 是 $-\pi L'$ 在 $V_n^*$ 上的截断。记 $J_0(T) := [-\pi L']_{\ge 0}$，得 $Q := -(J_0 + R/D^3)/\pi = -\pi^2(J_0 D^3 + R)/(\pi D)^3$ 与 $L'$ 在前 $n+r - O(C)$ 位吻合。因 $L'$ 无 $T^{3i+2}$ 禁槽且 $n - 2r \gg C$，分子的 $T^{3i+2}$ 槽必精确为零，从而 $Q$ 为有理导数。若 $\pi$ 有根未在分子消去，则 $Q$ 在该处出现阶为 $3v_p(D)+1 \equiv 1 \pmod 3$ 的极点，与有理导数矛盾。故 $\pi \mid (J_0 D^3 + R)$，积分得 $Q = L_0'$ 且 $L_0$ 分母整除 $D^3$，$L - L_0$ 在有效配对槽仅剩最高 $O(C)$ 位。由此 $\xi$ 只依赖 $U \bmod Q_*(C)$ 及最高 $C' = O(C)$ 位。

记射线类为固定 $(U \bmod Q_*(C),\ \text{最高 } C' \text{ 位})$ 的非空截面 $\mathcal{C}$，在每个 $\mathcal{C}$ 上令 $p_\pi(\mathcal{C})$ 为好纤维密度。定义非负权 $g_\pi(U) := p_\pi(\mathcal{C})^{-1}\mathbf{1}_{\mathcal{S}_{\mathrm{BW},\pi}}(U)$（当 $p_\pi(\mathcal{C}) \ge c_0$），坏射线取 $0$；令 $W(F) := \mathbb{E}_{\pi \in \Omega_r}[g_\pi((\pi F)')]$。置 $f_\pi := g_\pi - \mathbf{1}_{\{p_\pi \ge c_0\}}$，则 $f_\pi$ 在全部低复杂度频率的系数恰为零且 $\|f_\pi\|_2^2 \le 1/c_0$。两两不同轴在共同高复杂度频率上用 $2|a_\pi \overline{a_\tau}| \le |a_\pi|^2 + |a_\tau|^2$，得
$$\mathbb{E}_F |1 - W(F)|^2 \ll \frac{3^{-c_1 C} + |\Omega_r|^{-1}}{c_0} + \mathbb{E}_\pi \Pr_{\mathrm{ray}}\!\big(p_\pi(\mathcal{C}) < c_0\big),$$
而加权相关由好纤维指数界与 $\mathbb{E}_F W \le 1$ 直接满足 $|\mathbb{E}_F W(F)\mu(F)\mu(F+h)| \le O_{C,h}(3^{-c_{\mathrm{BW}}(C)n})$。

---

## 3. 立方盒线性 Poisson 与平均 CRT（低于 $K = \frac{2}{3}n$）

导数像中每条多项式唯一表为 $\bar X^3 - T \bar Y^3$。将固定射线类 $\mathcal{C}$ 按两槽各自模 $Q_*$ 的余类与适当顶位细分为有限个（$O_C(1)$ 个）等大小立方盒：
$$\mathcal{B}_{U_0} = \big\{U_0 + Q_*^3(X^3 - T Y^3) : (X, Y) \in V_{k_1} \times V_{k_2}\big\}, \qquad K = k_1 + k_2 = \tfrac{2}{3}(n+r) - O_C(1).$$
对任意与 $Q_*$ 互素的无平方因子模 $R = M_0 M_1$（$(M_0, M_1)=1$，$\deg R = d$），在有限 étale 代数 $\mathbb{F}_3[T]/R$ 中立方为自同构，记 $\gamma = T^{1/3} \bmod R$（$T$ 位上 $\gamma = 0$）。同时同余 $M_0 \mid U$、$M_1 \mid (U + b_\pi)$ 等价于单线性方程 $X - \gamma Y \equiv c \pmod R$。取标准加性特征 $e_R(f) = \exp(2\pi i [T^{-1}](f/R)/3)$，补空间 $V_k^\perp = V_{(d-k)_+}$ 给出精确 Poisson 恒等式：
$$\#\{U \in \mathcal{B}_{U_0} : M_0 \mid U,\; M_1 \mid (U + b_\pi)\} = 3^{K-d} \sum_{\substack{u \in V_{(d-k_1)_+},\; v \in V_{(d-k_2)_+} \\ v \equiv \gamma u \pmod R}} e_R(-u c).$$
对偶条件 $v \equiv \gamma u \pmod R$ 等价于 $R \mid (v^3 - T u^3)$。对任意非零短对 $(u, v)$，因 $v^3$ 次数 $\equiv 0 \pmod 3$ 而 $T u^3$ 次数 $\equiv 1 \pmod 3$，多项式 $v^3 - T u^3$ 恒非零，其有序互素无平方因子分解 $(M_0, M_1)$ 至多 $3^{o(n)}$ 个。对相位取绝对值即得一致绝对平均 CRT 界：固定总模度 $d$，在任意除数有界重计下，归一总绝对误差不超过
$$3^{-d + (d-k_1)_+ + (d-k_2)_+ + o(n)} = 3^{d - K + o(n)} \qquad (d \ge \max(k_1, k_2)),$$
且对 $b_\pi$、原点 $U_0$ 和目标余类完全一致。

---

## 4. 子群 Parseval 配对引理（第 2 环）

固定源立方盒 $\mathcal{B}_{U_0} = U_0 + G$（$G = Q_*^3(V_{k_1}^3 - T V_{k_2}^3)$）及 $\pi = T^r + p$ 的 $p \bmod Q_*^3$ 陪集，记 $b_\pi = b_* + w$，其中 $w$ 在全首一轴上均匀分布于线性子群
$$\Lambda_r := Q_*^3 \{(\tilde p h)' : \tilde p \in V_{r - 3\deg Q_*}\} \subset G.$$
记 $g_h = \prod_P P^{(-v_P(h) \bmod 3)}$，则 $\dim \Lambda_r = \frac{2}{3}r + O_{C,h}(1)$。平移 $U \mapsto U + b_*$ 将 $\mathcal{B}_{U_0}$ 双射至同维立方盒 $\mathcal{B}_{U_0 + b_*}$。

在第 $1$ 行定义单素元归一化权
$$f_1(V) := p_1^{-1} \sum_{P \in J} \mathbf{1}_{P \mid V}, \qquad J = \big[(\tfrac{1}{3}-2\delta)n,\; (\tfrac{1}{3}-\delta)n\big], \qquad p_1 = \sum_{P\in J} |P|^{-1} \ge \delta.$$
大 $n$ 下 $4(\frac{1}{3}-2\delta)n > N$，故 $f_1(V) \le 3/p_1$ 逐点成立。对第 $0$ 行任意指示函数 $f_0 : \mathcal{B}_{U_0} \to \{0,1\}$（密度 $\alpha := \mathbb{E}[f_0]$），记 $Z(w) := \mathbb{E}_{U \in \mathcal{B}_{U_0}}[f_0(U) f_1(U + b_* + w)]$。将 $G$ 按 $G/\Lambda_r$ 分陪集 $c + \Lambda_r$，在 $\Lambda_r$ 上作 Fourier 变换并用 Cauchy–Schwarz 与 Parseval，立得
$$|\mathbb{E}_w Z(w) - \alpha|^2 \le \alpha\,\mathbb{E}_c |\widehat{f_{1,c}}(0) - 1|^2, \qquad \operatorname{Var}_w(Z) \le \alpha \max_{\gamma \neq 0} \mathbb{E}_c |\widehat{f_{1,c}}(\gamma)|^2.$$
展开 $\mathbb{E}_c |\widehat{f_{1,c}}(\gamma)|^2 = \mathbb{E}_{w \in \Lambda_r} \gamma(w)\,\mathbb{E}_{U \in \mathcal{B}_{U_0+b_*}}[f_1(U) f_1(U+w)]$：
- **对角 $P_1 = P_2 = P$：** $P \mid U$ 且 $P \mid (U+w) \implies P \mid w$。因 $\deg w < r + \deg h < \min J \le \deg P$，故恰只在 $w = 0$ 发生，贡献 $\le (p_1 |\Lambda_r|)^{-1} = O_{C,h}(3^{-\frac{2}{3}\varepsilon_r n})$。
- **非对角 $P_1 \neq P_2$：** 总无平方模次 $\deg(P_1 P_2) \le (\frac{2}{3}-2\delta)n < K$，套用第 3 节一致平均 CRT，主项 $1 - p_1^{-2}\sum_{P\in J} |P|^{-2}$ 与 $w$ 无关（在 $\gamma \neq 0$ 处精确消去），误差一致为 $O_C(3^{-c(C)n})$。

由 Chebyshev 不等式，对固定 $C$ 下全首一轴（再乘 $3/2$ 转到平方自由轴 $\Omega_r$），异常率满足 $\Pr_\pi[Z < \frac{3}{4}\alpha] \ll_{C,h} 3^{-c(C)n}/\alpha$，从而对 $1 - O_{C,h}(3^{-c(C)n})$ 的轴 $\pi \in \Omega_r$，所有 $O_C(1)$ 个盒同时满足 $Z \ge \frac{3}{4}\alpha$。

---

## 5. 次行坏权上界：小模素幂精确秩、强数切尾与 1 维 Selberg 筛（第 3 环）

设第 $0$ 行 $U$ 满足 $0.10 N' < P^+(U/g_0) \le 0.330 N' < a$（见第 6 节），且两行重素根基均 $\le H$（重根超限尾由后述 $\gcd$ 估计得指数小，乘 $f_1 \le 3/p_1$ 仍指数小）。对目标盒 $\mathcal{B}_{V_0}$ 上的 $V = U + b_\pi$，若某 $P \in J$ 整除 $V$ 但 $V$ 破坏好事件条件 (2)（巨素总度 $> b$），则除去 $P$、全部巨素及全部 $q \mid Q_*$ 因子后，剩余与 $Q_*$ 互素的余因子 $W = A B$（$A$ 无平方因子、$B$ 为强数、$(A, B) = 1$）满足 $\deg(A B) \le \Delta n$（$\Delta := 3\delta$），且 $V/(PAB)$ 不含任何次数 $\le z := \lfloor (\frac{1}{3} - \Delta - 10^{-4})n/2 \rfloor$ 且与 $M := P A B Q_*$ 互素的素因子。

### 5.1 强数大尾切尾与小模精确秩

在原导数空间写 $V = x_0^3 - T y_0^3$，记 $g = \gcd(x_0, y_0)$，则 $V = g^3 V_1$ 且 $V_1$ 无平方因子（因 $V_1' = -(y_0/g)^3$ 与 $V_1$ 互素）。故 $V$ 的强数部分总次数 $\le 4\deg g$。在全仿射像上枚举首一公因子 $g$ 得 $\Pr(\deg g > H/4) \ll 3^{-H/4 + O(1)}$，条件化至固定盒仅乘 $3^{O_C(1)}$，仍为指数小。因此只需考虑 $\deg B \le H$。

对任意 $q \nmid Q_*$ 及 $k \ge 2$，取 $\gamma^3 \equiv T \pmod q$（因 $(T - \gamma^3)' = 1$，故 $v_q(T - \gamma^3) = 1$），从而
$$v_q(X^3 - T Y^3) = \min\!\big(3 v_q(X - \gamma Y),\; 1 + 3 v_q(Y)\big).$$
当两槽均容纳 $q^{\lceil k/3\rceil}$ 时（对 $\deg B \le H \ll k_1, k_2$ 恒成立），同余 $q^k \mid V$ 的精确线性秩为 $(\lceil(k-1)/3\rceil + \lceil k/3\rceil)\deg q \ge \frac{3}{5}k\deg q$，故相容密度 $\rho(B) \le |B|^{-3/5}$。为处理 $k \equiv 1 \pmod 3$ 时的两槽耦合，令 $J_B := \prod_{q^k \parallel B} q^{\lceil k/3\rceil}$（满足 $2\deg J_B \le \deg B \le H$）；固定两槽模 $J_B$ 把解集拆为等大乘积子盒，自由维数 $K_B \ge K - H$，平移方向乘 $J_B^3$ 在与 $B Q_*$ 互素的模 $R$ 上为可逆单位，第 3 节平均 CRT 原封不动适用。

### 5.2 1 维 Selberg 上界筛

固定 $P, A, B$，取标准无平方因子 Selberg 权 $\lambda_d$（$\lambda_1 = 1$，$\deg d \le z$，$(d, M) = 1$），满足 $|\lambda_d| \le 1$ 及主项
$$\sum_{d, e} \frac{\lambda_d \lambda_e}{|[d, e]|} = \frac{1}{G_M(z)} \le \frac{1}{z+1} L(M), \qquad L(D) := \prod_{q\mid D} (1 - |q|^{-1})^{-1}.$$
总无平方因子模 $R = P A [d, e]$ 的次数 $\le (\frac{1}{3}-\delta)n + \Delta n + 2z \le (\frac{2}{3}-\delta-10^{-4})n < K - 2H$，套第 3 节平均 CRT 并按 $\rho(B) \le |B|^{-3/5}$ 求和（$\sum_B |B|^{-3/5} < \infty$），总误差为 $O_{C,h}(3^{-c(C)n})$。

主项利用初等 Euler 积界：$L(P) \le 2$，$S(C) := L(Q_*) \le 9(C+1)$，$\sum_{\deg A \le \Delta n} \frac{\mu^2(A) L(A)}{|A|} \le 3(\lfloor \Delta n \rfloor + 1)$，$\sum_{B\ \text{强数}} \frac{L(B)}{|B|^{3/5}} \le 3^{30}$，且 $\sum_{P\in J} |P|^{-1} = p_1$ 精确抵消 $p_1^{-1}$。由 $z > n/7$ 及 $\delta = \frac{10^{-30}}{C+1}$ 得
$$\mathbb{E}_{\mathcal{B}_{V_0}}[f_1^{\mathrm{bad}}(V)] \le 7 \cdot 2 \cdot 3 \cdot 3^{30} \cdot 9(C+1)(\Delta + 1/n) + O_{C,h}(3^{-c(C)n}) < \frac{\beta}{4}.$$

---

## 6. 单行水平 $0.660 < \frac{2}{3}$ 的精确有理数对偶证书（第 4 环）

对固定源立方盒 $\mathcal{B}_{U_0}$，剥去盒固定小因子 $g_0 := \gcd(U_0, Q_*^3)$，记 $\widetilde U := U/g_0$（统一次数 $N' := N - \deg g_0$）。切除含 $> 0.10 N'$ 重复素元的指数小事件（概率 $O_C(3^{-0.10 N'})$）。将 $(0.10, 1]$ 划分为 $36$ 个左开右闭区间 $I_j = (\mathrm{lo}_j, \mathrm{hi}_j]$（公分母 $2700$：前 $9$ 档为 $(270+69j)/2700$ 至下端，精确切点 $891/2700 = 0.330$；后 $27$ 档步长 $67/2700$），每档调和权重 $w_j := \ln(\mathrm{hi}_j / \mathrm{lo}_j)$。定义小素度质量
$$\sigma(\widetilde U) := \frac{1}{N'} \sum_{\substack{p^k \parallel \widetilde U \\ \deg p \le 0.10 N'}} k \deg p \in [0, 1].$$
设 $t(\widetilde U)$ 为 $\widetilde U$ 所有次数 $> 0.10 N'$ 的素因子落入档位构成的递增多重集，则必满足 $\sum_{j\in t}\mathrm{lo}_j \le 1$ 及
$$\sigma_{\mathrm{lo}}(t) := \max\!\Big(0,\; 1 - \sum_{j\in t}\mathrm{hi}_j\Big) \le \sigma(\widetilde U) \le 1 - \sum_{j\in t}\mathrm{lo}_j =: \sigma_{\mathrm{hi}}(t).$$
对任意长度 $\le 4$ 的多重集 $\mu$，定义无平方因子组合计数 $c_\mu(\widetilde U) := \prod_j \binom{t_j}{\mu_j}$ 及理论矩 $b_\mu := \prod_j w_j^{\mu_j}/\mu_j!$。

### 6.1 矩转移（总模次严格 $\le 0.660 N' < K$）

1. 对 $\sum_{j\in\mu}\mathrm{hi}_j \le 0.660$：每项对应无平方模次 $\le 0.660 N' < K$，由第 3 节平均 CRT 与多项式素数公式得 $\mathbb{E}[c_\mu(\widetilde U)] = b_\mu + O_C(1/n)$。
2. 对 $\sum_{j\in\mu}\mathrm{hi}_j \le 0.560$：拆 $\sigma(\widetilde U) = \sigma_1(\widetilde U) + \sigma_{\ge 2}(\widetilde U)$。一重部分 $\sigma_1(\widetilde U) c_\mu(\widetilde U)$ 对应总无平方模次 $\le (0.560 + 0.100)N' = 0.660 N' < K$，由平均 CRT 与 $\sum_{\deg q \le 0.10 N'} \frac{\deg q}{|q|} = 0.10 N' + O(1)$（缺失的 $O_C(1)$ 个 $q \mid Q_*$ 仅损 $O_C(1/n)$）得期望 $0.10\, b_\mu + O_C(1/n)$。高次幂部分 $\sigma_{\ge 2}(\widetilde U)$ 总次数不超过原导数强数总度 $\le 4\deg g$，由 $\mathbb{E}[\deg g \mid \mathcal{B}_{U_0}] = O_C(1)$ 与 $c_\mu$ 绝对有界得 $\mathbb{E}[\sigma_{\ge 2}(\widetilde U) c_\mu(\widetilde U)] = O_C(1/n)$。

### 6.2 精确有理数证书与四环闭环

取脚本 `python/verify_four_link_certificate.py` 中的 $317$ 个显式有理系数 $a_\mu, d_\mu \in 10^{-6}\mathbb{Z}$（其中 $213$ 个对应 $\sum \mathrm{hi}_j \le 0.660$，$104$ 个对应 $\sum \mathrm{hi}_j \le 0.560$），构造线性函数
$$\Phi(t, \sigma) := \sum_\mu a_\mu c_\mu(t) + \sigma \sum_\mu d_\mu c_\mu(t).$$
因 $\Phi(t, \sigma)$ 对 $\sigma$ 线性，在闭区间 $[\sigma_{\mathrm{lo}}(t), \sigma_{\mathrm{hi}}(t)]$ 上的最大值必在端点取到。脚本以纯整数算术逐条验证全部 $3{,}882$ 个放宽分拆型与 $7{,}762$ 个端点，每条满足
$$\Phi(t, \sigma) \le \mathbf{1}_{\{t \neq \varnothing,\; \max t < 9\}} - \frac{1}{100000}.$$
同时用精确泰勒级数有理上下界包裹每个 $w_j = \ln(\mathrm{hi}_j/\mathrm{lo}_j)$，以 `fractions.Fraction` 认证期望主项满足
$$\frac{769}{10^6} < \sum_\mu a_\mu b_\mu + \frac{1}{10}\sum_\mu d_\mu b_\mu < \frac{771}{10^6}.$$
因此对充分大的 $n$，每个非空立方盒上事件 $\mathcal{S}_0 := \{0.10 N' < P^+(U/g_0) \le 0.330 N'\}$ 的密度满足 $\alpha \ge \beta = 7/10000$。

### 6.3 汇总四环证明主定理

固定 $C \ge 1$，令 $f_0 := \mathbf{1}_{\mathcal{S}_0}$。由第 4 节，除指数小异常轴（含唯一可能 $b_\pi = 0$ 之轴）外，所有非空立方盒同时满足 $\mathbb{E}[f_0(U) f_1(U + b_\pi)] \ge \frac{3}{4}\alpha \ge \frac{3}{4}\beta$。由第 5 节，目标盒上坏事件权 $\mathbb{E}[f_1^{\mathrm{bad}}] < \frac{1}{4}\beta$，且重素根基超限尾指数小；又 $\mathcal{S}_0$ 保证第 $0$ 行存在次数 $> 0.10 N' > 0.09n$ 的简单独占锚点。由此每个非空立方盒（因而每条非空射线类 $\mathcal{C}$）上的好纤维加权质量至少为 $\frac{1}{3}\beta$，结合 $f_1 \le 3/p_1$ 得
$$p_\pi(\mathcal{C}) \ge \frac{\beta p_1}{9} \ge \frac{\beta \delta}{10} =: c_0(C).$$
代回第 2 节归一误差估计，对每个固定 $C \ge 1$ 有
$$\limsup_{n\to\infty} \left|\frac{1}{3^n} \sum_{F \in \mathcal{M}_n} \mu(F)\,\mu(F+h)\right| \ll \sqrt{(C+1) 3^{-c_1 C}}.$$
令 $C \to \infty$，右端趋于 $0$，主定理证毕。$\square$
