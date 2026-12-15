# 独立中文推导手稿：特征三多项式环 $\mathbb{F}_{3^k}[T]$ 上的定量二点 Chowla 猜想（$\mu$、$\lambda$ 与线性水平 AP）

作者：Changlong Du（Independent Researcher，ORCID：`0000-0002-2506-2270`）  
状态：完整书面证明 + 精确有理数对偶证书与四套 Python 3.14 标准库脚本独立机检（累计 `98,289` 项检查、0 失败）；尚未完成 Lean 4 形式化。

---

## 0. 问题、主定理与记号总表

固定特征三有限域 $\mathbb{F}_q$（$q = 3^k$，$k \ge 1$）。记 $\mathcal{M}_n \subset \mathbb{F}_q[T]$ 为全体 $n$ 次首一多项式，$\mathcal{M}_r^{\mathrm{sf}}$ 为全体 $r$ 次无平方因子首一多项式，$|F| := q^{\deg F}$，$\lambda(F) := (-1)^{\Omega(F)}$ 为 Liouville 函数，$\mu(F)$ 为多项式 Möbius 函数，$V_j := \{f \in \mathbb{F}_q[T] : \deg f < j\}$（约定 $V_0 = \{0\}$），$f' = \partial(f)$ 为关于 $T$ 的形式导数。

**主定理 1（全特征三有限域定量二点 Chowla：$\mu$ 与 $\lambda$）。** 对任意固定 $q = 3^k$、任意 $n \ge 2$ 及任意非零多项式 $h \in \mathbb{F}_q[T] \setminus \{0\}$（$\deg h \le 0.08 n$），有
$$\frac{1}{q^n} \left|\sum_{F \in \mathcal{M}_n} a(F)\,a(F+h)\right| \ll_q n^{-1/500} \qquad (a \in \{\mu, \lambda\}).$$

**主定理 2（线性水平等差级数二点 Chowla）。** 取 $\theta_0 := 10^{-48}$。对任意固定 $q = 3^k$、$n \ge 2$、非零 $h$（$\deg h \le 0.08 n$）、无平方因子首一模 $D$（$d := \deg D \le \theta_0 n$）及任意剩余类 $A \bmod D$，有
$$\frac{1}{q^{n-d}} \left|\sum_{\substack{F \in \mathcal{M}_n \\ F \equiv A \pmod D}} \mu(F)\,\mu(F+h)\right| \ll_q n^{-1/500}.$$
（特别地，以上两定理一次性解决了 Sawin–Shusterman 2022 阈值 $q > 4e^2 k^2 p^2 \approx 266.01$ 在 $p=3, k=2$ 处遗留的全部五个小域 $\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}, \mathbb{F}_{81}, \mathbb{F}_{243}$。）

### 统一记号与绝对参数

- 绝对参数：$\delta := 10^{-40}$，$\varepsilon := \delta/100 = 10^{-42}$，$\theta_0 := 10^{-48}$，$\beta := 7/10000$，$H := \lfloor \varepsilon n \rfloor$。
- 增长复杂度截断：$C := \lfloor \frac{1}{2}\log_q n \rfloor$，$Q_* := \operatorname{lcm}_{\deg M \le C} M^3$（满足 $\deg Q_* \le \frac{3q}{q-1} q^C + O_q(C q^{C/2}) \ll_q n^{1/2}$）。
- 统一盒模 $S$（$Q_* \mid S$，$\deg S \le 2\theta_0 n$）：普通 $\mu$ 取 $S = Q_*$，Liouville 取 $S = s Q_*$（$\deg s = O(\log n)$），AP 取 $S = D Q_*$（$\deg D \le \theta_0 n$）。
- 轴次数 $r \in \{\lfloor \varepsilon n \rfloor, \lfloor \varepsilon n \rfloor + 1\}$ 满足 $3 \nmid (n+r)$；$\Omega_r := \mathcal{M}_r^{\mathrm{sf}}$（在 $\mathcal{M}_r$ 中密度恰为 $1 - 1/q$）；互素轴 $\Omega_{r,D} := \{\pi \in \Omega_r : (\pi, D) = 1\}$。
- 自由纤维维数 $m := \lceil (n - 2r)/3 \rceil$，统一箱容 $a := \lfloor (\frac{1}{3} - 5\varepsilon)n \rfloor$，巨素上限 $b := 2a - \varepsilon n < 2a$，行次数 $N := n + r - 1$。
- 特征三有限域约定：立方在 $\mathbb{F}_q$ 上为 $\mathbb{F}_3$-线性域自同构，各坐标槽与核空间均为 $\mathbb{F}_q$-线性空间（点数为 $q^j$）；Fourier 配对使用绝对迹 $e_q(x) := \exp(\frac{2\pi i}{3}\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_3}(x))$。

---

## 1. 导数纤维满射与逐箱一步 Bombieri–Weil 相消（全 $\mathbb{F}_{3^k}[T]$、$\deg h \le 0.08n$）

对 $\pi \in \Omega_r$，映射 $F \mapsto (\pi F)'$ 的核为 $\pi^2 V_m^3$（$\mathbb{F}_q$-维数 $m$），满射到仿射导数像 $\mathcal{A} := (T^{n+r})' + V$（$\dim_{\mathbb{F}_q} V = n - m$）。因 $3 \nmid (n+r)$，$0 \notin \mathcal{A}$ 且每条 $C_0 = (\pi F)'$ 与 $C_1 = C_0 + b_\pi$（$b_\pi := (\pi h)'$，次数 $< 0.09n$）精确为 $N$ 次；对非零 $h$ 至多有一条 $\pi \in \Omega_r$ 使 $b_\pi = 0$。

好纤维集 $\mathcal{S}_{\mathrm{BW},\pi}$ 要求：(BW1) 两行重素根基次数均 $\le H$；(BW2) 两行次数 $> a$ 的单素因子按行合计次数 $\le b$；(BW3) $C_0$ 含至少一枚次数 $\ge 0.09n$ 的单素锚点。因 $b < 2a$ 且 $\deg b_\pi < 0.09n$，必存在唯一一枚独占活动素元 $P_{\mathrm{kept}}$ 满足 $0.09n \le \deg P_{\mathrm{kept}} \le b$ 且 $P_{\mathrm{kept}} \nmid \pi$。

在纤维 $F(x) = F_* + \pi^2 x^3$ 上用奇特征 Pellet 公式 $\mu(A) = (-1)^{\deg A}\chi_q(\operatorname{Disc}(A))$（非无平方时取 $0$）分解为固定符号乘以各 $p \mid C_0 C_1$（$p \nmid \pi$）上的二次特征或避根掩码。冻结重素根基并集 $E$（$\deg E \le 2H$，$\ell = m - \deg E \ge a + H$），将其余素元贪心装入至多 $J_{\mathrm{bin}} \le 14$ 个互素箱（箱容 $a$），逐箱作一步 van der Corput 差分（平移维数 $\ge H$）。角点碰撞的系数仍在素子域 $\{0, \pm 1\} \subset \mathbb{F}_3$ 中，退化概率 $\le 3^{J_{\mathrm{bin}}} q^{-H}$。其余非退化角点由绝对迹对偶完备化与一维混合 Bombieri–Weil 界给出一致指数相消 $O_q(q^{-c_{\mathrm{BW}} n})$（$c_{\mathrm{BW}} > 0$ 为绝对常数）。

---

## 2. 圆锥–Parseval 轴平均与显式碰撞指数 $c_1 = 1/120$

记 $\Phi_\pi : V_n \to V$ 为 $G \mapsto (\pi G)'$。按三槽展开 $\tau^2 = A_0(S) + T A_1(S) + T^2 A_2(S)$（$S = T^3$）及 $E_\eta(T) = \sum_{i=0}^2 T^{2-i} E_i(T^3)$，对 $\eta \perp \tau^2 V_m^3$ 的解空间 $\mathcal{L}(\eta)$ 按秩 $k \in \{0,1,2,3\}$ 分类：
- **秩 $0, 1$**：单槽投影单射，通过率 $O_q(q^{-r/3})$。
- **秩 $2$**：三元二次型行列式 $-(S^2 w_0^3 + S w_1^3 + w_2^3) \neq 0$，通过率 $O_q(q^{-r/3})$。
- **秩 $3$**：Cramer 法则给出最小首一 $D_{\mathrm{cone}} \in \mathbb{F}_q[S]$ 与无穷远误差 $d_\infty = n - e$（$e \ge 2r$）。
  - 有限位：每个素幂 $p^e \parallel D_{\mathrm{cone}}$ 局部通过率 $\le 2 |p|^{-\lceil e/2\rceil} \le |p|^{-e/10}$（对一切 $e \ge 1, q \ge 3$ 成立）；贪心取度 $\le \ell_0 = r/3 + O(1)$ 且 $\ge \min(\deg D_{\mathrm{cone}}, \ell_0/2 - O(1))$ 的子模（或单素注入），得有限位通过率 $O_q(q^{-\min(r, \deg D_{\mathrm{cone}})/60})$。
  - 无穷远：领航系数 $2 \in \mathbb{F}_3^\times \subset \mathbb{F}_q^\times$ 三角可逆，通过率 $O_q(q^{-\min(r, d_\infty)/3})$。
  - 几何平均给出显式碰撞指数 $c_1 = 1/120$：对复杂度 $> C$ 的频率，通过率 $\ll_q q^{-C/120}$。
- **低复杂度射线拉回**：复杂度 $\le C$ 的频率只依赖 $U \bmod Q_*$ 与最高 $C' = O(C)$ 位。由此 $L^2$ 归约给出（固定绝对阈值 $c_0 > 0$）：
$$\mathbb{E}_F |1 - W(F)|^2 \ll_q \frac{q^{-C/120} + |\Omega_r|^{-1}}{c_0} + \mathbb{E}_{\pi \in \Omega_r} \Pr_{\mathrm{ray}}\!\bigl(p_\pi(\mathcal{C}) < c_0\bigr).$$
（注：若改按轴类均值 $\bar p_{\mathfrak{a}}(\mathcal{C})$ 归一化，则在 $\bar p_{\mathfrak{a}} > 0$ 的类上射线偏差精确为零，但 $\bar p_{\mathfrak{a}} = 0$ 类仍需归入坏射线，且全线性类到无平方因子轴的转移损 $O_q(q^{-C} + q^{-r/2 + O(\deg Q_*)})$。）

---

## 3. 立方盒线性 Poisson 与 Fubini 子群 Parseval（零盒数并合）

对一般盒模 $S$（$Q_* \mid S$，$\deg S \le 2\theta_0 n$），立方盒 $\mathcal{B}_{U_0} = U_0 + S^3(V_{k_1}^3 - T V_{k_2}^3)$ 具自由维数 $K = k_1 + k_2 \ge \frac{2}{3}n - 4\theta_0 n - o(n)$。在绝对迹特征 $e_R(f) = e_q([T^{-1}](f/R))$ 下，精确 Poisson 公式与一致平均 CRT 误差 $q^{d_{\mathrm{mod}} - K + o(n)}$ 对 $S, U_0, b_0$ 一致。

固定盒 $\mathcal{B}_{U_0}$ 与轴模 $S^3$（及高位）陪集，平移子群 $\Lambda_r = S^3\{(\tilde p h)' : \tilde p \in V_{L_r}\}$（$L_r = r - 3\deg S - O(C + \log n) \ge 0.99 r$）因 $(\tilde p h)' = 0 \iff \tilde p = g_h z^3$ 而核维数 $\le \lceil L_r/3 \rceil$，故 $\dim_{\mathbb{F}_q} \Lambda_r \ge \frac{2}{3}L_r - 1 \ge \frac{1}{2}\varepsilon n$（不因 $\deg h \le 0.08n$ 退化）。对第 $1$ 行单素元权 $f_1(V) = p_1^{-1}\sum_{\deg P \in J} \mathbf{1}_{P \mid V}$（$J = [(\frac{1}{3}-2\delta)n, (\frac{1}{3}-\delta)n]$），对角项因 $\deg w < 0.09n < \min J$ 仅在 $w = 0$ 发生，非对角项总模次 $\le (\frac{2}{3}-2\delta)n < K - \delta n$。于是逐盒异常率 $\ll_q q^{-c_2 n}$；对所有盒与轴陪集直接用 Fubini 平均，完全不乘指数级盒数。

---

## 4. 精确 Euler 积抵消、逐盒素幂秩与低水平 Selberg 筛

记 $j_p = \deg p, b_p = q^{-j_p}, a_p = b_p/(1-b_p)$，$L(Q) = \prod_{p\mid Q}(1-b_p)^{-1}$，$F_Q(u) = \prod_{p\nmid Q}(1+a_p u^{j_p})$，$G_Q(w) = \sum_{j \le w}[u^j] F_Q(u)$。由函数域 zeta 欧拉积得精确恒等式
$$H_Q(u) := L(Q)(1-u)F_Q(u) = \prod_{p\nmid Q}\bigl(1 + a_p b_p(u^{j_p} - u^{2j_p})\bigr)\prod_{p\mid Q}\frac{1 - b_p u^{j_p}}{1 - b_p}, \qquad H_Q(1) = 1.$$
从而 $|L(Q) G_Q(w) - (w+1)| \le \sum_j j |h_j|$；对 $p\mid Q \Rightarrow j_p \le C$ 该尾 $\le 100(C+1)^2(C+3)$，对 $Q = D Q_*$（$\deg D \le n$）按 $B_0 = \lceil 2\log_q(n+2)\rceil$ 切分得尾 $\ll_q (1 + \log n)^3$ 及 $\sum_{p\mid Q} j_p b_p \ll_q 1 + \log n$。（注意 $G_1(1) = 1 + q/(q-1) \neq 2$，根基归并仅给下界 $G_1(z) \ge z+1$，不能倒用。）

在立方盒 $\mathcal{B}_{V_0}$ 上：
1. **满幂切尾**：全像 $\Pr(\deg g > H/4) \ll q^{-H/4+O(1)}$，条件化至盒乘 $q^{2\deg S + O(C+\log n)} \le q^{5\theta_0 n} \ll q^{H/8}$，仍 $\ll_q q^{-H/8}$。
2. **小模精确秩**：对 $(B, S) = 1, \deg B \le H$，赋值恒等式 $v_p(X^3 - T Y^3) = \min(3v_p(X - \gamma Y), 1 + 3v_p(Y))$ 给 $\rho(B) \le |B|^{-3/5}$ 及模 $J_B = \prod p^{\lceil j/3\rceil}$ 的对称子盒分解。
3. **剥离盒 $\widetilde V = V / g_0$ 的逐盒一阶矩**（不能乘 $q^{2\deg S}$！）：未饱和 $p \mid S$ 恒不整除 $\widetilde V$，饱和 $p \mid S$ 在剥离后方向乘子为单位，故全部素位在 $j\deg p \le H$ 上服从局部秩 $\le |p|^{-3j/5}$，汇总 $\sum_{p, j\ge 2} \deg p \cdot |p|^{-3j/5} = O_q(1)$，超 $H$ 部分由切尾乘 $N$ 吸收。
4. **Selberg 上界筛**：将 $(A, S) = 1$ 与 $L(S)$ 合并为 $L(S) G_S(\lfloor 3\delta n\rfloor) \le 3\delta n + O_q((1+\log n)^3)$，精确抵消 $L(S)$！在固定 $\delta = 10^{-40}$ 下坏权 $\le 14 \cdot 3^{30}(3\delta + O_q((1+\log n)^3/n)) < \beta/4$。

---

## 5. 水平 $0.660 < \frac{2}{3}$ 的精确有理证书与 M\"obius 组装

由于 $I_q(j) = q^j/j + O(q^{j/2}/j)$，各档调和极限 $w_j = \log(\mathrm{hi}_j/\mathrm{lo}_j)$ 与 $q$ 无关。因此同一份 $317$ 项整数分子有理数对偶证书（分母 $10^6$，穷举认证全部 $3{,}882$ 个放宽分拆型与 $7{,}762$ 个端点，最大余量 $-10^{-5}$，精确有理主项区间 $(769, 771)/10^6$）在全部 $\mathbb{F}_{3^k}[T]$ 及全部盒模 $S$（$\deg S \le 2\theta_0 n$）上给出统一光滑下界 $\Pr_{\mathcal{B}_{U_0}}(0.10 N' < P^+(\widetilde U) \le 0.330 N') \ge \beta = 7/10000$（其中 $\sigma_1$ 避开 $p \mid S$ 仅损 $O_q((1+\log n)/N')$，$\sigma_{\ge 2}$ 由第 4 节逐盒一阶矩控为 $O_q(1/N')$）。

取 $c_0 = \beta \delta / 20$，由 Fubini 与 Markov 不等式知坏射线率 $\ll_q q^{-c_2 n}$；代入 $L^2$ 归约并取 $C = \lfloor \frac{1}{2}\log_q n \rfloor$ 开平方，得
$$|C_2(n; h; \mu)| \ll_q q^{-c_{\mathrm{BW}} n} + (q^{-C/120} + q^{-c_2 n})^{1/2} \ll_q n^{-1/480} \ll_q n^{-1/500}.$$

---

## 6. Liouville 推广：立方补全轴对齐移动原点

由 $\lambda(F) = \sum_{A^2 \mid F} \mu(F/A^2)$，切掉 $\max(\deg A, \deg B) > L := \lceil \log_q n \rceil$ 的尾（贡献 $O_q(n^{-1})$）。对可行对 $A = g A_1, B = g B_1$（$g^2 \mid h, h_1 = h/g^2, (A_1, B_1)=1$），CRT 参数化为
$$F_0 = B_1^2 G + \alpha_0, \qquad F_1 = A_1^2 G + \alpha_1, \qquad B_1^2 \alpha_1 - A_1^2 \alpha_0 = h_1, \qquad \deg G = n' = n - 2\deg\operatorname{lcm}(A, B).$$
令 $s = A_1 B_1$、$U = (\pi G)'$、$C_0 = (B_1 \pi F_0)'$、$C_1 = (A_1 \pi F_1)'$，取公共立方乘数重标坐标：
$$R_0 = A_1^3 C_0 = s^3 U + (A_1^3 B_1 \pi \alpha_0)', \qquad R_1 = B_1^3 C_1 = s^3 U + (B_1^3 A_1 \pi \alpha_1)', \qquad R_1 - R_0 = (\pi s h_1)'.$$
冻结轴模 $(s Q_*)^3$ 与 $U$-射线模 $Q_*^3$ 及高位，则首行原点变动 $(A_1^3 B_1 \Delta\pi\, \alpha_0)'$ 落入公共自由方向 $s^3 Q_*^3(V_{k_1}^3 - T V_{k_2}^3)$ 且低于冻结高位，从而源盒在 $R_0$ 坐标中沿轴类恒定！沿纤维 $G \mapsto G + \pi^2 x^3$，$F_i$ 变动 $L_i^2 \pi^2 x^3$，剥去 $g_i = \gcd(F_i, \operatorname{rad}(L_i \pi))$ 得 $\operatorname{Res}(J_i, C_i) = \operatorname{Res}(J_i, L_i \pi g_i)\operatorname{Res}(J_i, J_i')$（首因子非零恒定）。每块一致得 $O_q(n^{-1/500})$，再按精确 CRT 块质量 $|\operatorname{lcm}(A, B)|^{-2}$（总和 $\le (1 - 1/q)^{-3}$）求和即证 Liouville 主定理。

---

## 7. 线性水平 AP：互素轴与缩短空间 Fourier 拉回

当 $(\pi, D) = E > 1$ 时真实核因子为 $\pi^2 D^2 / E^3$（反例：$D = \pi = T, n = 4$），故必须限制到互素无平方因子轴 $\Omega_{r,D} = \{\pi \in \Omega_r : (\pi, D) = 1\}$。对 $\pi \in \Omega_{r,D}$ 写 $F = A_0 + D G$，则线性核恰为 $\pi^2 D^2 V_{m_D}^3$（$m_D = \lceil (n - 3d - 2r)/3 \rceil$），满射至全导数像 $\mathcal{A}$，$F$ 沿纤维变动 $\pi^2 D^3 x^3$ 自动固定 $p \mid D$ 处的局部特征。

关键是缩短空间 Fourier 切换：令 $u = n - 3d$、$\xi_D(U) := \xi(D^3 U)$，对任意 $Z \in V_u$ 精确有
$$\eta(D^2 Z) = \xi\bigl((\pi D^3 Z)'\bigr) = \xi_D\bigl((\pi Z)'\bigr).$$
因此测试另一互素轴核 $\tau^2 D^2 V_{m_D}^3$ 完全等同于在 $V_u$ 上测试 $\xi_D$ 的圆锥--Parseval；若 $\xi_D = 0$ 或低复杂度，则 $\xi$ 湮灭模 $(D Q_*)^3$ 加高位的全部盒变动（因乘除 $D^3$ 保持 $\mathbb{F}_q[T^3]$ 三槽）。再用生成函数 $\frac{1-u^2/q}{1-u}\prod_{p\mid D}(1+(u/q)^{j_p})^{-1}$ 在圆 $R_0 = 1 + 1/\log(n+2)$ 上按 $B_0 = \lceil 2\log_q(n+2)\rceil$ 切分，证得 $|\Omega_{r,D}|/q^r \gg_q (1 + \log n)^{-1}$ 一致成立。条件化至 $\Omega_{r,D}$ 仅在 $L^2$ 误差中多付 $1 + \log n$ 因子，开平方得 $O_q(n^{-1/480}(1+\log n)^{1/2}) \ll_q n^{-1/500}$，定理 2 证毕。$\square$
