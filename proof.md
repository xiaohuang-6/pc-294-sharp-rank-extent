# PC-294: Sharp Stabilizer Rank–Extent Inequality and Improved Unconditional Lower Bound on $\chi_\delta(|H\rangle^{\otimes n})$

## 1. Connection to PC-000294 and Prior Work

Problem **PC-000294** (*Asymptotic stabilizer rank of qubit magic-state tensor powers*) asks for the asymptotic growth rates as $n \to \infty$ of the exact stabilizer rank $\chi(|H\rangle^{\otimes n})$ and, for fixed $0 < \delta < 1$, the $\delta$-approximate stabilizer rank
$$\chi_\delta(|\psi\rangle) := \min\bigl\{\chi(|w\rangle) : \||w\rangle - |\psi\rangle\| \le \delta\bigr\},$$
where $|H\rangle = \cos(\pi/8)|0\rangle + \sin(\pi/8)|1\rangle$ is the normalized $+1$ eigenstate of the single-qubit Hadamard gate, Clifford-equivalent to $|T\rangle = (|0\rangle + e^{i\pi/4}|1\rangle)/\sqrt{2}$ via $U = (I - iX)/\sqrt{2}$ (satisfying $U|T\rangle = e^{-i\pi/8}|H\rangle$).

The best unconditional lower bound in the `problem.json` sources for fixed-error $\chi_\delta(|H\rangle^{\otimes n})$ is the $\Omega_\delta(n^2/\log n)$ bound of Sinha and Lovitz (`arXiv:2610.06819v1`, 5 Oct 2026, Corollary 6.4), derived from their universal stabilizer rank–extent inequality:
- **Theorem 3.5 (`arXiv:2610.06819v1`):** For $\chi(|v\rangle) \le k$, $k \ge 2$, and $2 \le r \le k$,
  $$\xi(|v\rangle) \le (2k)^{4r}\bigl(2^{\lfloor k/r\rfloor + 1} - 1\bigr)\||v\rangle\|^2,$$
  and $\xi(|v\rangle) \le (2^k - 1)\||v\rangle\|^2$ for all $k \ge 1$. Optimizing $r$ yields $\log_2 \xi(|v\rangle) \le (4 + o(1))\sqrt{k\log_2(2k)} + \log_2\||v\rangle\|^2$, which implies $\liminf_{n\to\infty} \chi_\delta(|H\rangle^{\otimes n}) / (n^2/\log_2 n) \ge \beta^2 / 32 \ge 1.6308716654 \times 10^{-3}$, where $\beta := -2\log_2\cos(\pi/8) = \log_2(4 - 2\sqrt{2}) \ge 0.228446696836387$.
- **Corollary 3.6 (`arXiv:2610.06819v1`):** Uniformly for all $k \ge 1$, $\xi(|v\rangle) \le 2^{12\sqrt{k\log_2(2k)}}\||v\rangle\|^2$, which yields $\liminf_{n\to\infty} \chi_\delta(|H\rangle^{\otimes n}) / (n^2/\log_2 n) \ge \beta^2 / 288 \ge 1.8120796283 \times 10^{-4}$.

Here we give a completely self-contained, elementary three-part sharpening of the clustering and block-elimination method of Sinha–Lovitz Section 3:
1. **Discrete stabilizer-code overlap spectrum (Lemma 2):** For any two $n$-qubit stabilizer code projectors $P_1, P_2$, either $P_1 P_2 = 0$ or $P_1 P_2 P_1 = 2^{-c} P_1 P_{H_2'}$ for an integer $c \ge 0$, so $\|P_1 P_2\|_{\mathrm{op}} \in \{0\} \cup \{2^{-c/2} : c \in \mathbb{Z}_{\ge 0}\}$. Thus merging at threshold $2^{-(s-1)/2}$ forces unmerged pairs to have operator norm $\le 2^{-s/2}$ rather than merely $< 2^{-(s-1)/2}$, saving up to $1$ bit per merge and eliminating the factor of $2$ in $(2k)$.
2. **$q$-adaptive block elimination and convex cluster-sum bound (Lemmas 3–4):** When a merge first produces a cluster of size $q \in [r, \min(t, 2r-2)]$, all $q$ states (not just $r$) are eliminated at once, yielding $b_t \le 2^{(s-1)(q-1)} + 2b_{t-q}$ (or $2^{(s-1)(t-1)}$ if $q = t$). In the no-merge branch, the threshold $s$ depends on the current induction size $t$ (not global $K$), and convexity of $q \mapsto 2^{(s-1)(q-1)}$ for $s \ge 2$ bounds the sum of cluster dimensions by $\lfloor t/(r-1)\rfloor 2^{(s-1)(r-2)} + \mathbf{1}_{\mathrm{rem}>0} 2^{(s-1)(\mathrm{rem}-1)}$.
3. **Zero-overhead sharp uniform theorem (Theorem 1):** Every $n$-qubit vector $|v\rangle$ with $\chi(|v\rangle) \le k$ ($k \ge 1$) satisfies $\xi(|v\rangle) \le 2^{2\sqrt{2}\sqrt{k\log_2 k}}\||v\rangle\|^2$ (with $1\log_2 1 = 0$), with zero additive constant and $\log_2 k$ instead of $\log_2(2k)$. Combined with the exact certified finite recurrence $b_k$ ($1 \le k \le 5000$), this yields an explicit closed-form lower bound on $\chi_\delta(|H\rangle^{\otimes n})$ with asymptotic constant $\beta^2 / 16 \ge 3.2617433309 \times 10^{-3}$ — exactly **$18\times$** sharper than Corollary 3.6 and **$2\times$** sharper than optimally tuned Theorem 3.5 — and up to **$2.98\times$** stronger than Theorem 3.5 ($19.06\times$ vs Corollary 3.6) at $n = 500$.

### Prior issues and duplicates checked

All GitHub issues in `OpenRSI-Foundation/physics-commons` matching `PC-294`, `PC-000294`, `stabilizer rank`, and `T-state stabilizer rank`, as well as prior round work directories and `accepted.json`, were checked before starting. No solution submission exists for PC-294. The only PC-294 issues are two challenge issues (both `challenge-upheld`):
- **#2223**: Adds two December 2026 preprints (`hexagonmath.org/2612.01599v1` and `hexagonmath.org/2612.01733v1`) giving *conditional* exponential lower bounds on $\chi_\delta(|H\rangle^{\otimes n})$ (conditional on arithmetic tensor geometry hypotheses). Our result is *unconditional* and improves the unconditional $\Omega_\delta(n^2/\log n)$ record.
- **#2307**: Adds the exact upper bound $O(2^{(\log_2 3)/4 \cdot n})$ of Qassim, Pashayan & Gosset (`arXiv:2106.07740`, 2021) and notes the post-freeze upper bound preprint `arXiv:2612.26983v1`. Our result is an unconditional lower bound, orthogonal to upper-bound constructions.

Related non-duplicate issues checked: **#4026** (Problem 9: face magic state decompositions), **#3967** (PC-90420: regularized robustness of magic of $|H\rangle$), and **#267** (Problem 4: fermion-to-qubit encodings).

---

## 2. Definitions and Conventions

Let $n \ge 1$. A **signed Hermitian Pauli operator** on $n$ qubits is an operator of the form $\pm P_1 \otimes \cdots \otimes P_n$ with $P_j \in \{I, X, Y, Z\}$; every such $g$ satisfies $g^\dagger = g$, $g^2 = I$, and $\operatorname{Tr}(g) = \pm 2^n$ if $g = \pm I$ and $0$ otherwise.

An $n$-qubit **stabilizer code** $\mathcal{C}$ of dimension $d = 2^{n-m}$ ($0 \le m \le n$) is the common $+1$-eigenspace of an abelian subgroup $H$ of signed Hermitian Pauli operators with $|H| = 2^m$ and $-I \notin H$. Its orthogonal projector is $P = \frac{1}{|H|}\sum_{g \in H} g$. A (normalized) **stabilizer state** $|s\rangle$ is a unit vector spanning a $1$-dimensional stabilizer code ($m = n$, $|H| = 2^n$).

For any vector $|v\rangle \in (\mathbb{C}^2)^{\otimes n}$, define its stabilizer $\ell_1$-norm and **stabilizer extent** by
$$\Lambda_{\mathrm{S}}(|v\rangle) := \inf\left\{\sum_{j=1}^k |c_j| : |v\rangle = \sum_{j=1}^k c_j |s_j\rangle,\ c_j \in \mathbb{C},\ |s_j\rangle \text{ normalized stabilizer states}\right\}, \qquad \xi(|v\rangle) := \Lambda_{\mathrm{S}}(|v\rangle)^2.$$
(The infimum is attained because the set of $n$-qubit stabilizer states is finite up to global phase, and $\Lambda_{\mathrm{S}}(|v\rangle)$ satisfies the triangle inequality and $\Lambda_{\mathrm{S}}(\alpha |v\rangle) = |\alpha|\Lambda_{\mathrm{S}}(|v\rangle)$.) The **exact stabilizer rank** $\chi(|v\rangle)$ is the smallest $k \ge 0$ such that $|v\rangle$ is a complex linear combination of $k$ stabilizer states (with $\chi(0) = 0$). For a unit vector $|\phi\rangle$, its **stabilizer fidelity** is $F_{\mathrm{S}}(|\phi\rangle) := \max_{|s\rangle \text{ stabilizer}} |\langle s, \phi\rangle|^2$.

Throughout, $\log_2$ denotes base-$2$ logarithm, $\ln$ denotes natural logarithm, and we adopt the convention $1\log_2 1 = 0$.

---

## 3. Self-Contained Lemmas

### Lemma 1 (Dimension bound)
If $\mathcal{C}$ is an $n$-qubit stabilizer code of dimension $d$, then every $|v\rangle \in \mathcal{C}$ satisfies $\Lambda_{\mathrm{S}}(|v\rangle)^2 \le d\||v\rangle\|^2$.

**Proof.** Let $H$ ($|H| = 2^m$, $d = 2^{n-m}$) be the canonical stabilizer group of $\mathcal{C}$. Extending a generating set of $H$ to a maximal commuting set of $n$ independent Pauli generators and choosing all $2^{n-m} = d$ sign assignments on the $n-m$ added generators (while keeping the signs on $H$ fixed) yields $d$ orthonormal stabilizer states $|u_1\rangle, \dots, |u_d\rangle$ spanning $\mathcal{C}$. Writing $|v\rangle = \sum_{j=1}^d b_j |u_j\rangle$, Cauchy–Schwarz gives $\Lambda_{\mathrm{S}}(|v\rangle) \le \sum_{j=1}^d |b_j| \le \sqrt{d}\bigl(\sum_{j=1}^d |b_j|^2\bigr)^{1/2} = \sqrt{d}\||v\rangle\|$. $\square$

### Lemma 2 (Discrete overlap spectrum and code merging)
Let $\mathcal{C}_1, \mathcal{C}_2$ be $n$-qubit stabilizer codes with dimensions $d_1, d_2$, canonical stabilizer groups $H_1, H_2$, and orthogonal projectors $P_1, P_2$.
1. Either $P_1 P_2 = 0$, or there exists an integer $c \ge 0$ such that
   $$P_1 P_2 P_1 = 2^{-c} P_1 P_{H_2'},$$
   where $H_2' := \{h \in H_2 : hg = gh\ \forall g \in H_1\}$ is a subgroup of $H_2$ of index $2^c$, $P_{H_2'} = \frac{1}{|H_2'|}\sum_{h \in H_2'} h$, and $P_1 P_{H_2'}$ is a nonzero orthogonal projector. In particular, $\|P_1 P_2\|_{\mathrm{op}} \in \{0\} \cup \{2^{-c/2} : c \in \mathbb{Z}_{\ge 0}\}$.
2. If $P_1 P_2 \ne 0$ with $\|P_1 P_2\|_{\mathrm{op}} = 2^{-c/2}$, then $\mathcal{C} := \mathrm{Fix}(H_1 \cap H_2)$ is a stabilizer code containing $\mathcal{C}_1 \cup \mathcal{C}_2$ with $\dim \mathcal{C} = d_1 d_2 / \operatorname{Tr}(P_1 P_2) \le 2^c d_1 d_2$.
3. Consequently, for any integer $s \ge 1$: if $\|P_1 P_2\|_{\mathrm{op}} \ge 2^{-(s-1)/2}$, then $\mathcal{C} = \mathrm{Fix}(H_1 \cap H_2)$ satisfies $\dim \mathcal{C} \le 2^{s-1} d_1 d_2$; otherwise $\|P_1 P_2\|_{\mathrm{op}} \le 2^{-s/2}$.

**Proof.**
1. If there exists $h \in H_2$ with $-h \in H_1$, then $P_1(-h) = P_1$ and $h P_2 = P_2$, giving $P_1 P_2 = P_1(-h) h P_2 = -P_1 P_2$ and hence $P_1 P_2 = 0$.

   Assume therefore that $H_1 \cap (-H_2) = \emptyset$. For any $h \in H_2$, the map $g \mapsto ghgh^{-1} = ghgh \in \{\pm I\}$ is a homomorphism $H_1 \to \{\pm 1\}$; since $h_1, h_2 \in H_2$ commute and elements of $H_1, H_2$ satisfy $g^2 = h^2 = I$, the assignment $h \mapsto (g \mapsto ghgh)$ is a group homomorphism $\phi: H_2 \to \mathrm{Hom}(H_1, \{\pm 1\})$ with kernel $H_2'$. Because $H_1 \cong \mathbb{F}_2^{\log_2|H_1|}$, the image of $\phi$ is a finite $\mathbb{F}_2$-vector space of order $2^c$ for some integer $c \ge 0$, so $|H_2 : H_2'| = 2^c$.

   If $h \in H_2 \setminus H_2'$, choose $g \in H_1$ with $gh = -hg$. Since $P_1 g = g P_1 = P_1$, we have $P_1 h P_1 = P_1 g h P_1 = -P_1 h g P_1 = -P_1 h P_1$, so $P_1 h P_1 = 0$. If $h \in H_2'$, then $h$ commutes with $P_1$, so $P_1 h P_1 = P_1 h$. Therefore
   $$P_1 P_2 P_1 = \frac{1}{|H_2|}\sum_{h \in H_2'} P_1 h = \frac{|H_2'|}{|H_2|} P_1 P_{H_2'} = 2^{-c} P_1 P_{H_2'}.$$
   Since $P_1$ and $P_{H_2'}$ are commuting orthogonal projectors, $Q := P_1 P_{H_2'}$ is an orthogonal projector. Expanding its trace,
   $$\operatorname{Tr}(Q) = \frac{1}{|H_1||H_2'|}\sum_{g \in H_1}\sum_{h \in H_2'} \operatorname{Tr}(gh).$$
   For commuting $g \in H_1, h \in H_2'$, we cannot have $gh = -I$ because $g^2 = I$ would imply $h = -g \in -H_1$, contradicting $H_1 \cap (-H_2) = \emptyset$. Every term is therefore nonnegative, and $(g, h) = (I, I)$ contributes $2^n$, so $\operatorname{Tr}(Q) > 0$ and $Q \ne 0$. Hence $\|Q\|_{\mathrm{op}} = 1$, and $\|P_1 P_2\|_{\mathrm{op}}^2 = \|P_1 P_2 (P_1 P_2)^\dagger\|_{\mathrm{op}} = \|P_1 P_2 P_1\|_{\mathrm{op}} = 2^{-c}$.

2. Set $H := H_1 \cap H_2$, an abelian subgroup of signed Hermitian Paulis with $-I \notin H$, whose common $+1$-eigenspace $\mathcal{C}$ contains $\mathcal{C}_1 \cup \mathcal{C}_2$ and has dimension $2^n / |H|$. Again using $H_1 \cap (-H_2) = \emptyset$, $\operatorname{Tr}(gh) = 2^n$ for $g = h \in H$ and $0$ otherwise (if $g \ne \pm h$, then $gh \ne \pm I$ is a non-identity Pauli, possibly up to phase $\pm i$, and has trace $0$), so
   $$\operatorname{Tr}(P_1 P_2) = \frac{1}{|H_1||H_2|}\sum_{g \in H_1}\sum_{h \in H_2} \operatorname{Tr}(gh) = \frac{2^n |H|}{|H_1||H_2|} = \frac{d_1 d_2}{\dim \mathcal{C}}.$$
   On the other hand, $\operatorname{Tr}(P_1 P_2) = \operatorname{Tr}(P_1 P_2 P_1) = 2^{-c}\operatorname{Tr}(Q) \ge 2^{-c}$ because $Q$ is a nonzero orthogonal projector (so $\operatorname{Tr}(Q) = \operatorname{rank}(Q) \ge 1$). Thus $\dim \mathcal{C} \le 2^c d_1 d_2$.

3. Immediate from (1) and (2): $\|P_1 P_2\|_{\mathrm{op}} \ge 2^{-(s-1)/2}$ implies $P_1 P_2 \ne 0$ and $c \le s - 1$, whereas $\|P_1 P_2\|_{\mathrm{op}} < 2^{-(s-1)/2}$ implies either $P_1 P_2 = 0$ or $c \ge s$. $\square$

### Lemma 3 (Refined $q$-adaptive clustering dichotomy)
Fix integers $t \ge 2$, $s \ge 2$ satisfying $(t-1)2^{-s/2} < 1$, and $2 \le r \le t$. Let $|v\rangle = \sum_{i=1}^t c_i |s_i\rangle$ be a $t$-term decomposition into normalized $n$-qubit stabilizer states. Then at least one of the following holds:
1. **(Merge branch)** There exist an integer $q$ with $r \le q \le \min(t, 2r-2)$, a subset $I \subseteq \{1, \dots, t\}$ of size $|I| = q$, and a stabilizer code $\mathcal{C}$ of dimension at most $2^{(s-1)(q-1)}$ containing $\{|s_i\rangle : i \in I\}$.
2. **(No-merge branch)** Writing $t = a(r-1) + \rho$ with $a = \lfloor t/(r-1)\rfloor$ and $0 \le \rho \le r-2$,
   $$\Lambda_{\mathrm{S}}(|v\rangle)^2 \le \frac{1}{1 - (t-1)2^{-s/2}}\Bigl(a\,2^{(s-1)(r-2)} + \mathbf{1}_{\rho > 0}\,2^{(s-1)(\rho-1)}\Bigr)\||v\rangle\|^2.$$

**Proof.** Maintain a partition of $\{1, \dots, t\}$ into clusters, each equipped with a stabilizer code containing the stabilizer states indexed by that cluster. Start with $t$ singleton clusters, whose codes are the $1$-dimensional rays of $|s_i\rangle$ (dimension $1 = 2^{(s-1)(1-1)}$).

While there exist two distinct clusters with projectors $P_i, P_j$ satisfying $\|P_i P_j\|_{\mathrm{op}} \ge 2^{-(s-1)/2}$, merge them and assign to the union the containing code from Lemma 2(3). By induction, a cluster of size $q$ has code dimension at most $2^{(s-1)(q-1)}$: merging sizes $q_1, q_2$ gives dimension at most
$$2^{s-1} \cdot 2^{(s-1)(q_1-1)} \cdot 2^{(s-1)(q_2-1)} = 2^{(s-1)(q_1 + q_2 - 1)}.$$
(Note that this holds even if two summands $|s_i\rangle, |s_j\rangle$ are proportional: then $\|P_i P_j\|_{\mathrm{op}} = 1 \ge 2^{-(s-1)/2}$, and their merged cluster has size $2$ and code dimension $1 \le 2^{s-1}$.)

Stop immediately if a merge produces a cluster $I$ of size $q = q_1 + q_2 \ge r$. Since both merged clusters had size at most $r - 1$, we have $r \le q \le \min(t, 2r-2)$, establishing (1).

Otherwise, the procedure terminates with clusters $I_1, \dots, I_h$ ($h \le t$) of sizes $q_j = |I_j|$ satisfying $1 \le q_j \le r - 1$ and $\sum_{j=1}^h q_j = t$, with code dimensions $d_j \le 2^{(s-1)(q_j - 1)}$, and every distinct pair satisfies $\|P_i P_j\|_{\mathrm{op}} \le 2^{-s/2}$ by Lemma 2(3). Set $|v_j\rangle := \sum_{i \in I_j} c_i |s_i\rangle$ and $x_j := \||v_j\rangle\|$. Then $|v\rangle = \sum_{j=1}^h |v_j\rangle$ and, for $i \ne j$, $|\langle v_i, v_j\rangle| = |\langle v_i, P_i P_j v_j\rangle| \le 2^{-s/2} x_i x_j$. Using $2\sum_{i < j} x_i x_j = (\sum_j x_j)^2 - \sum_j x_j^2 \le (h-1)\sum_j x_j^2 \le (t-1)\sum_j x_j^2$,
$$\||v\rangle\|^2 = \sum_{j=1}^h x_j^2 + 2\sum_{i < j}\operatorname{Re}\langle v_i, v_j\rangle \ge \bigl(1 - (t-1)2^{-s/2}\bigr)\sum_{j=1}^h x_j^2.$$
Applying Lemma 1 to each $|v_j\rangle$, the triangle inequality, and Cauchy–Schwarz gives
$$\Lambda_{\mathrm{S}}(|v\rangle)^2 \le \left(\sum_{j=1}^h \sqrt{d_j}\, x_j\right)^2 \le \left(\sum_{j=1}^h d_j\right)\left(\sum_{j=1}^h x_j^2\right) \le \frac{\sum_{j=1}^h 2^{(s-1)(q_j - 1)}}{1 - (t-1)2^{-s/2}}\||v\rangle\|^2.$$
Finally, let $\psi(q) := 2^{(s-1)(q-1)}$. For any integers $1 \le u \le w \le r - 2$:
- if $u \ge 2$, then $\psi(u-1) + \psi(w+1) - \psi(u) - \psi(w) = (2^{s-1} - 1)(\psi(w) - \psi(u-1)) \ge 0$;
- if $u = 1$, then $\psi(w+1) - \psi(1) - \psi(w) = (2^{s-1} - 1)\psi(w) - 1 \ge 2^{s-1} - 2 \ge 0$ (using $s \ge 2$ and $\psi(w) \ge 1$).

Repeatedly replacing a pair $(u, w)$ with $(u-1, w+1)$ (and dropping $0$) weakly increases $\sum_j \psi(q_j)$ until at most one entry is strictly between $0$ and $r - 1$, yielding $\sum_{j=1}^h \psi(q_j) \le a\,\psi(r-1) + \mathbf{1}_{\rho > 0}\,\psi(\rho)$. This proves (2). $\square$

### Lemma 4 (Block elimination)
Let $|v\rangle = \sum_{i=1}^t c_i |s_i\rangle$ be a $t$-term decomposition into normalized $n$-qubit stabilizer states. Suppose a stabilizer code $\mathcal{C}$ of dimension at most $D$ contains $\{|s_i\rangle : i \in I\}$ with $|I| = q \ge 1$, and suppose every vector with at most $t - q$ stabilizer summands satisfies $\Lambda_{\mathrm{S}}(|w\rangle)^2 \le b\||w\rangle\|^2$. Then $\Lambda_{\mathrm{S}}(|v\rangle)^2 \le (D + 2b)\||v\rangle\|^2$.

**Proof.** Let $H$ be the canonical stabilizer group of $\mathcal{C}$, let $P = \mathbb{E}_{g \in H} g$ be its projector, and put $Q_g := (I - g)/2$ for $g \in H$ (where $\mathbb{E}_g$ is the uniform average over $H$).

First, we verify that for any signed Hermitian Pauli $g$ and any normalized stabilizer state $|s\rangle$ (with maximal abelian group $H_s$ of order $2^n$), $Q_g |s\rangle$ is either $0$ or a scalar multiple of a stabilizer state. If $g = \pm I$, $Q_g \in \{0, I\}$ and this is trivial. If $g$ commutes with all of $H_s$, maximality gives $g \in H_s$ (so $Q_g|s\rangle = 0$) or $-g \in H_s$ (so $Q_g|s\rangle = |s\rangle$). Otherwise some $h_0 \in H_s$ anticommutes with $g$, so $H_s^g := \{h \in H_s : hg = gh\}$ has index $2$ in $H_s$ (order $2^{n-1}$). Set $H' := \langle -g, H_s^g \rangle$: it is abelian, does not contain $-I$ (since $-gh = -I$ with $h \in H_s^g$ would imply $g = h \in H_s$, contradicting $h_0 g = -g h_0$), and has order $2^n$ (since $g \notin \pm H_s^g$ for the same reason). Every element of $H'$ fixes $Q_g|s\rangle$, and $\|Q_g|s\rangle\|^2 = \langle s, \frac{I-g}{2} s\rangle = \frac{1}{2}$ (as $\langle s, g s\rangle = \langle s, h_0 g h_0 s\rangle = -\langle s, g s\rangle = 0$), so $\sqrt{2}\,Q_g|s\rangle$ is a stabilizer state.

For every $g \in H$ and $i \in I$, $g|s_i\rangle = |s_i\rangle$ gives $Q_g|s_i\rangle = 0$. Therefore $Q_g|v\rangle$ has at most $t - q$ stabilizer summands, so $\Lambda_{\mathrm{S}}(Q_g|v\rangle) \le \sqrt{b}\|Q_g|v\rangle\|$. Moreover, $\mathbb{E}_g Q_g = (I - P)/2$ and $Q_g^2 = Q_g = Q_g^\dagger$, giving
$$|v\rangle = P|v\rangle + 2\mathbb{E}_g Q_g|v\rangle, \qquad \mathbb{E}_g\|Q_g|v\rangle\|^2 = \langle v, (\mathbb{E}_g Q_g) v\rangle = \tfrac{1}{2}\|(I - P)|v\rangle\|^2.$$
By Lemma 1, the triangle inequality, Jensen's inequality ($\mathbb{E}_g\|Q_g|v\rangle\| \le (\mathbb{E}_g\|Q_g|v\rangle\|^2)^{1/2}$), Cauchy–Schwarz, and $\|P|v\rangle\|^2 + \|(I-P)|v\rangle\|^2 = \||v\rangle\|^2$,
$$\Lambda_{\mathrm{S}}(|v\rangle) \le \sqrt{D}\|P|v\rangle\| + 2\sqrt{b}\,\mathbb{E}_g\|Q_g|v\rangle\| \le \sqrt{D}\|P|v\rangle\| + \sqrt{2b}\|(I-P)|v\rangle\| \le \sqrt{D + 2b}\,\||v\rangle\|.$$
Squaring completes the proof. $\square$

*(Remark: Setting $q = 1$ and $D = 1$ yields the elementary bound $\xi(|v\rangle) \le (2^t - 1)\||v\rangle\|^2$ for all $t \ge 1$ via $c_0 = 0$, $c_t = 1 + 2c_{t-1}$, matching Sinha–Lovitz Theorem 3.5.)*

---

## 4. Main Theorem: Finite Recurrence and Sharp Uniform Bound

### Theorem 1 (Sharp stabilizer rank–extent inequality)
Define the nondecreasing sequence $(b_t)_{t \ge 0}$ recursively by $b_0 := 0$, $b_1 := 1$, and for each $t \ge 2$,
$$b_t := \max\Bigl(b_{t-1},\ \min\Bigl\{2^t - 1,\ \min_{s,\, r} \max\bigl(\mathrm{NM}(t, s, r),\ \max_{r \le q \le \min(t,\, 2r-2)} \mathrm{MG}(t, s, q)\bigr)\Bigr\}\Bigr),$$
where the inner minimum ranges over integers $s \ge 2$ with $(t-1)2^{-s/2} < 1$ and $2 \le r \le t$, and (writing $t = a(r-1) + \rho$ with $a = \lfloor t/(r-1)\rfloor$, $0 \le \rho \le r-2$)
$$\mathrm{NM}(t, s, r) := \frac{a\,2^{(s-1)(r-2)} + \mathbf{1}_{\rho > 0}\,2^{(s-1)(\rho-1)}}{1 - (t-1)2^{-s/2}}, \qquad \mathrm{MG}(t, s, q) := 2^{(s-1)(q-1)} + 2b_{t-q}\quad (\text{with } 2b_0 = 0).$$
Then:
1. **(Finite recurrence bound)** For every $n \ge 1$, every integer $k \ge 1$, and every $|v\rangle \in (\mathbb{C}^2)^{\otimes n}$ with $\chi(|v\rangle) \le k$,
   $$\xi(|v\rangle) \le b_k \||v\rangle\|^2.$$
2. **(Zero-overhead sharp uniform bound)** For every $n \ge 1$, every integer $k \ge 1$, and every $|v\rangle \in (\mathbb{C}^2)^{\otimes n}$ with $\chi(|v\rangle) \le k$,
   $$\xi(|v\rangle) \le 2^{2\sqrt{2}\sqrt{k\log_2 k}}\||v\rangle\|^2 \qquad (\text{with } 1\log_2 1 = 0).$$

**Proof of (1).** We induct on $t$ to show that every linear combination of at most $t$ normalized stabilizer states satisfies $\Lambda_{\mathrm{S}}(|v\rangle)^2 \le b_t \||v\rangle\|^2$. The cases $t = 0$ ($|v\rangle = 0$) and $t = 1$ ($|v\rangle = c_1|s_1\rangle$) are immediate. For $t \ge 2$, if $|v\rangle$ uses at most $t - 1$ summands, the induction hypothesis and $b_{t-1} \le b_t$ apply. If $|v\rangle$ uses exactly $t$ summands, the bound $2^t - 1$ holds by repeated $q = 1$ elimination (Lemma 4), and for any admissible $(s, r)$, Lemma 3 either yields $\mathrm{NM}(t, s, r)\||v\rangle\|^2$ directly or produces a stabilizer code of dimension at most $2^{(s-1)(q-1)}$ containing $q \in [r, \min(t, 2r-2)]$ summands. If $q = t$, the code contains $|v\rangle$ and Lemma 1 gives $2^{(s-1)(t-1)}\||v\rangle\|^2 = \mathrm{MG}(t, s, t)\||v\rangle\|^2$; if $q < t$, Lemma 4 and the induction hypothesis give $\mathrm{MG}(t, s, q)\||v\rangle\|^2$. Taking the minimum over admissible $(s, r)$ and $2^t - 1$ completes the induction. $\square$

**Proof of (2).** Set $c := 2\sqrt{2}$ (so $c^2 = 8$) and define $f(1) := 0$ and, for $x > 1$,
$$L(x) := \log_2 x, \qquad f(x) := c\sqrt{x L(x)} = \frac{c}{\sqrt{\ln 2}}\sqrt{x\ln x}.$$
Differentiating with $u = \ln x > 0$ gives
$$f'(x) = \frac{c}{2\sqrt{\ln 2}}\,x^{-1/2}\bigl(u^{1/2} + u^{-1/2}\bigr) = \frac{c}{2}\sqrt{\frac{L(x)}{x}}\left(1 + \frac{1}{L(x)\ln 2}\right) > 0,$$
$$f''(x) = -\frac{c}{4\sqrt{\ln 2}}\,x^{-3/2}\bigl(u^{1/2} + u^{-3/2}\bigr) < 0.$$
Thus $f$ is continuous and strictly increasing on $[1, \infty)$, and strictly concave on $(1, \infty)$ (with $f'$ strictly decreasing on $(1, \infty)$).

We prove $b_t \le 2^{f(t)}$ for all integers $t \ge 1$. Note $b_1 = 1 = 2^{f(1)}$.

*Base cases $2 \le t \le 15$:* Consider the convex function $g(x) := 2^{x/8} - x$ on $[2, 16]$. At the endpoints, $g(2) = 2^{1/4} - 2 < 0$ and $g(16) = 4 - 16 = -12 < 0$, so $2^{t/8} < t$, i.e., $t < 8\log_2 t$, i.e., $t < c\sqrt{t\log_2 t} = f(t)$, for all $t \in [2, 16]$. Hence $b_t \le 2^t - 1 < 2^t < 2^{f(t)}$ for all $2 \le t \le 15$.

*Inductive step ($t \ge 16$):* Assume $b_m \le 2^{f(m)}$ for all $1 \le m < t$. Write $L := L(t) = \log_2 t \ge 4$ and choose
$$s := \lfloor 2\log_2(t-1)\rfloor + 2, \qquad r := \left\lfloor \frac{f(t) - 1}{2(s - 1)} \right\rfloor + 1.$$
Note the bounds on $s$:
$$2\log_2(t-1) + 1 < s \le 2\log_2(t-1) + 2,$$
so $s \ge 9$ (as $t - 1 \ge 15 \implies 2\log_2 15 > 7$), $s - 1 \le 2\log_2(t-1) + 1 < 2L + 1$, and $2^{-s/2} < \frac{1}{\sqrt{2}(t-1)}$, which implies
$$(t-1)2^{-s/2} < \frac{1}{\sqrt{2}} < 1 \qquad\text{and}\qquad \frac{1}{1 - (t-1)2^{-s/2}} < \frac{1}{1 - 1/\sqrt{2}} = 2 + \sqrt{2} < 4.$$

**Check $2 \le r \le t$.** For $r \ge 2$, we need $f(t) \ge 2s - 1$. Since $2s - 1 \le 4\log_2(t-1) + 3 < 4L + 3$, check $h(x) := f(x) - 4L(x) - 3$: at $x = 16$, $h(16) = 16\sqrt{2} - 19 > 22 - 19 = 3 > 0$, and for $x \ge 16$,
$$h'(x) = f'(x) - \frac{4}{x\ln 2} > \frac{\sqrt{2 L(x)}}{\sqrt{x}} - \frac{4}{x\ln 2} = \frac{\sqrt{2xL(x)} - 4/\ln 2}{x} > 0,$$
since $\sqrt{2xL(x)} \ge \sqrt{128} > 11 > 6 > 4/\ln 2$ (using $\ln 2 > 2/3$, as $2^3 = 8 > e^2$). Thus $f(t) > 4L + 3 > 2s - 1$ and $r \ge 2$. For $r \le t$, note $s - 1 \ge 8$ so $2(s-1) \ge 16$, and $L < t$ (as $2^t > t$) gives $f(t) = 2\sqrt{2}\sqrt{tL} < 3t$, so $r \le \frac{f(t)-1}{2(s-1)} + 1 < \frac{3t}{16} + 1 < t$ for all $t \ge 16$.

**No-merge bound.** Each of the at most $t$ clusters has size at most $r - 1$, so the numerator of $\mathrm{NM}(t, s, r)$ is at most $t \cdot 2^{(s-1)(r-2)}$. Since $r - 1 \le \frac{f(t)-1}{2(s-1)}$, we have $(s-1)(r-2) \le \frac{f(t)-1}{2} - (s-1) = \frac{f(t)}{2} - s + \frac{1}{2}$. Combined with the prefactor $< 4$,
$$\log_2 \mathrm{NM}(t, s, r) < 2 + L + \frac{f(t)}{2} - s + \frac{1}{2} < \frac{f(t)}{2} + \frac{3}{2} + L - 2\log_2(t-1) = \frac{f(t)}{2} + \frac{3}{2} - L + 2\log_2\frac{t}{t-1}.$$
For $t \ge 16$, $L \ge 4$ and $\frac{t}{t-1} \le \frac{16}{15} < \sqrt{2}$ (as $256 < 450$), so $2\log_2\frac{t}{t-1} < 1$ and $\frac{3}{2} - L + 2\log_2\frac{t}{t-1} < -\frac{3}{2} < 0$. Hence $\mathrm{NM}(t, s, r) < 2^{f(t)/2} < 2^{f(t)}$.

**Merge bound.** Fix any integer $q$ with $r \le q \le \min(t, 2r-2)$. Using $r - 1 \le \frac{f(t)-1}{2(s-1)}$,
$$(s-1)(q-1) \le (s-1)(2r-3) = 2(s-1)(r-1) - (s-1) \le f(t) - 1 - (s-1) = f(t) - s,$$
so $2^{(s-1)(q-1)} \le 2^{-s} 2^{f(t)}$. If $q = t$, then $\mathrm{MG}(t, s, t) \le 2^{-s} 2^{f(t)} < 2^{f(t)}$. If $q < t$, then $t - q \ge 1$. Since $f$ is continuous on $[1, t]$ and $f'$ is strictly decreasing on $(1, t]$, the Mean Value Theorem gives $f(t) - f(t-q) = q f'(\xi) \ge q f'(t) \ge r f'(t)$ for some $\xi \in (t-q, t)$. By the induction hypothesis,
$$\mathrm{MG}(t, s, q) \le 2^{-s} 2^{f(t)} + 2\cdot 2^{f(t-q)} \le \bigl(2^{-s} + 2^{1 - r f'(t)}\bigr)2^{f(t)}.$$
Thus it suffices to prove
$$r f'(t) \ge 1 + \log_2\!\left(\frac{1}{1 - 2^{-s}}\right).$$
For the right-hand side, $s \ge 9$ gives $x := 2^{-s} \le \frac{1}{512} < \frac{1}{4}$, and using $\ln(1 + y) \le y$ and $3\ln 2 > 2$ ($2^3 = 8 > e^2$),
$$\log_2\!\left(\frac{1}{1 - x}\right) = \frac{1}{\ln 2}\ln\!\left(1 + \frac{x}{1-x}\right) \le \frac{x}{(1-x)\ln 2} \le \frac{4x}{3\ln 2} < 2x = 2^{1-s} < \frac{1}{(t-1)^2},$$
since $s > 2\log_2(t-1) + 1 \implies 2^{1-s} < (t-1)^{-2}$.

For the left-hand side, $r > \frac{f(t)-1}{2(s-1)}$ and $s - 1 < 2L + 1$ give
$$r f'(t) > \frac{f(t) f'(t)}{2(2L+1)} - \frac{f'(t)}{2(2L+1)}.$$
Using $c^2 = 8$ (so $c \cdot \frac{c}{2} = 4$),
$$\frac{f(t) f'(t)}{2(2L+1)} = \frac{2L + 2/\ln 2}{2L + 1} = 1 + \frac{2/\ln 2 - 1}{2L + 1}.$$
Because $\ln 2 < 0.7$ ($e^{0.7} > 1 + 0.7 + 0.245 + 0.057 > 2$), we have $2/\ln 2 - 1 > 20/7 - 1 = 13/7 > 9/5$; and for $L \ge 4$, $2L + 1 \le \frac{9}{4}L$, giving
$$\frac{2/\ln 2 - 1}{2L + 1} > \frac{9/5}{9L/4} = \frac{4}{5L}.$$
For the subtracted term, using $1/\ln 2 < 3/2$ and $L \ge 4$ (so $2(2L+1) \ge 18$),
$$\frac{f'(t)}{2(2L+1)} = \frac{\sqrt{2}}{\sqrt{tL}}\cdot\frac{L + 1/\ln 2}{2(2L + 1)} = \frac{\sqrt{2}}{\sqrt{tL}}\left(\frac{1}{4} + \frac{1/\ln 2 - 1/2}{2(2L + 1)}\right) < \frac{\sqrt{2}}{\sqrt{tL}}\left(\frac{1}{4} + \frac{1}{18}\right) = \frac{11\sqrt{2}}{36\sqrt{tL}} < \frac{1}{2\sqrt{tL}} < \frac{1}{\sqrt{tL}},$$
since $(11\sqrt{2})^2 = 242 < 324 = 18^2$. Moreover, $t \ge 4\log_2 t$ for all $t \ge 16$ (equality at $t = 16$, and $\frac{d}{dt}(t - 4\log_2 t) = 1 - \frac{4}{t\ln 2} > 1 - \frac{4}{16\cdot 2/3} = \frac{5}{8} > 0$), so $\frac{1}{\sqrt{tL}} \le \frac{1}{2L}$. Finally, $(t-1)^2 > 5\log_2 t$ for all $t \ge 16$ ($225 > 20$ at $t = 16$, and $\frac{d}{dt}((t-1)^2 - 5\log_2 t) = 2(t-1) - \frac{5}{t\ln 2} > 30 - 1 > 0$), so $\frac{1}{(t-1)^2} < \frac{1}{5L}$. Combining these estimates yields
$$r f'(t) > 1 + \frac{4}{5L} - \frac{1}{2L} = 1 + \frac{3}{10L} > 1 + \frac{1}{5L} > 1 + \frac{1}{(t-1)^2} > 1 + \log_2\!\left(\frac{1}{1 - 2^{-s}}\right).$$
Therefore $\mathrm{MG}(t, s, q) \le 2^{f(t)}$ for all $q \in [r, \min(t, 2r-2)]$, completing the induction. $\square$

*(Sharpness remark: Within the fixed-threshold clustering and $q$-elimination recurrence $\mathrm{MG}(t, s, q) = 2^{(s-1)(q-1)} + 2b_{t-q}$ with $s - 1 \approx 2\log_2 t$ and $q \in [r, 2r-2]$, setting $f(t) = c\sqrt{t\log_2 t}$ requires $r f'(t) \gtrsim 1$ (from $q = r$) and $2(2r)\log_2 t \lesssim f(t)$ (from $q = 2r-2$), forcing $f(t)f'(t) \gtrsim 4\log_2 t$ and hence $c \ge 2\sqrt{2}$. The factor $c = 2\sqrt{2}$ is therefore sharp for this recurrence; the subleading margin $\frac{2}{\ln 2} - 1 \approx +1.885$ beats the $+1$ overhead of $s - 1 < 2L + 1$ with no additive constant needed.)*

---

## 5. Consequences for PC-294: $\chi_\delta(|H\rangle^{\otimes n})$ and General Single-Qubit Magic States

### Corollary 1 (Span-projection fidelity bound; cf. Sinha–Lovitz Theorem 6.1)
Let $|\phi\rangle \in (\mathbb{C}^2)^{\otimes n}$ be a unit vector, $0 \le \delta < 1$, and $k := \chi_\delta(|\phi\rangle) \ge 1$. Then
$$b_k \ge \frac{1 - \delta^2}{F_{\mathrm{S}}(|\phi\rangle)} \qquad\text{and}\qquad 2^{2\sqrt{2}\sqrt{k\log_2 k}} \ge \frac{1 - \delta^2}{F_{\mathrm{S}}(|\phi\rangle)}.$$

**Proof.** Pick $|w\rangle$ with $\chi(|w\rangle) \le k$ and $\||\phi\rangle - |w\rangle\| \le \delta$, and let $V$ be the span of $k$ stabilizer states containing $|w\rangle$, with orthogonal projector $P_V$. Since $P_V|\phi\rangle$ is the closest vector in $V$ to $|\phi\rangle$, Pythagoras gives $\|P_V|\phi\rangle\|^2 = 1 - \||\phi\rangle - P_V|\phi\rangle\|^2 \ge 1 - \delta^2 > 0$. Let $|u\rangle := P_V|\phi\rangle \in V$; then $\chi(|u\rangle) \le k$ and Theorem 1 gives $\Lambda_{\mathrm{S}}(|u\rangle)^2 \le \mathcal{B}_k \||u\rangle\|^2$ for $\mathcal{B}_k \in \{b_k, 2^{2\sqrt{2}\sqrt{k\log_2 k}}\}$. For any decomposition $|u\rangle = \sum_{j=1}^m a_j |s_j\rangle$ into normalized stabilizer states,
$$\|P_V|\phi\rangle\|^2 = \langle \phi, u\rangle = \sum_{j=1}^m a_j \langle \phi, s_j\rangle \le \left(\sum_{j=1}^m |a_j|\right)\sqrt{F_{\mathrm{S}}(|\phi\rangle)}.$$
Taking the infimum over decompositions, squaring, and applying Theorem 1 gives $\|P_V|\phi\rangle\|^4 \le \mathcal{B}_k \|P_V|\phi\rangle\|^2 F_{\mathrm{S}}(|\phi\rangle)$. Dividing by $\|P_V|\phi\rangle\|^2 > 0$ and substituting $\|P_V|\phi\rangle\|^2 \ge 1 - \delta^2$ proves both inequalities. $\square$

### Corollary 2 (Explicit unconditional lower bound on $\chi_\delta(|H\rangle^{\otimes n})$)
Let $|\phi\rangle \in \mathbb{C}^2$ be any normalized single-qubit non-stabilizer state, put $\beta(\phi) := -\log_2 F_{\mathrm{S}}(|\phi\rangle) > 0$, and let $0 \le \delta < 1$. For every $n \ge 1$ such that
$$L := n\,\beta(\phi) - \log_2\!\left(\frac{1}{1-\delta^2}\right) > 4,$$
putting $M := L^2 / 8 > 2$, we have
$$\chi_\delta(|\phi\rangle^{\otimes n}) \ge \exp\!\bigl(W_0(M\ln 2)\bigr) = \frac{M\ln 2}{W_0(M\ln 2)} > \frac{M}{\log_2 M} = \frac{L^2}{16\log_2 L - 24},$$
where $W_0$ is the principal branch of the Lambert $W$-function. In addition, $\chi_\delta(|\phi\rangle^{\otimes n}) \ge \min\{k \ge 1 : b_k \ge 2^L\}$.

In particular, for $|H\rangle = \cos(\pi/8)|0\rangle + \sin(\pi/8)|1\rangle$ (equivalently $|T\rangle$), $F_{\mathrm{S}}(|H\rangle) = \cos^2(\pi/8) = (2+\sqrt{2})/4$ and $\beta := \beta(|H\rangle) = \log_2(4 - 2\sqrt{2}) \ge 0.228446696836387$ (`ROUND_FLOOR`), giving
$$\liminf_{n \to \infty} \frac{\chi_\delta(|H\rangle^{\otimes n})}{n^2 / \log_2 n} \ge \frac{\beta^2}{16} \ge 3.2617433309 \times 10^{-3},$$
an exact **$18\times$** improvement over Sinha–Lovitz Corollary 3.6 ($\beta^2/288 \ge 1.8120796283 \times 10^{-4}$) and an exact **$2\times$** improvement over optimally tuned Sinha–Lovitz Theorem 3.5 ($\beta^2/32 \ge 1.6308716654 \times 10^{-3}$).

**Proof.** By multiplicativity of stabilizer fidelity on states of at most three qubits (`arXiv:1808.00128v2`, Theorem 5, Corollary 1, and Corollary 3; quoted as Proposition 6.3 in `arXiv:2610.06819v1`), $F_{\mathrm{S}}(|\phi\rangle^{\otimes n}) = F_{\mathrm{S}}(|\phi\rangle)^n = 2^{-n\beta(\phi)}$. For $|H\rangle$, comparing with the six single-qubit Pauli eigenstates gives $F_{\mathrm{S}}(|H\rangle) = |\langle 0 | H\rangle|^2 = |\langle + | H\rangle|^2 = \cos^2(\pi/8) = (2+\sqrt{2})/4 = 1/(4-2\sqrt{2})$ (verified to 50 digits in `verify.py`).

Corollary 1 gives $b_k \ge 2^L$ (yielding the finite-recurrence lower bound) and $2\sqrt{2}\sqrt{k\log_2 k} \ge L$, i.e., $k\log_2 k \ge M := L^2/8 > 2$. Rewriting this as $(\ln k)e^{\ln k} \ge M\ln 2$ and applying the strictly increasing principal branch $W_0$ yields $\ln k \ge W_0(M\ln 2)$, i.e., $k \ge \exp(W_0(M\ln 2)) = M\ln 2 / W_0(M\ln 2)$. For the elementary closed form, if $k \le M/\log_2 M$ then (since $M > 2 \implies \log_2 M > 1$) we have $k < M$ and hence either $k = 1$ (giving $k\log_2 k = 0 < M$) or $1 < k < M$ (giving $k\log_2 k < (M/\log_2 M)\log_2 M = M$), a contradiction in both cases. Thus $k > M/\log_2 M = L^2 / (8\log_2(L^2/8)) = L^2 / (16\log_2 L - 24)$. Letting $n \to \infty$ gives $L = (\beta + o(1))n$ and $\log_2 L = (1 + o(1))\log_2 n$, establishing the asymptotic constant $\beta^2/16$. $\square$

---

## 6. Certified Numerical Verification and Quantitative Comparisons

The standalone verifier `verify.py` (using `flint.arb` with outward IEEE-754 rounding via `math.nextafter` and exact matrix checks; stdout archived in `check_output.txt`) verifies:
- Exact Clifford equivalence $U|T\rangle = e^{-i\pi/8}|H\rangle$ and $F_{\mathrm{S}}(|H\rangle) = \max_{s \in \mathcal{S}_1} |\langle s|H\rangle|^2 = \cos^2(\pi/8)$ to $< 10^{-45}$.
- Lemma 2 exhaustively on all $7^2 = 49$ ordered pairs of $1$-qubit stabilizer codes ($43$ nonzero) and all $91^2 = 8281$ ordered pairs of $2$-qubit stabilizer codes ($6991$ nonzero), plus $200$ seeded random pairs on $3$ qubits ($188$ nonzero) and $100$ on $4$ qubits ($95$ nonzero).
- Lemma 4's Pauli-projection closure claim exhaustively on all $48$ ($n=1$) and $1920$ ($n=2$) pairs of signed Hermitian Paulis and stabilizer states.
- All elementary numerical inequalities, derivatives ($f'$, $f'' < 0$ vs central differences), base cases $1 \le t \le 16$, and direct inductive inequalities for $t = 16, \dots, 2000$ (minimum merge margin $+0.086757$ bits; minimum no-merge margin $+17.058612$ bits).
- Outward-rounded upper bounds on $\log_2 b_k$ for all $1 \le k \le 5000$ (note: restricting the inner search over $r$ for $t > 200$ to a window around the optimum always produces a *sound upper bound* on $b_k$, though not necessarily its exact global minimum), confirming $b_k \le 2^{2\sqrt{2}\sqrt{k\log_2 k}}$ for all $2 \le k \le 5000$.

### Selected certified finite-$k$ comparisons ($\log_2$ upper bounds on $\xi(|v\rangle)/\||v\rangle\|^2$, outward-rounded `ROUND_CEILING`)

| $k$ | Certified $\log_2 b_k$ | Uniform $2\sqrt{2}\sqrt{k\log_2 k}$ | SL Thm 3.5 (opt. $r$) | SL Cor 3.6 | SL3.5 / $b_k$ | SL3.6 / $b_k$ |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 8.3867 | 16.3020 | 10.0001 | 78.8897 | 1.192 | 9.407 |
| 100 | 47.9376 | 72.9047 | 100.0001 | 331.7703 | 2.086 | 6.921 |
| 200 | 79.0730 | 110.5901 | 170.1509 | 498.9420 | 2.152 | 6.310 |
| 500 | 146.0803 | 189.3757 | 285.4526 | 847.0753 | 1.954 | 5.799 |
| 1000 | 229.0205 | 282.3585 | 420.3157 | 1256.6117 | 1.835 | 5.487 |
| 3000 | 452.0052 | 526.5149 | 777.6239 | 2328.5023 | 1.720 | 5.151 |
| 5000 | 614.0004 | 701.0767 | 1032.5085 | 3093.0815 | 1.682 | 5.038 |

*(Exact-integer upper bounds such as $10$ and $100$ display as `10.0001` and `100.0001` because `verify.py` applies `math.nextafter(..., +inf)` before `Decimal` `ROUND_CEILING`.)*

### Selected unconditional lower bounds on $\chi_{0.01}(|H\rangle^{\otimes n})$ ($L$ outward-rounded `ROUND_FLOOR`)

| $n$ | $L$ | Ours (DP $b_k$) | Ours (Lambert-$W$) | Ours (closed form) | SL Thm 3.5 | SL Cor 3.6 | Gain vs SL3.5 | Gain vs SL3.6 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 200 | 45.689 | 94 | 47 | 33 | 46 | 5 | 2.043 | 18.800 |
| 500 | 114.223 | 343 | 212 | 153 | 115 | 18 | 2.983 | 19.056 |
| 1000 | 228.446 | 997 | 692 | 515 | 345 | 54 | 2.890 | 18.463 |
| 2000 | 456.893 | 3051 | 2333 | 1779 | 1165 | 173 | 2.619 | 17.636 |
| 10000 | 2284.466 | — | 42435 | 33774 | 21204 | 2900 | 2.001 | 14.633 |
| 1000000 | 228446.696 | — | 234609792 | 200088564 | 117304632 | 14613099 | 2.000 | 16.055 |

*(Full table including $\delta = 0.1$ and additional $n, k$ values is in `check_output.txt`.)*

---

## 7. Exact Scope and Honest Limitations

- **What is proved:** A self-contained, unconditional improvement of the universal stabilizer rank–extent inequality (Theorem 1) and the resulting unconditional $\Omega_\delta(n^2/\log n)$ lower bound on $\chi_\delta(|\phi\rangle^{\otimes n})$ for every single-qubit non-stabilizer pure state $|\phi\rangle$ and fixed $0 \le \delta < 1$, improving the asymptotic coefficient for $|H\rangle^{\otimes n}$ from $\beta^2/288$ (`arXiv:2610.06819v1` Cor 3.6) and $\beta^2/32$ (`arXiv:2610.06819v1` Thm 3.5) to $\beta^2/16$, plus stronger certified finite-$n$ bounds via $b_k$ ($k \le 5000$).
- **What is NOT proved:** This does **not** remove the $1/\log n$ loss to reach $\Omega_\delta(n^2)$, does **not** prove or refute unconditional exponential growth $2^{\Omega(n)}$ for either $\chi(|H\rangle^{\otimes n})$ or $\chi_\delta(|H\rangle^{\otimes n})$, and does **not** improve the upper-bound exponent. It also does not formalize or claim improvements for the Clifford rank–coefficient norm bound in Section 4 of `arXiv:2610.06819v1` (though the same discrete-overlap and $q$-adaptive ideas may apply there).
- **Optimality within the method:** As noted after Theorem 1, $c = 2\sqrt{2}$ is tight for fixed-threshold clustering with $b_t \le 2^{(s-1)(q-1)} + 2b_{t-q}$ over $q \in [r, 2r-2]$. We also tested commuting-subgroup 2-cluster elimination ($b_t \le d_1 + 2^c d_2 + 4b_{t-(q_1+q_2)}$) and solo-cluster elimination ($d_1 + 2b_{t-q_1}$); neither reduces $c$ below $2\sqrt{2}$ (nor improved $b_k$ for $k \le 250$). Removing $\sqrt{\log_2 k}$ or reducing $c$ further appears to require bypassing the Gershgorin $\eta \approx t^{-1}$ clustering barrier.

---

## 8. Sources Cited

All references below were opened directly during this work:
1. Pulkit Sinha and Benjamin Lovitz, *Improved bounds on stabilizer extent and Clifford rank*, arXiv:2610.06819v1 (5 Oct 2026), <https://arxiv.org/html/2610.06819>. (Sections 1, 3, 6, Appendix C.1–C.2.)
2. Sergey Bravyi, Dan Browne, Padraic Calpin, Earl Campbell, David Gosset, and Mark Howard, *Simulation of quantum circuits by low-rank stabilizer decompositions*, Quantum 3, 181 (2019), arXiv:1808.00128v2 (27 Aug 2019), <https://arxiv.org/html/1808.00128>. (Theorem 1, Eq. (32), Corollary 1, Corollary 3, Theorem 4, Theorem 5, Proposition 4.)
3. Shir Peleg, Amir Shpilka, and Ben Lee Volk, *Lower Bounds on Stabilizer Rank*, Quantum (2022), arXiv:2106.03214, <https://arxiv.org/abs/2106.03214>. (Abstract.)
4. Saeed Mehraban and Mehrdad Tahmasbi, *Quadratic Lower bounds on the Approximate Stabilizer Rank: A Probabilistic Approach*, arXiv:2305.10277, <https://arxiv.org/abs/2305.10277>. (Abstract.)
5. Hammam Qassim, Hakop Pashayan, and David Gosset, *Improved upper bounds on the stabilizer rank of magic states*, arXiv:2106.07740, <https://arxiv.org/abs/2106.07740>. (Abstract.)
