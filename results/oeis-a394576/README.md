# OEIS A394576 — Hoang Xuan Thanh's Conjectures 1, 2, and 3 (2026)

- **Source:** [OEIS A394576](https://oeis.org/A394576) (Hoang Xuan Thanh, May 11, 2026; Conjectures 2 & 3 added Sep 7, 2026)
- **Status:** Proved
- **Verification:** ✅

## Exact Statement

Define the strictly increasing sequence of positive integers $(a(n))_{n \ge 1}$ greedily by $a(1) = 1$ and, for $n \ge 1$, letting $a(n+1)$ be the smallest integer strictly greater than $a(n)$ that is not equal to $a(k) + a(k+1) + a(k+2)$ for any $1 \le k \le n - 2$ (equivalently, no term equals the sum of three consecutive terms).

For $n \ge 1$, set
$$d(n) := \left\lfloor \frac{4n - 1}{3} \right\rfloor - a(n).$$

For $k \ge 1$, define
$$S(k) := \frac{7 \cdot 9^{k-1} + 1}{8}, \qquad E(k) := \frac{15 \cdot 9^{k-1} + 9}{8}, \qquad L(k) := 9^{k-1} + 2,$$
and for $k \ge 2$, define
$$G(k) := 6 \cdot 9^{k-2} - 2, \qquad A_k := \frac{9^{k-2} - 1}{4}, \qquad B_k := 9^{k-2}, \qquad C_k := \frac{3(9^{k-2} - 1)}{4}.$$

The three conjectures in OEIS A394576 assert:

1. **Conjecture 1:** For all $n \ge 1$, $a(n) \le \lfloor (4n - 1) / 3 \rfloor$ (i.e., $d(n) \ge 0$).
2. **Conjecture 2:** The sequence alternates between maximal "stable blocks" $[S(k), E(k)]$ of length $L(k) = 9^{k-1} + 2$ where $a(n) = \lfloor (4n - 1) / 3 \rfloor$ (bounded on both sides by $d \ne 0$, except at $n = 1$) and "gaps" $[E(k-1) + 1, S(k) - 1]$ of length $G(k) = 6 \cdot 9^{k-2} - 2$.
3. **Conjecture 3:** Everywhere $d(n) \in \{0, 1\}$, and for every $k \ge 2$, the word $(d(n))_{n = E(k-1)+1}^{S(k)-1}$ in the $k$-th gap is exactly
   $$X^{A_k}\, Y^{B_k}\, X^{C_k}\, (1), \qquad X = (1, 0, 0),\quad Y = (1, 1, 0),$$
   whose sum of entries is $A_k + 2 B_k + C_k + 1 = 3 \cdot 9^{k-2}$.

## Literature Check

Checked on 2026-12-14 against `docs/prior-art-venues.md`:

- **OEIS A394576 entry** (last modified 2026-12-14): Conjectures 1–3 are explicitly listed as open conjectures, verified empirically up to $n = 5 \cdot 10^6$. The linked Zenodo deposit (`10.5281/zenodo.22674326`) by the same author describes computation algorithms, not a proof.
- **OEIS full-text search & cross-references:** Only cross-referenced by A399801 (the pair-sum variant $a(k)+a(k+2)$) and related to A394676 (4-term sums, also open).
- **arXiv, zbMATH, MathOverflow, Math StackExchange:** No proof or counterexample found for A394576.

## Computational Exploration

[`explore.py`](explore.py) generates $a(n)$ in $O(N)$ time up to $N = 200{,}000$ (covering blocks $k = 1, \dots, 6$) and confirms:

- Zero violations of Conjecture 1 up to $n = 200{,}000$.
- Exact match of all stable blocks $[S(k), E(k)]$, boundaries, and gap words $X^{A_k} Y^{B_k} X^{C_k} (1)$ for $k = 1, \dots, 6$.
- Every 4-element block $\{4m, 4m+1, 4m+2, 4m+3\}$ ($m \ge 1$) contains **exactly one** skipped integer, namely $s(m) = a(m) + a(m+1) + a(m+2) = 4m + r(m)$ with $r(m) \in \{0, 1, 2\}$.

## Proof or Counterexample

We prove all three conjectures simultaneously via an exact 3-inflation characterization of the skipped integers.

### Step 1: Explicit Candidate Sequence

For $t \ge 0$, define the boundary sequences (all integers since $9^t \equiv 1 \pmod 8$):
$$u_{2t} := \frac{7 \cdot 9^t + 1}{8}, \qquad u_{2t+1} := \frac{21 \cdot 9^t + 3}{8}, \qquad v_j := u_j + 3^j - 1 \quad (j \ge 0).$$
One verifies directly from the closed forms that for all $t \ge 0$:
$$u_{2t} \le v_{2t} < u_{2t+1} \le v_{2t+1} < u_{2t+2},$$
together with the four scaling identities:
$$3 u_{2t} = u_{2t+1}, \qquad 3 v_{2t} + 2 = v_{2t+1}, \qquad 3 u_{2t+1} - 1 = u_{2t+2}, \qquad 3 v_{2t+1} + 1 = v_{2t+2}. \tag{$\star$}$$

Since the intervals $[u_j, u_{j+1} - 1]$ ($j \ge 0$) partition $\mathbb{Z}_{\ge 1}$, define $r : \mathbb{Z}_{\ge 1} \to \{0, 1, 2\}$ on each $[u_j, u_{j+1} - 1]$ by:
$$r(m) := \begin{cases} 2 & \text{if } j \text{ is even and } u_j \le m \le v_j, \\ 0 & \text{if } j \text{ is odd and } u_j \le m \le v_j, \\ 1 & \text{if } v_j < m < u_{j+1}. \end{cases}$$

Next, define $d_0 : \mathbb{Z}_{\ge 1} \to \{0, 1\}$ by $d_0(1) = d_0(2) = d_0(3) = 0$ and, for every $m \ge 1$:
$$(d_0(3m+1),\, d_0(3m+2),\, d_0(3m+3)) := \begin{cases} (0, 0, 0) & \text{if } r(m) = 0, \\ (1, 0, 0) & \text{if } r(m) = 1, \\ (1, 1, 0) & \text{if } r(m) = 2, \end{cases}$$
and define the candidate sequence $b(n) := \lfloor (4n - 1) / 3 \rfloor - d_0(n)$ for $n \ge 1$.

### Step 2: Block Complement Property

We have $b(1) = 1, b(2) = 2, b(3) = 3$. For every $m \ge 1$, the values of $\lfloor (4n-1)/3 \rfloor$ at $n = 3m+1, 3m+2, 3m+3$ are $4m+1, 4m+2, 4m+3$, so subtracting $(d_0(3m+1), d_0(3m+2), d_0(3m+3))$ gives:
- $r(m) = 0$: $(b(3m+1), b(3m+2), b(3m+3)) = (4m+1, 4m+2, 4m+3) = \{4m, 4m+1, 4m+2, 4m+3\} \setminus \{4m\}$,
- $r(m) = 1$: $(b(3m+1), b(3m+2), b(3m+3)) = (4m, 4m+2, 4m+3) = \{4m, 4m+1, 4m+2, 4m+3\} \setminus \{4m+1\}$,
- $r(m) = 2$: $(b(3m+1), b(3m+2), b(3m+3)) = (4m, 4m+1, 4m+3) = \{4m, 4m+1, 4m+2, 4m+3\} \setminus \{4m+2\}$.

Hence $b$ is strictly increasing on $\mathbb{Z}_{\ge 1}$ with $b(1) = 1$, and its complement in $\mathbb{Z}_{\ge 1}$ is precisely
$$\mathbb{Z}_{\ge 1} \setminus \{b(n) : n \ge 1\} = \{4m + r(m) : m \ge 1\}.$$

### Step 3: Self-Consistency of the 3-Term Sums

First, for every $n \ge 1$ (checking $n \equiv 1, 2, 0 \pmod 3$),
$$\left\lfloor \frac{4n-1}{3} \right\rfloor + \left\lfloor \frac{4(n+1)-1}{3} \right\rfloor + \left\lfloor \frac{4(n+2)-1}{3} \right\rfloor = 4n + 2.$$
Therefore,
$$b(n) + b(n+1) + b(n+2) = 4n + 2 - \bigl(d_0(n) + d_0(n+1) + d_0(n+2)\bigr).$$

We claim that for every $n \ge 1$,
$$d_0(n) + d_0(n+1) + d_0(n+2) = 2 - r(n). \tag{$\dagger$}$$
For $n \in \{1, 2, 3\}$ this is checked directly: $d_0(1..5) = (0, 0, 0, 1, 1)$ and $r(1..3) = (2, 1, 0)$, giving $0+0+0=0=2-2$, $0+0+1=1=2-1$, $0+1+1=2=2-0$.

For $n \ge 4$, write $n = 3p + q$ with $p \ge 1$ and $q \in \{1, 2, 3\}$. From the block definition of $d_0$:
- $d_0(3p+1) + d_0(3p+2) + d_0(3p+3) = r(p)$,
- $d_0(3p+2) + d_0(3p+3) + d_0(3p+4) = \mathbf{1}_{r(p)=2} + \mathbf{1}_{r(p+1) \ge 1}$,
- $d_0(3p+3) + d_0(3p+4) + d_0(3p+5) = r(p+1)$.

Thus ($\dagger$) is equivalent to the three identities, for all $p \ge 1$:
$$r(3p+1) = 2 - r(p), \qquad r(3p+2) = 2 - \mathbf{1}_{r(p)=2} - \mathbf{1}_{r(p+1) \ge 1}, \qquad r(3p+3) = 2 - r(p+1).$$
These follow immediately from the scaling identities ($\star$) by checking the location of $p$ relative to the interval endpoints $u_j, v_j$:
- Interior of a $2$-run ($u_{2t} \le p < v_{2t}$): $(r(p), r(p+1)) = (2, 2)$ maps to $(0, 0, 0)$, lying in $[u_{2t+1}, v_{2t+1}]$.
- Right end of a $2$-run ($p = v_{2t}$): $(2, 1)$ maps to $(0, 0, 1)$, matching $3 v_{2t} + 2 = v_{2t+1}$.
- Interior of a $1$-run before a $0$-run ($v_{2t} < p < u_{2t+1} - 1$): $(1, 1)$ maps to $(1, 1, 1)$, lying in $(v_{2t+1}, u_{2t+2})$.
- Right end of that $1$-run ($p = u_{2t+1} - 1$): $(1, 0)$ maps to $(1, 2, 2)$, matching $3(u_{2t+1} - 1) + 2 = u_{2t+2}$.
- Interior of a $0$-run ($u_{2t+1} \le p < v_{2t+1}$): $(0, 0)$ maps to $(2, 2, 2)$, lying in $[u_{2t+2}, v_{2t+2}]$.
- Right end of a $0$-run ($p = v_{2t+1}$): $(0, 1)$ maps to $(2, 1, 1)$, matching $3 v_{2t+1} + 1 = v_{2t+2}$.
- Interior of a $1$-run before a $2$-run ($v_{2t+1} < p < u_{2t+2} - 1$): $(1, 1)$ maps to $(1, 1, 1)$, lying in $(v_{2t+2}, u_{2t+3})$.
- Right end of that $1$-run ($p = u_{2t+2} - 1$): $(1, 2)$ maps to $(1, 1, 0)$, matching $3(u_{2t+2} - 1) + 3 = u_{2t+3}$.

Hence ($\dagger$) holds for all $n \ge 1$, and therefore
$$b(m) + b(m+1) + b(m+2) = 4m + r(m) \qquad \forall m \ge 1.$$

### Step 4: Equality $a(n) = b(n)$

By Steps 2 and 3, the set of 3-consecutive-term sums of $b$ is precisely the complement $\mathbb{Z}_{\ge 1} \setminus \mathrm{Im}(b)$. We prove $a(n) = b(n)$ by strong induction on $n \ge 1$:
- Base case $n = 1$: $a(1) = 1 = b(1)$.
- Inductive step: assume $a(j) = b(j)$ for all $1 \le j \le n$. Since $b$ is strictly increasing with $b(1) = 1$, for every $m \ge n - 1$ (when $n \ge 2$) we have $b(m) + b(m+1) + b(m+2) > b(n+1)$ (and for $n = 1$, $b(m) + b(m+1) + b(m+2) \ge 6 > 2 = b(2)$). Thus for every integer $x \le b(n+1)$,
  $$x \in \{a(k) + a(k+1) + a(k+2) : 1 \le k \le n - 2\} \iff x \in \{b(m) + b(m+1) + b(m+2) : m \ge 1\} \iff x \notin \mathrm{Im}(b).$$
  Consequently, every integer in $(b(n), b(n+1))$ is forbidden, while $b(n+1)$ is not forbidden. By the greedy definition of $a$, $a(n+1) = b(n+1)$.

### Step 5: Deduction of Conjectures 1, 2, and 3

Since $a(n) = b(n)$ and $d(n) = d_0(n) \in \{0, 1\}$ for all $n \ge 1$:
- **Conjecture 1** holds immediately since $d(n) \ge 0$.
- **Conjecture 2:** For $k = 1$, $S(1) = 1, E(1) = 3$, $d(1..3) = (0,0,0)$, and $d(4) = 1$. For $k \ge 2$ (let $t = k - 2 \ge 0$), we have $S(k) = u_{2t+2} = 3 u_{2t+1} - 1$ and $E(k) = 3 v_{2t+1} + 3$:
  - At $m = u_{2t+1} - 1$, $r(m) = 1$ gives $(d(S(k)-1), d(S(k)), d(S(k)+1)) = (1, 0, 0)$.
  - For $m \in [u_{2t+1}, v_{2t+1}]$ ($3 \cdot 9^t$ values), $r(m) = 0$ gives $9^{t+1} = 9^{k-1}$ zeros covering $[S(k)+2, E(k)]$.
  - At $m = v_{2t+1} + 1$, $r(m) = 1$ gives $d(E(k)+1) = 1$.
  Thus $[S(k), E(k)]$ is a maximal block of zeros of length $9^{k-1} + 2 = L(k)$, and the gap $[E(k-1)+1, S(k)-1]$ has length $G(k) = 6 \cdot 9^{k-2} - 2$.
- **Conjecture 3:** For $k \ge 2$ ($t = k - 2$), the gap $[E(k-1)+1, S(k)-1]$ is covered by:
  1. $m \in [v_{2t-1}+1, u_{2t}-1]$ (empty when $t = 0$; $A_k = (9^t - 1)/4$ values with $r(m) = 1$), contributing $X^{A_k}$;
  2. $m \in [u_{2t}, v_{2t}]$ ($B_k = 9^t$ values with $r(m) = 2$), contributing $Y^{B_k}$;
  3. $m \in [v_{2t}+1, u_{2t+1}-2]$ (empty when $t = 0$; $C_k = 3(9^t - 1)/4$ values with $r(m) = 1$), contributing $X^{C_k}$;
  4. the first entry of $m = u_{2t+1} - 1$ ($r(m) = 1$), contributing the trailing $(1)$ at $n = S(k) - 1$.
  The total sum of $d(n)$ over the $k$-th gap is $A_k + 2 B_k + C_k + 1 = 3 \cdot 9^{k-2}$.

All three conjectures are formally verified in Lean 4 in [`lean/ConjectureLab/OeisA394576.lean`](../../lean/ConjectureLab/OeisA394576.lean) (`conjecture_1`, `conjecture_2`, `conjecture_3`).
