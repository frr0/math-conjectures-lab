# OEIS A398180 — Mats Granvik's Triangle Conjectures

- **Source:** [OEIS A398180](https://oeis.org/A398180) (`COMMENTS` section, Mats Granvik, Aug 29 2026)
- **Status:** Proved (with one formal-definition caveat: see the A125062 note below)
- **Verification:** 🟡

## Exact Statement

For $n \ge 1$ and $k \ge 1$, define the triangle $T(n,k)$ of [OEIS A398180](https://oeis.org/A398180) by

$$T(n,1) = 1, \qquad T(n,k) = (n-1)\sum_{i=1}^{n-1} T(n-i,\,k-1) \quad (k \ge 2),$$

with the convention $T(n,k) = 0$ when $k > n$ (and $T(0,k)=0$). The entry lists the following five conjectures in its `COMMENTS` field:

> Conjectures: A000142 = diagonal, A125062 = one step below the diagonal, A000290 = second column, A193657(n) = row sums of row n, A000255(n) = Sum_{k=1 .. n + 3} T(n + 3, k) * (-1)^(n + k).

Explicitly, with the offset-0 sequences

- [A000290](https://oeis.org/A000290): $a(n) = n^2$,
- [A000142](https://oeis.org/A000142): $a(n) = n!$,
- [A125062](https://oeis.org/A125062): $1, 1, 4, 15, 68, 370, \dots$, named "Number of increasing trees with hills of height 1",
- [A193657](https://oeis.org/A193657): $1, 2, 7, 31, 165, 1031, \dots$, named "First difference of A002627", with [A002627](https://oeis.org/A002627) $0, 1, 3, 10, 41, 206, \dots$ named "$a(n) = n\,a(n-1) + 1$, $a(0) = 0$",
- [A000255](https://oeis.org/A000255): $1, 1, 3, 11, 53, 309, \dots$,

the five claims are, for all $n \ge 1$ (and $n \ge 0$ for the last one):

1. **Second column:** $T(n,2) = (n-1)^2 = \operatorname{A000290}(n-1)$.
2. **Diagonal:** $T(n,n) = (n-1)! = \operatorname{A000142}(n-1)$.
3. **Subdiagonal:** $T(n+1,n) = \operatorname{A125062}(n)$.
4. **Row sums:** $\sum_{k=1}^{n} T(n,k) = \operatorname{A193657}(n-1)$.
5. **Alternating sum:** $\sum_{k=1}^{n+3} (-1)^{n+k} T(n+3,k) = \operatorname{A000255}(n)$.

How the sequences are represented in the formalization:

- **A002627** (`NAME`): $c(0)=0$ and $c(n)=n\,c(n-1)+1$ for $n \ge 1$.
- **A193657** (`NAME`): the first difference of A002627, $a(n) = c(n+1)-c(n)$. Its OEIS `FORMULA` recurrence $a(0)=1$, $a(1)=2$, $a(n)=(n+2)a(n-1)-(n-1)a(n-2)$ ($n\ge2$) is then **proved** from the name (Lemma in Section 4 below).
- **A000255** (`NAME`): $a(0)=a(1)=1$, and for $n \ge 2$,
  $$a(n) = n\,a(n-1) + (n-1)\,a(n-2).$$
- **A125062** (`FORMULA`, Vaclav Kotesovec): $a(0)=1,a(1)=1,a(2)=4,a(3)=15$, and for $n \ge 4$,
  $$a(n) = 2(n-1)a(n-1) - (n^2-4n+5)a(n-2) - (n-3)(n-2)a(n-3).$$
  **Caveat (why the verification is 🟡).** The OEIS entry describes A125062 only by the combinatorial name "Number of increasing trees with hills of height 1" and gives no formal definition of that class in the entry. The formalization therefore takes the recurrence recorded in the `FORMULA` section as its definition of A125062. The equivalence between this recurrence and the combinatorial name is not formalized in Lean; Conjecture 3 is proved for this recurrence-defined sequence. (The recurrence is the one stated by the OEIS entry and its published terms match.)

The `verify.py` script checks the published prefixes of A125062, A193657 and A000255 against these recurrences as well as the five conjectures.

## Literature Check

Checked on **2026-12-20** against the venues in `docs/prior-art-venues.md`:

- **OEIS A398180 entry** (`https://oeis.org/A398180`, fetched directly via the JSON API): the five statements appear in `COMMENTS` as open "Conjectures:" with no proof, counterexample, or closing note. The entry was created on Aug 29 2026 and the statement is still listed as conjectural.
- **OEIS full-text search** for `"A398180"`: the only hit is OEIS A398180 itself.
- **arXiv API** search for `A398180`: zero entries.
- **The five related OEIS entries** ([A000142](https://oeis.org/A000142), [A000290](https://oeis.org/A000290), [A125062](https://oeis.org/A125062), [A193657](https://oeis.org/A193657), [A000255](https://oeis.org/A000255)) were fetched directly to obtain the recurrences and definitions used below; none mentions A398180 or these conjectures.

No prior proof or counterexample was found. (The OEIS `/history` page is disallowed by `oeis.org/robots.txt` for automated fetching and was not retrieved.)

## Computational Exploration

- `explore.py` rebuilds the triangle from the recurrence up to $n = 120$, matches the published OEIS data for rows $1$–$10$, checks all five conjectures, and checks the exact structural recurrences used in the proofs.
- `verify.py` deterministically checks (in under a second) the published prefixes of A125062, A193657 and A000255 against their OEIS recurrences and closed forms, confirms all five conjectures for rows $1$–$200$, and verifies the structural recurrences below up to $n = 200$.

## Proof

Throughout, write $T(n,k) = 0$ for $k > n$ and $T(0,k) = 0$. Two elementary observations are used repeatedly:

- **Support:** $T(n,k) = 0$ whenever $k > n$. By induction on $k$: for $k=1$ this follows from $T(0,1)=0$ and $T(n,1)=1$ for $n \ge 1$; for $k=2$ from $T(n,2)=(n-1)\sum_{i=1}^{n-1}T(n-i,1)$ which vanishes for $n \le 1$; and for $k \ge 3$ with $n < k$, every term $T(n-i,k-1)$ in the defining sum has $n-i \le n-1 < k-1$, so it vanishes by induction.
- **Truncation:** if $f(j)=0$ for all $1 \le j < m$, then $\sum_{j=1}^{m} f(j) = f(m)$.

### 1. Second column

By definition,
$$T(n,2) = (n-1)\sum_{i=1}^{n-1} T(n-i,1) = (n-1)\sum_{i=1}^{n-1} 1 = (n-1)^2.$$

### 2. Diagonal

For $n \ge 2$, changing variables $j = n-i$ in the defining recurrence gives
$$T(n,n) = (n-1)\sum_{j=1}^{n-1} T(j,n-1) = (n-1)\,T(n-1,n-1),$$
because $T(j,n-1)=0$ for $j < n-1$ by support. With $T(1,1)=1$, induction gives $T(n,n) = (n-1)!$.

### 3. Subdiagonal

For $n \ge 2$,
$$T(n+1,n) = n\sum_{j=1}^{n} T(j,n-1) = n\bigl(T(n-1,n-1) + T(n,n-1)\bigr) = n\,T(n,n-1) + n\,(n-2)!,$$
using support (only $j = n-1$ and $j = n$ contribute) and $T(n-1,n-1) = (n-2)!$.

Let $B(n) = T(n+1,n)$ for $n \ge 1$, so
$$B(n) = n\,B(n-1) + n\,(n-2)! \qquad (n \ge 2). \tag{2}$$
Let $a(n) = \operatorname{A125062}(n)$, so $a(0)=1,a(1)=1,a(2)=4,a(3)=15$ and the third-order recurrence
$$a(n) = 2(n-1)a(n-1) - (n^2-4n+5)a(n-2) - (n-3)(n-2)a(n-3) \qquad (n \ge 4). \tag{3}$$

**Lemma.** For all $n \ge 4$, $\;a(n) = n\,a(n-1) + n\,(n-2)!$.

*Proof by strong induction on $n$.*

- $n=4$: by (3), $a(4) = 2\cdot3\cdot15 - 5\cdot4 - 1\cdot2\cdot1 = 90-20-2 = 68$, while $4\cdot a(3)+4\cdot2! = 60+8 = 68$.
- $n=5$: by (3), $a(5) = 2\cdot4\cdot68 - 10\cdot15 - 2\cdot3\cdot4 = 544-150-24 = 370$, while $5\cdot68+5\cdot3! = 340+30 = 370$.

Now let $n \ge 6$ and assume the claim for $n-1$ and $n-2$:
$$a(n-1)=(n-1)a(n-2)+(n-1)(n-3)!,\qquad
a(n-2)=(n-2)a(n-3)+(n-2)(n-4)!.$$
Substituting these two expressions into (3) gives
$$
\begin{aligned}
a(n) &= 2(n-1)\bigl[(n-1)a(n-2)+(n-1)(n-3)!\bigr] - (n^2-4n+5)a(n-2) - (n-3)(n-2)a(n-3)\\
&= (n^2-3)\,a(n-2) + 2(n-1)^2(n-3)! - (n-3)(n-2)a(n-3)\\
&= (n^2-3)\bigl[(n-2)a(n-3)+(n-2)(n-4)!\bigr] + 2(n-1)^2(n-3)! - (n-3)(n-2)a(n-3)\\
&= n(n-1)(n-2)\,a(n-3) + (n^2-3)(n-2)(n-4)! + 2(n-1)^2(n-3)!,
\end{aligned}
$$
where the coefficient of $a(n-3)$ is $(n-2)\bigl[(n^2-3)-(n-3)\bigr] = (n-2)(n^2-n) = n(n-1)(n-2)$.

On the other hand, using the induction hypotheses for $a(n-1)$ and $a(n-2)$,
$$
\begin{aligned}
n\,a(n-1) + n\,(n-2)!
&= n(n-1)\,a(n-2) + n(n-1)(n-3)! + n\,(n-2)!\\
&= n(n-1)(n-2)\,a(n-3) + n(n-1)(n-2)(n-4)! + n(n-1)(n-3)! + n\,(n-2)!.
\end{aligned}
$$
The coefficients of $a(n-3)$ agree. For the factorial parts, write $(n-3)!=(n-3)(n-4)!$ and $(n-2)!=(n-2)(n-3)(n-4)!$; both become $(n-4)!$ times
$$
\begin{aligned}
\text{LHS: } & (n^2-3)(n-2) + 2(n-1)^2(n-3) \\
&= (n^3-2n^2-3n+6) + (2n^3-10n^2+14n-6) = 3n^3-12n^2+11n,\\
\text{RHS: } & n\Bigl[(n-1)(n-2)+(n-1)(n-3)+(n-2)(n-3)\Bigr] \\
&= n\bigl[(n^2-3n+2)+(n^2-4n+3)+(n^2-5n+6)\bigr] = n(3n^2-12n+11) = 3n^3-12n^2+11n.
\end{aligned}
$$
Hence $a(n) = n\,a(n-1)+n\,(n-2)!$, completing the induction. $\square$

Now $B(1)=T(2,1)=1=a(1)$, $B(2)=T(3,2)=4=a(2)$, $B(3)=T(4,3)=15=a(3)$, and both $B$ and $a$ satisfy the first-order recurrence (2) for $n \ge 4$ (for $B$ this is (2); for $a$ this is the Lemma). Hence $T(n+1,n)=a(n)$ for all $n \ge 1$, where $a$ is the sequence defined by the A125062 recurrence; see the A125062 caveat above about the combinatorial name.

### 4. Row sums

Let $R(n) = \sum_{k=1}^{n} T(n,k)$ be the $n$-th row sum, and $Q(n)=\sum_{m=1}^{n} R(m)$ (with $Q(0)=0$). For $n \ge 1$,
$$
\begin{aligned}
R(n) &= 1 + \sum_{k=2}^{n} (n-1)\sum_{i=1}^{n-1} T(n-i,k-1)
= 1 + (n-1)\sum_{m=1}^{n-1}\sum_{j=1}^{n} T(m,j)\\
&= 1 + (n-1)\sum_{m=1}^{n-1} R(m) = 1 + (n-1)\,Q(n-1),
\end{aligned}
$$
where $m=n-i$, $j=k-1$, and the inner sum truncates at $j=m$ because $T(m,j)=0$ for $j>m$. In particular $R(n+1) = 1+n\,Q(n)$ for $n \ge 0$, so
$$Q(n+1) = Q(n) + R(n+1) = 1 + (n+1)\,Q(n). \tag{4}$$

**Lemma.** For $m \ge 3$, $\;R(m) = (m+1)R(m-1) - (m-2)R(m-2)$.

*Proof.* Using $R(k)=1+(k-1)Q(k-1)$ and (4) with $n=m-2$ (i.e. $Q(m-1)=1+(m-1)Q(m-2)$),
$$R(m) = 1+(m-1)\bigl(1+(m-1)Q(m-2)\bigr) = m+(m-1)^2Q(m-2).$$
With $R(m-1)=1+(m-2)Q(m-2)$,
$$
\begin{aligned}
(m+1)R(m-1) - R(m)
&= (m+1)+(m+1)(m-2)Q(m-2) - m - (m-1)^2Q(m-2)\\
&= 1 + \bigl[(m+1)(m-2)-(m-1)^2\bigr]Q(m-2)\\
&= 1 + (m-3)Q(m-2).
\end{aligned}
$$
Since $Q(m-2)=1+(m-2)Q(m-3)$ and $R(m-2)=1+(m-3)Q(m-3)$,
$$1+(m-3)Q(m-2) = 1+(m-3)+(m-3)(m-2)Q(m-3) = (m-2)\bigl(1+(m-3)Q(m-3)\bigr) = (m-2)R(m-2).$$
Hence $(m+1)R(m-1)-R(m)=(m-2)R(m-2)$, which is the lemma. $\square$

Set $R(n+1)=a(n)$ for $n\ge0$. Then $a(0)=R(1)=1$, $a(1)=R(2)=1+1=2$, and for $n \ge 2$ the lemma with $m=n+1 \ge 3$ gives
$$a(n) = (n+2)R(n) - (n-1)R(n-1) = (n+2)a(n-1)-(n-1)a(n-2). \tag{6}$$

Now let $c(n)=\operatorname{A002627}(n)$, so $c(0)=0$ and $c(n+1)=(n+1)c(n)+1$, and let $d(n)=c(n+1)-c(n)=\operatorname{A193657}(n)$ by definition (first difference of A002627). Then
$$d(n) = (n+1)c(n)+1-c(n) = n\,c(n)+1. \tag{7}$$
In particular $d(0)=0\cdot0+1=1$ and $d(1)=1\cdot c(1)+1=1\cdot1+1=2$. For $m\ge0$, using $c(m+2)=(m+2)c(m+1)+1$ and $c(m+1)=(m+1)c(m)+1$:
$$
\begin{aligned}
d(m+2) &= (m+2)c(m+2)+1 = (m+2)\bigl[(m+2)c(m+1)+1\bigr]+1,\\
(m+4)d(m+1)-(m+1)d(m)
&= (m+4)\bigl[(m+1)c(m+1)+1\bigr] - (m+1)\bigl[m\,c(m)+1\bigr]\\
&= (m+4)(m+1)c(m+1) - m(m+1)c(m) + 3.
\end{aligned}
$$
Substituting $c(m+1)=(m+1)c(m)+1$ in both expressions:
$$
d(m+2) = (m+1)(m+2)^2 c(m) + m^2+5m+7,
$$
and
$$
(m+4)d(m+1)-(m+1)d(m)
= (m+1)\bigl[(m+4)(m+1)-m\bigr]c(m)+(m+4)(m+1)+3
= (m+1)(m+2)^2 c(m) + m^2+5m+7.
$$
Hence $d(m+2)=(m+4)d(m+1)-(m+1)d(m)$ for all $m\ge0$, i.e. $d(n)=(n+2)d(n-1)-(n-1)d(n-2)$ for $n\ge2$. By (6) and induction, $a(n)=d(n)=\operatorname{A193657}(n)$ for all $n\ge0$, so $R(n)=\operatorname{A193657}(n-1)$ for all $n \ge 1$.

### 5. Alternating sum

Define $S(N) = \sum_{k=1}^{N} (-1)^k T(N,k)$ and $P(N) = \sum_{m=1}^{N} S(m)$ (with $P(0)=0$). For $N \ge 2$, using $T(N,1)=1$, the defining recurrence, $j=k-1$ and support,
$$
\begin{aligned}
S(N) &= -1 + \sum_{k=2}^{N} (-1)^k (N-1)\sum_{m=1}^{N-1}T(m,k-1)\\
&= -1 + (N-1)\sum_{m=1}^{N-1}\sum_{j=1}^{N-1} (-1)^{j+1}T(m,j)\\
&= -1 - (N-1)\sum_{m=1}^{N-1} S(m)
= -1 - (N-1)\,P(N-1).
\end{aligned}
$$
Consequently, for $N \ge 2$,
$$P(N) = P(N-1) + S(N) = -1 - (N-2)\,P(N-1). \tag{5}$$

**Lemma.** For $N \ge 5$,
$$S(N) = -(N-3)\,S(N-1) + (N-4)\,S(N-2).$$

*Proof.* For $N \ge 5$, all indices below are at least $2$. Using $S(r)=-1-(r-1)P(r-1)$:
$$
\begin{aligned}
-(N-3)S(N-1)+(N-4)S(N-2)
&= (N-3)\bigl(1+(N-2)P(N-2)\bigr) - (N-4)\bigl(1+(N-3)P(N-3)\bigr)\\
&= 1 + (N-3)(N-2)P(N-2) - (N-4)(N-3)P(N-3).
\end{aligned}
$$
By (5), $P(N-2) = -1-(N-4)P(N-3)$; substituting,
$$
\begin{aligned}
-(N-3)S(N-1)+(N-4)S(N-2)
&= 1-(N-3)(N-2) - (N-3)(N-2)(N-4)P(N-3) - (N-4)(N-3)P(N-3)\\
&= 1-(N-3)(N-2) - (N-4)(N-3)(N-1)P(N-3).
\end{aligned}
$$
On the other hand, by (5), $P(N-1) = -1-(N-3)P(N-2) = -1+(N-3)+(N-3)(N-4)P(N-3) = N-4+(N-3)(N-4)P(N-3)$, so
$$S(N) = -1-(N-1)P(N-1) = -1-(N-1)(N-4) - (N-1)(N-3)(N-4)P(N-3).$$
The coefficients of $P(N-3)$ agree, and the constant terms agree because
$$1-(N-3)(N-2) = -N^2+5N-5 = -1-(N-1)(N-4).$$
Hence $S(N) = -(N-3)S(N-1)+(N-4)S(N-2)$. $\square$

Now set $B(N) = (-1)^{N-3} S(N)$ for $N \ge 3$. Multiplying the lemma by $(-1)^{N-3}$, and using $(-1)^{N-3} = -(-1)^{N-4} = (-1)^{N-5}$, gives
$$B(N) = (N-3)\,B(N-1) + (N-4)\,B(N-2) \qquad (N \ge 5).$$
The initial values are computed from the first rows of the triangle:
- $N=3$: $S(3) = -1+4-2 = 1$, so $B(3)=1$.
- $N=4$: $S(4) = -1+9-15+6 = -1$, so $B(4)=(-1)^1(-1)=1$.

Setting $b(n)=B(n+3)$ for $n \ge 0$, the recurrence becomes
$$b(n) = n\,b(n-1) + (n-1)\,b(n-2) \qquad (n \ge 2), \qquad b(0)=b(1)=1,$$
which is exactly the definition of OEIS A000255 in its `NAME`. Hence $b(n)=\operatorname{A000255}(n)$ for all $n \ge 0$, i.e.
$$\operatorname{A000255}(n) = (-1)^{n} S(n+3) = \sum_{k=1}^{n+3} (-1)^{n+k} T(n+3,k). \qquad \blacksquare$$

## Formal Verification

Formalized in Lean 4 in [OeisA398180.lean](../../lean/ConjectureLab/OeisA398180.lean) (main theorems `ConjectureLab.OeisA398180.a000142_diagonal`, `a125062_subdiagonal`, `a000290_second_column`, `a193657_row_sums`, `a000255_alternating_sum`) and [Proof.lean](../../lean/ConjectureLab/OeisA398180/Proof.lean), verified with zero `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

All five theorems compile against the definitions described above. Because `A125062` is represented by its OEIS `FORMULA` recurrence rather than a formalization of its combinatorial OEIS name (see the caveat in Exact Statement), the overall verification label is 🟡 (partial Lean alignment) rather than ✅: Conjectures 1, 2, 4 and 5 match their OEIS names directly, while Conjecture 3 is conditional on the A125062 representation. `A193657` is defined via its OEIS name "First difference of A002627", with `A002627` defined by its OEIS name.
