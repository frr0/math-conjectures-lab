# OEIS A382814 — Peter Kagey's 2025 "Fibonachos" Conjectures

- **Source:** [OEIS A382814](https://oeis.org/A382814) (`COMMENTS` section, Peter Kagey, Apr 05 2025)
- **Status:** Proved
- **Verification:** ✅

## Exact Statement

Let $F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n$ be the Fibonacci numbers ([OEIS A000045](https://oeis.org/A000045)).

In the **Fibonachos** game starting with $n \ge 1$ nachos, two players alternate turns starting with Player 1. A phase begins at Fibonacci index $i = 1$; on each turn, if fewer than $F_i$ nachos remain, the index resets to $i = 1$. The active player then takes $F_i$ nachos, the index increments to $i + 1$, and the turn passes to the other player. This repeats until $0$ nachos remain. OEIS A382814 defines $a(n)$ to be the total number of nachos taken by Player 1.

In the `COMMENTS` section of OEIS A382814, Peter Kagey stated two conjectures:

1. **Equality conjecture:**
   > Conjecture: $a(n) = n/2$ if and only if $n \in \{2, 8, 10, 32\}$.

   Equivalently, for all $n \ge 1$, $2a(n) = n \iff n \in \{2, 8, 10, 32\}$.

2. **Sign / majority conjecture:**
   > Conjecture: For $n > 32$, $a(n) > n/2$ if and only if $F(m) - 1 \le n \le F(m+1) - 2$ for some odd integer $m$, where $F(n) = \operatorname{A000045}(n)$.

   Equivalently, for all $n > 32$, $2a(n) > n \iff \exists m \in \mathbb{N},\; \operatorname{Odd}(m) \land F_m - 1 \le n \le F_{m+1} - 2$.

## Literature Check

Checked on **2026-12-14** against the venues in `docs/prior-art-venues.md`:

- **OEIS A382814 entry (`https://oeis.org/A382814`, fetched directly):** Both conjectures appear in `COMMENTS` as open conjectures with no proof, counterexample, or closing note. *(Note: `/A382814/history` and `/search` are disallowed by `oeis.org/robots.txt` for autonomous fetching, so edit history and OEIS internal search were not fetched directly.)*
- **Related OEIS entry [A280521](https://oeis.org/A280521) (fetched directly):** Tracks the number of phases in the Fibonachos game; mentions neither A382814 nor Kagey's conjectures.
- **arXiv, zbMATH Open, MathOverflow, Math StackExchange, SeqFan, and web search:**
  - Queries `"A382814" site:arxiv.org OR site:zbmath.org OR site:mathoverflow.net OR site:math.stackexchange.com`, `"A382814" OEIS OR arxiv OR zbmath OR mathoverflow OR math.stackexchange OR seqfan`, `"Peter Kagey" "A382814" OR "Fibonachos"`, and `"Winter Fruits: New Problems from OEIS" "A382814" OR "Fibonachos"` returned only the OEIS A382814 and A280521 entries. No published proof or answer settling either conjecture was found.

## Computational Exploration

- `explore.py` simulates the exact OEIS Mathematica definition up to $n = 20{,}000$, matches the published OEIS prefix, verifies the phase recurrence for $D(n) = 2a(n) - n$ for all $1 \le n \le 20{,}000$, confirms the equality set $\{2, 8, 10, 32\}$ and zero mismatches for the sign conjecture, and tabulates $\min/\max D(r)$ for $r < F_m$ confirming $|D(r)| \le F_{m-2} - 2$ for all $m \ge 8$.
- `verify.py` deterministically checks the published prefix, the inductive base cases $m \in \{8, 9\}$, the equality set on $1 \le n \le 32$, and both conjectures up to $n = 5{,}000$.

## Proof

Define the first-player advantage $D(n) = 2a(n) - n \in \mathbb{Z}$ for $n \ge 0$ (with $a(0) = 0, D(0) = 0$). Then $a(n) = n/2 \iff D(n) = 0$ and $a(n) > n/2 \iff D(n) > 0$.

### 1. Phase decomposition and exact recurrence

Since $\sum_{i=1}^{k} F_i = F_{k+2} - 1$ for every $k \ge 0$, the intervals
$$I_m = [F_m - 1,\, F_{m+1} - 2] \qquad (m \ge 3)$$
are pairwise disjoint and partition $\mathbb{Z}_{\ge 1}$. Let $n \in I_m$ ($m \ge 3$), and set $k = m - 2 \ge 1$ and $r = n - (F_m - 1)$. Then
$$0 \le r \le (F_{m+1} - 2) - (F_m - 1) = F_{m-1} - 1 = F_{k+1} - 1 < F_{k+1}.$$

During the first phase starting from $n$ nachos:
- For each turn $i = 1, 2, \dots, k$, the remaining count before turn $i$ is $n - (F_{i+1} - 1) \ge (F_{k+2} - 1) - (F_{i+1} - 1) \ge F_i$, so no reset occurs during the first $k$ turns.
- After $k$ turns, exactly $r$ nachos remain. If $r = 0$, the game ends. If $r > 0$, then $r < F_{k+1}$, so on turn $k+1$ the Fibonacci index immediately resets to $i = 1$, and the remaining $r$ nachos are played as a fresh Fibonachos game starting with Player 1 if $k$ is even and with Player 2 if $k$ is odd.

In the first phase, Player 1 minus Player 2 is the alternating sum
$$A(k) = \sum_{i=1}^{k} (-1)^{i-1} F_i = (-1)^{k-1} F_{k-1} + 1 \qquad (k \ge 1),$$
verified immediately by induction on $k$: $A(1) = 1 = F_0 + 1$, and
$$A(k+1) = A(k) + (-1)^k F_{k+1} = (-1)^k (F_{k+1} - F_{k-1}) + 1 = (-1)^k F_k + 1.$$
Since swapping Player 1 and Player 2 negates the advantage on the remaining $r$ nachos (the two players' totals sum to $r$), we obtain the exact recurrence for every $m \ge 3$ and $n = (F_m - 1) + r \in I_m$ ($0 \le r < F_{m-1}$):
$$D(n) = (-1)^{m-3} F_{m-3} + 1 + (-1)^{m-2} D(r). \tag{$\star$}$$

### 2. Inductive bound on $|D(n)|$

**Lemma.** For every $m \ge 8$ and every $0 \le n < F_m$,
$$|D(n)| \le F_{m-2} - 2.$$

*Proof by strong induction on $m \ge 8$.*
- **Base cases $m = 8$ and $m = 9$:** Direct evaluation shows $\max_{0 \le n < 21} |D(n)| = 5 \le 6 = F_6 - 2$ and $\max_{0 \le n < 34} |D(n)| = 9 \le 11 = F_7 - 2$.
- **Inductive step:** Let $m \ge 10$ and assume the bound holds for all $8 \le j < m$. Take $0 \le n < F_m$:
  1. If $n < F_{m-1}$, then by the inductive hypothesis for $m - 1$,
     $$|D(n)| \le F_{m-3} - 2 \le F_{m-2} - 2.$$
  2. If $F_{m-1} - 1 \le n \le F_m - 2$, then $n \in I_{m-1}$, so $n = (F_{m-1} - 1) + r$ with $0 \le r < F_{m-2}$. Since $m - 2 \ge 8$, the inductive hypothesis for $m - 2$ gives $|D(r)| \le F_{m-4} - 2$. By $(\star)$,
     $$|D(n)| \le F_{m-4} + 1 + |D(r)| \le 2 F_{m-4} - 1.$$
     Since $F_{m-2} = F_{m-3} + F_{m-4} = 2 F_{m-4} + F_{m-5}$ and $F_{m-5} \ge F_5 = 5 \ge 1$, we have
     $$2 F_{m-4} - 1 \le 2 F_{m-4} + F_{m-5} - 2 = F_{m-2} - 2.$$
  3. If $n = F_m - 1$, then $n \in I_m$ with $r = 0$, so $(\star)$ gives $|D(n)| = |(-1)^{m-3} F_{m-3} + 1| \le F_{m-3} + 1$. Since $F_{m-2} - F_{m-3} = F_{m-4} \ge F_6 = 8 \ge 3$, we have $F_{m-3} + 1 \le F_{m-2} - 2$. $\square$

### 3. Proof of both conjectures

Let $n > 32 = F_9 - 2$. Then $n \in I_m$ for a unique integer $m \ge 9$, and $n = (F_m - 1) + r$ with $0 \le r < F_{m-1}$. Since $m - 1 \ge 8$, the Lemma gives $|D(r)| \le F_{m-3} - 2$. Plugging this into $(\star)$:
- If $m$ is **odd**, then
  $$D(n) = F_{m-3} + 1 - D(r) \ge F_{m-3} + 1 - (F_{m-3} - 2) = 3 > 0.$$
- If $m$ is **even**, then
  $$D(n) = -F_{m-3} + 1 + D(r) \le -F_{m-3} + 1 + (F_{m-3} - 2) = -1 < 0.$$

This immediately settles both conjectures:
1. **Sign / majority conjecture:** For $n > 32$, $n$ lies in a unique interval $I_m$ (with $m \ge 9$, as $F_{j+1} - 2 \le 32$ for all $j \le 8$), and $D(n) > 0 \iff m$ is odd. Hence $a(n) > n/2$ iff $F_m - 1 \le n \le F_{m+1} - 2$ for some odd $m$.
2. **Equality conjecture:** For every $n > 32$, $D(n) \ne 0$, so $a(n) \ne n/2$. Direct computation for $1 \le n \le 32$ shows $D(n) = 0 \iff n \in \{2, 8, 10, 32\}$. $\blacksquare$

## Formal Verification

Formalized in Lean 4 in [OeisA382814.lean](../../lean/ConjectureLab/OeisA382814.lean) (main theorems `ConjectureLab.OeisA382814.kagey_equality_conjecture` and `ConjectureLab.OeisA382814.kagey_sign_conjecture`) and [Proof.lean](../../lean/ConjectureLab/OeisA382814/Proof.lean), verified with zero `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
