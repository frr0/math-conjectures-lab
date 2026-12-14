# OEIS A360635 — Stefano Spezia's 2023 Partition-Difference Conjecture

- **Source:** [OEIS A360635](https://oeis.org/A360635) (`COMMENTS` section, Stefano Spezia, Feb 14 2023)
- **Status:** Proved
- **Verification:** ✅

## Exact Statement

Let $p(k) = \operatorname{A000041}(k)$ be the integer partition function. OEIS A360635 is defined for $n \ge 0$ by:

> $a(n)$ is the smallest nonnegative integer that satisfies $p(a(n)+1) - p(a(n)) \ge n$, where $p$ is the partition function A000041.

In the `COMMENTS` section of OEIS A360635, Stefano Spezia (Feb 14 2023) conjectured:

> Conjecture: except for the values 2, 4 and 6, this sequence includes all the nonnegative integers.

Equivalently, for every $m \in \mathbb{N}$:
$$(\exists n \in \mathbb{N},\; a(n) = m) \iff m \notin \{2, 4, 6\}.$$

## Literature Check

Checked on **2026-12-14** against the venues in `docs/prior-art-venues.md`:

- **OEIS A360635 entry (`https://oeis.org/A360635`, fetched directly):** In `COMMENTS`, Spezia's conjecture is still listed as open (`Conjecture: except for the values 2, 4 and 6, this sequence includes all the nonnegative integers.`) with no proof or closing comment. *(Note: `/A360635/history` and `/search` are disallowed by `oeis.org/robots.txt` for autonomous fetching, so edit history and OEIS internal search were not fetched directly.)*
- **OEIS related entries & web search for `"A360635"`:** Fetched [A002865](https://oeis.org/A002865) ($p(n) - p(n-1)$, partitions without part $1$) and [A053445](https://oeis.org/A053445) (second differences $p(n+2) - 2p(n+1) + p(n)$, referencing L. Comtet, *Advanced Combinatorics*, Reidel, 1974, p. 115, #3 for the combinatorial interpretation of second differences as partitions with all parts $> 1$ whose largest part occurs more than once). Web searches for `"A360635"` and `"Stefano Spezia" "p(a(n)+1) - p(a(n))"` returned only the OEIS A360635 entry itself; neither A002865 nor A053445 references A360635 or states/proves Spezia's missing-value characterization.
- **arXiv, zbMATH Open, MathOverflow / Math StackExchange, SeqFan (via web search):**
  - Query `"A360635" site:arxiv.org OR site:zbmath.org OR site:mathoverflow.net OR site:math.stackexchange.com`: no papers, preprints, or answers settling A360635 (the only arXiv paper linked from A360635 is Koutschan–Uncu–Wong, arXiv:2302.04067, on unimodality of Gaussian polynomials, which does not address A360635's image).
  - Query `"A360635" OEIS OR arxiv OR zbmath OR mathoverflow OR math.stackexchange OR seqfan`: returned only the OEIS A360635 entry.
  - Query `"p(k+1) - p(k)" "smallest nonnegative integer" OR "second differences of partition" site:mathoverflow.net OR site:math.stackexchange.com OR site:zbmath.org OR site:arxiv.org`: returned only general log-concavity / minimal-excludant results, nothing addressing A360635 or its missing values $\{2, 4, 6\}$.

## Computational Exploration

- `explore.py` computes $p(k)$ via Euler's pentagonal recurrence up to $k = 200$, checks $\Delta(k) = p(k+1) - p(k)$, confirms the exact missing set $\{2, 4, 6\}$, and verifies strict monotonicity $\Delta(k) > \Delta(k-1)$ for all $7 \le k \le 200$.
- `verify.py` deterministically verifies the initial terms of A360635 (`0, 1, 3, 5, 5, 7, 7, 7, 8, ...`), $\Delta(0..7) = (0, 1, 1, 2, 2, 4, 4, 7)$, and strict monotonicity for $7 \le k \le 100$.

## Proof

Let $\Delta(k) = p(k+1) - p(k)$ for $k \ge 0$.

1. **Combinatorial interpretation of $\Delta(k)$.**
   Adding a part $1$ gives a bijection between partitions of $k$ and partitions of $k+1$ that contain at least one part $1$. Therefore $\Delta(k) = p(k+1) - p(k) = |\mathcal{P}_{\ge 2}(k+1)|$, where $\mathcal{P}_{\ge 2}(n)$ denotes the set of partitions of $n$ with no part equal to $1$ (every part $\ge 2$).

2. **Monotonicity ($\Delta(k) \le \Delta(k+1)$ for all $k \ge 0$).**
   For every $n \ge 1$, define a map $f : \mathcal{P}_{\ge 2}(n) \to \mathcal{P}_{\ge 2}(n+1)$ by replacing one occurrence of the largest part $M = \max(\pi)$ with $M + 1$.
   - Since $M \ge 2$, we have $M + 1 \ge 3 > 1$, so $f(\pi) \in \mathcal{P}_{\ge 2}(n+1)$.
   - In $f(\pi)$, the part $M + 1$ is strictly larger than all remaining parts (which are $\le M$), so $M + 1$ is the **unique** largest part of $f(\pi)$ and occurs with multiplicity **exactly $1$**.
   - Hence $\pi$ is uniquely recovered from $f(\pi)$ by decrementing its unique largest part by $1$, so $f$ is injective.
   Applying this to $n = k + 1$ gives $\Delta(k) = |\mathcal{P}_{\ge 2}(k+1)| \le |\mathcal{P}_{\ge 2}(k+2)| = \Delta(k+1)$ for all $k \ge 0$.

3. **Strict monotonicity for $k \ge 6$ ($\Delta(k) < \Delta(k+1)$).**
   For $m = k + 2 \ge 8$, any partition in $\mathcal{P}_{\ge 2}(m)$ whose largest part occurs at least twice cannot lie in the image of $f$ (since every image of $f$ has its largest part occurring with multiplicity $1$). Such a partition always exists for $m \ge 8$:
   - If $m = 2j$ is even ($j \ge 4$), take $\{2, 2, \dots, 2\}$ ($j$ copies of $2$; largest part $2$ has multiplicity $j \ge 4 \ge 2$).
   - If $m = 2j + 1$ is odd ($j \ge 4$), take $\{3, 3, 3, \underbrace{2, \dots, 2}_{j-4}\}$ (sum $9 + 2(j-4) = 2j+1$; largest part $3$ has multiplicity $3 \ge 2$).
   Thus $f$ is injective but not surjective for all $k \ge 6$, so $\Delta(k) < \Delta(k+1)$ for all $k \ge 6$. In particular, $\Delta(k)$ is unbounded, so $a(n)$ is well-defined for all $n \ge 0$.

4. **Small values and conclusion.**
   Direct classification of $\mathcal{P}_{\ge 2}(n)$ for $1 \le n \le 7$ gives:
   $$\Delta(0)=0,\quad \Delta(1)=1,\quad \Delta(2)=1,\quad \Delta(3)=2,\quad \Delta(4)=2,\quad \Delta(5)=4,\quad \Delta(6)=4.$$
   - For $m \in \{2, 4, 6\}$, we have $\Delta(m-1) = \Delta(m)$. If $\Delta(m) \ge n$, then $\Delta(m-1) \ge n$, so the minimal $k$ with $\Delta(k) \ge n$ satisfies $a(n) \le m - 1 < m$. Hence $2, 4, 6$ never appear in $a$.
   - For $m = 0$, $a(0) = 0$ since $\Delta(0) = 0 \ge 0$.
   - For $m \in \{1, 3, 5\}$ and every $m \ge 7$, we have $\Delta(m-1) < \Delta(m)$. By monotonicity of $\Delta$, every $j < m$ satisfies $\Delta(j) \le \Delta(m-1) < \Delta(m)$, whereas $\Delta(m) \ge \Delta(m)$. Therefore $a(\Delta(m)) = m$.

Hence the image of $a$ is $\mathbb{N} \setminus \{2, 4, 6\}$. $\blacksquare$

## Formal Verification

Formalized in Lean 4 in [OeisA360635.lean](../../lean/ConjectureLab/OeisA360635.lean) (main theorem `ConjectureLab.OeisA360635.spezia_conjecture`) and [Proof.lean](../../lean/ConjectureLab/OeisA360635/Proof.lean), verified with zero `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
