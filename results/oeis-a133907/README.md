# OEIS A133907 (T. Ordowski, 2018): the least prime with binomial(n+p, p) ≡ 1 (mod p) is the least prime with Σ k^(p−1) ≡ n (mod p)

- **Source:** Thomas Ordowski, comment of Jul 29 2018 in [OEIS A133907](https://oeis.org/A133907); see also [OEIS A317358](https://oeis.org/A317358).
- **Status:** Proved (full resolution).
- **Verification:** ✅ Lean 4 module `lean/ConjectureLab/OeisA133907.lean`, theorem `conjecture`. Definitions are in `OeisA133907/Defs.lean` and the proof in `OeisA133907/Proof.lean`. There is also a finite check, `verify.py` ($n \le 300$).

## Exact Statement

A133907 (offset 1) is defined by
$a(n) = \min\{p \text{ prime} : \binom{n+p}{p} \bmod p = 1\}$.
The OEIS comment reads:

> Conjecture: a(n) is the smallest prime p such that Sum_{k=1..n} k^(p-1) == n (mod p). Thus a(n) >= A317358(n).

A317358 is defined by $A317358(n) = \min\{k > 1 : \sum_{j=1}^{n} j^{k-1} \equiv n \pmod k\}$.

**Theorem.** For every $n \ge 1$:
1. $a(n) = b(n)$, where $b(n) = \min\{p \text{ prime} : \sum_{k=1}^{n} k^{p-1} \equiv n \pmod p\}$;
2. $A317358(n) \le a(n)$.

In Lean, all three minima are `sInf` of the defining set of naturals. Each set is nonempty for $n \ge 1$: every prime $p > n$ belongs to all three. So `sInf` is the true minimum.

## Literature Check

- The OEIS entry still states the claim as a "Conjecture". It gives no proof and no reference to one.
- The comment "Also the least prime number p such that p divides floor(n/p) or p > n" in the same entry is the key reduction used below.
- The argument is elementary. Someone may have noticed it before, but we found no record of a written proof.

## Computational Exploration

- `explore.py` checks the residue formulas $\binom{n+p}{p} \equiv \lfloor n/p\rfloor + 1$ and $\sum_{k\le n} k^{p-1} \equiv n - \lfloor n/p\rfloor \pmod p$ for $p \le 13$ and $n < 60$.
- `verify.py` computes $a$, $b$ and A317358 directly from the definitions for $n \le 300$. It also matches the 31 OEIS data terms.

## Proof

Fix a prime $p$ and write $q = \lfloor n/p \rfloor$.

1. **Lucas.** Write $n + p = (q+1)p + (n \bmod p)$. Lucas's theorem gives
   $\binom{n+p}{p} \equiv \binom{n \bmod p}{0}\binom{q+1}{1} = q + 1 \pmod p$.
   So $\binom{n+p}{p} \bmod p = 1 \iff p \mid q$.
2. **Fermat.** For $1 \le k \le n$, $k^{p-1} \equiv 0$ if $p \mid k$ and $\equiv 1$ otherwise. Exactly $q$ of the numbers $1, \dots, n$ are multiples of $p$. So
   $\sum_{k=1}^{n} k^{p-1} \equiv n - q \pmod p$.
   Therefore the sum is $\equiv n \pmod p \iff p \mid q$. (Lean proves $\sum + q \equiv n$ by induction on $n$.)
3. **Equal sets.** By steps 1–2, a prime satisfies the binomial condition exactly when it satisfies the power-sum condition. The two defining sets are equal, so $a(n) = b(n)$. This holds for every $n$.
4. **Consequence.** Let $n \ge 1$. Any prime $p > n$ has $q = 0$, so the set defining $b(n)$ is nonempty and $b(n)$ belongs to it. A prime is $> 1$, so $b(n)$ also lies in the set defining A317358. Hence $A317358(n) \le b(n) = a(n)$.

## Adversarial Review

- **Statement audit.** Before the proof was written, an independent reviewer checked the Lean statement against the OEIS text. It checked binders, the `%` encoding of the congruences, the summation range, natural subtraction in $p-1$, `sInf ∅ = 0` and the offset. It found no issues and matched the definitions to the OEIS data numerically. The statement was then approved and frozen.
- **Proof audit.** A second, fresh reviewer audited the final proof and seal.
- **Hypotheses.** The only hypothesis is $n \ge 1$, which is the sequence offset. Part 1 holds even without it. Nothing used in the proof appears as a hypothesis.
- **Axioms.** The axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`.
