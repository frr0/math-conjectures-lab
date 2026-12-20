# math-conjectures-lab

Personal research lab for automated & AI-assisted mathematical conjecture exploration, computational verification (Python), and formal proofs (**Lean 4**).

**Website:** https://frr0.github.io/math-conjectures-lab/ (rebuilt from `main` on every push).

## Catalogue

| # | Conjecture | Outcome | Verification | Directory |
| :--- | :--- | :--- | :---: | :--- |
| 1 | OEIS A100475 (loop question) | Disproved (no positive start ever loops) | 🟢 | [oeis-a100475](results/oeis-a100475/) |
| 2 | OEIS A189409 (`conjecture_1`: $\mathrm{primorial}(n)^2 + 1$ squarefree) | Disproved ($a(9) \equiv 0 \pmod{29^2}$) | ✅ | [oeis-a189409](results/oeis-a189409/) |
| 3 | OEIS A092243 (`conjecture1`: prime-gap tug-of-war $> 0$ for $n > 250{,}000$) | Proved ($a(261{,}150) = 1 > 0$) | 🟢 | [oeis-a092243](results/oeis-a092243/) |
| 4 | OEIS A108864 (last odd term with perfect deficiency $\le 10$) | Disproved ($m = 815{,}634{,}435$, $\mathrm{pd}(m) = 6$) | ✅ | [oeis-a108864](results/oeis-a108864/) |
| 5 | OEIS A046969 (`conjecture1`: $a(p)/12$ prime for $p > 3$, $2p-1$ prime) | Proved ($a(p) = 12(2p - 1)$) | 🟢 | [oeis-a046969](results/oeis-a046969/) |
| 6 | OEIS A189286 (`conjecture_3`: $a(n)/8$ odd $\iff n = 2^k$) | Proved ($v_2(a(n)) = 3$ iff $n = 2^k$, else $\ge 4$) | ✅ | [oeis-a189286](results/oeis-a189286/) |
| 7 | OEIS A238281 (`conjecture_2`: equal prime counts in adjacent intervals) | Disproved (counterexample at $n = 14, 286$) | 🟢 | [oeis-a238281](results/oeis-a238281/) |
| 8 | OEIS A001481 (Lowell 2022: two distinct sums of two squares never add to $2^k$ except $0+2^k$) | Proved (2-adic descent mod 4) | ✅ | [oeis-a001481](results/oeis-a001481/) |
| 9 | OEIS A004215 (Neumann 2020: #terms $< 2^n$ equals A023105$(n) - 2$) | Proved (shared recurrence $X(m+3) = 2^m + X(m+1)$) | 🟢 | [oeis-a004215](results/oeis-a004215/) |
| 10 | OEIS A001227 (Pol 2017: $a(n) = A067742(n) + 2\,A131576(n) = A082647(n) + A131576(n)$) | Proved (odd divisors split at $d^2 = 2n$) | ✅ | [oeis-a001227](results/oeis-a001227/) |
| 11 | OEIS A133907 (Ordowski 2018: least prime with $\binom{n+p}{p} \equiv 1$ = least prime with $\sum_{k\le n} k^{p-1} \equiv n \pmod p$) | Proved (Lucas + Fermat: both $\iff p \mid \lfloor n/p \rfloor$) | ✅ | [oeis-a133907](results/oeis-a133907/) |
| 12 | OEIS A360635 (Spezia 2023: image of $\min\{k : p(k+1)-p(k) \ge n\}$ is $\mathbb{N} \setminus \{2,4,6\}$) | Proved (injective max-part bump + repeated-max witness) | ✅ | [oeis-a360635](results/oeis-a360635/) |
| 13 | OEIS A394576 (Thanh 2026: Conjectures 1–3 on $a(n) \le \lfloor(4n-1)/3\rfloor$, stable blocks $[S(k), E(k)]$, and gap words $X^{A(k)} Y^{B(k)} X^{C(k)} (1)$) | Proved (exact 3-inflation of skipped residues mod 4) | ✅ | [oeis-a394576](results/oeis-a394576/) |
| 14 | OEIS A382814 (Kagey 2025: Fibonachos $a(n) = n/2 \iff n \in \{2,8,10,32\}$; for $n > 32$, $a(n) > n/2 \iff n \in [F_m-1, F_{m+1}-2]$ for odd $m$) | Proved (phase recurrence + inductive bound $|2a(n)-n| \le F_{m-2}-2$) | ✅ | [oeis-a382814](results/oeis-a382814/) |
| 15 | OEIS A398180 (Granvik 2026: triangle $T(n,1)=1$, $T(n,k)=(n-1)\sum_{i=1}^{n-1}T(n-i,k-1)$; five conjectures on columns, diagonal and sums) | Proved (elementary recurrences; Lean caveat: A125062 via OEIS FORMULA recurrence) | 🟡 | [oeis-a398180](results/oeis-a398180/) |

### Verification Legend
- ✅ **Lean-verified**: Complete Lean 4 proof checked with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- 🟢 **Computer-assisted / Counterexample verified**: Exact computational proof or counterexample verified by reproducible script (and/or partial Lean).
- 🟡 **Partial Lean**: Partial formalization or intermediate lemmas verified in Lean 4.
- ⬜ **Written only**: Reviewed written proof with no Lean formalization yet.

## Repository Layout

- `infra/` — OpenTofu (Terraform-compatible) Infrastructure as Code managing the GitHub repo, branches, labels, and rulesets.
- `results/<slug>/` — Individual conjecture packages (statement, literature check, `explore.py` / `verify.py`, proof notes).
- `lean/` — Shared Lean 4 formalization workspace (`lake build`).
- `scripts/` — Repository-wide validation, axiom audit and site build (`build_site.py`) scripts run in CI.
- `site/` — Static front end for the GitHub Pages site (renders `_site/data.json` built from the READMEs).
- `AGENTS.md` — Operational rules for human/AI research workflows.

## Quick Start

```bash
# Run repository & Python verification checks
python3 scripts/check_repo.py

# Build Lean 4 workspace and audit axioms (requires elan/lake)
bash scripts/verify_lean.sh
```
