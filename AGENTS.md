# Research & Verification Protocol (`AGENTS.md`)

Read this file in full before doing anything. It is short on purpose.

## 1. Branch Policy
- **`main`** is the publication branch and is protected by a ruleset: changes land only through PRs whose `python-checks` and `lean-checks` CI jobs pass. Only reviewed, verified results (proofs, counterexamples, or clearly labeled partial results) are merged.
- Every target gets a short-lived branch (`exp/<slug>` for conjectures, `chore/<slug>`/`fix/<slug>` for pipeline work). Open investigations, scripts, drafts and failed attempts live there, in a **draft PR** if they need to be pushed before they are ready.

## 2. Mandatory Discovery Workflow
Before claiming a conjecture is resolved, complete every gate in order:

1. **Exact Statement & Literature Check**
   - Record the exact mathematical statement, quantifiers, domain, and primary source (arXiv ID, OEIS ID, paper/book citation).
   - Check that the exact statement is still open (no prior proof or counterexample under another name), starting from the venues in `docs/prior-art-venues.md`. If it is already resolved, stop: outcome `known`, and add the venue that revealed it to that file.
2. **Computational Exploration (Python)**
   - Write `results/<slug>/explore.py` to test small/medium cases and search for counterexamples or structural patterns.
   - `explore.py` must finish in **under 10 minutes** on a laptop. A longer search is not run by the agent: write it with a `--limit` argument, note the command in the README under *Long searches*, and stop with outcome `parked` (it can run later as a homelab Job, which costs no tokens).
   - If a counterexample is found, write a fast, deterministic `results/<slug>/verify.py` that independently verifies the counterexample without heuristics. `verify.py` must finish in **under 60 seconds** (CI kills it at 300).
3. **Proof**
   - Write a complete, self-contained proof in `results/<slug>/README.md` (or `PROOF.md`), following `results/TEMPLATE/README.md`.
   - Run a self-check for edge cases, quantifiers, and hidden assumptions. This does **not** replace the independent review of section 6.
4. **Formal Verification (Lean 4)**
   - Every conjecture published to `main` **must** have a Lean 4 module under `lean/ConjectureLab/` imported in `lean/ConjectureLab.lean` (full theorem formalization for `✅`, or core structural lemmas / exact witness checks for `🟢` / `🟡`).
   - The main theorem must be named and placed first in the module, with a docstring that quotes the OEIS/paper statement it formalizes. The reviewer compares exactly these two.
   - Never silently weaken hypotheses (*no spec gaming*) when claiming a full formalization (`✅`). Define every sequence the way its OEIS name defines it, not in a form that is convenient for the proof.
   - No `sorry`, no custom `axiom`, and no untrusted native computation axioms (`native_decide`). Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. This is enforced in the kernel by `lean/AxiomAudit.lean`, which audits every declaration under `ConjectureLab.*` (so each module must use `namespace ConjectureLab.<Module>`).
   - Run `python3 scripts/check_repo.py` locally and `bash scripts/verify_lean.sh` (locally if `elan`/`lake` is installed, and always via the `lean-checks` GitHub Actions job before merging).

## 3. Honest Scope Labeling
- Distinguish clearly between: **full resolution**, **counterexample**, **partial theorem**, and **finite computational screen**.
- Never mark a result `✅` in `README.md` unless `scripts/verify_lean.sh` passes cleanly on the exact target theorem.
- A finite check ("for n ≤ 10⁶") is a *finite computational screen*, never a proof, whatever the size of the range.

## 4. Automated GitHub Pipeline
The pipeline is run by `orch` (deterministic orchestrator, config in `.agents/orchestrator.toml`): `orch run --issue <n>`, `orch run --max <N> --worker <engine:model> --reviewer <engine:model>`, `orch review --pr <n>`, `orch fix --pr <n>`, `orch status`.

- **Default autonomous batch flow:** When asked to solve $N$ conjectures with a chosen worker family (Gemini or Claude), the interactive agent scouts open targets with verified attack plans, opens `open-target` issues, and hands off execution to `orch run --max <N>` with the reviewer set to the **opposite model family** (`Gemini ↔ Claude`). `orch` processes issues sequentially (never parallel `agy -p` calls); internal subagents may still be used inside a single worker session.

1. Every target has a tracking Issue (template *Conjecture target*). Labels:
   - `open-target` – ready to be picked; `claimed` – an agent is on it;
   - `needs-audit` – PR open, waiting for CI and the independent review;
   - `parked` – stopped by budget or stop condition, with a comment saying why;
   - `needs-human` – review passed on a protected path, or review rounds exhausted;
   - `known-result` – already resolved in the literature, closed.
   - pipeline/docs work: `enhancement` or `documentation`.
2. Work on a short-lived branch `exp/<slug>` from an up-to-date `main`.
3. Implement, run `python3 scripts/check_repo.py` (and `bash scripts/verify_lean.sh` if `lake` is installed), commit with Conventional Commits.
4. **Under `orch`:** do not push, open PRs or touch labels (you have no GitHub access). Report the outcome label you want (`proved` / `counterexample` / `partial-result`, plus `lean-verified` only for a full `✅`); `orch` pushes, opens the PR with `Closes #<issue>` and `needs-audit`, waits for CI, and runs the review.
   **Working by hand:** push and open the PR yourself with the same labels.
5. **Auto-merge policy:** Never enable GitHub auto-merge *before* the independent review (section 6) passes. Once CI (`python-checks` and `lean-checks`) is green **and** the independent review passes, the PR is merged automatically (handled by `orch` via `auto_merge = true`, or directly when working by hand), except changes to the gates (`.github/workflows/`, `lean/AxiomAudit.lean`, `scripts/check_repo.py`, `scripts/verify_lean.sh`, `.agents/`) which always need a human.
6. If a check fails, inspect it with `gh run view --log-failed`, fix and push to the same branch.

## 5. Budget and Stop Conditions
Tokens are the scarce resource; CPU time is not. Stop early and say why: `parked` with a clear reason is a good outcome, a long fruitless attempt is not.

Do not start a target whose issue has no attack plan: park it and ask for one.

Stop with outcome `parked` when any of these happens:
- after gate 2 there is neither a counterexample nor a concrete proof idea;
- the same Lean goal has failed **3 times** with the same approach;
- the proof needs a Mathlib result that does not exist and would itself be a project;
- the search needs to run longer than the limits in gate 2.

When parking, leave the branch pushed (draft PR not required) and write in the final reason: what was tried, what failed, and what the next attempt should try first.

Do not: write receipts, hashes, status reports or audits of audits (the product is the proof and its Lean module), re-run CI checks locally more than needed, paste large outputs into your reasoning (redirect to a file and `tail`), or explore unrelated conjectures.

## 6. Independent Review
Every PR is reviewed by a **different agent session with fresh context** (`orch review --pr <n>`), and only after CI is green. The reviewer checks what CI cannot:
- the main Lean theorem states exactly the claim of the issue (domain, quantifiers, offsets, definitions);
- the status and verification symbol in the README match what Lean proves;
- the literature claim is plausible and sourced.

A failed review leaves a PR comment and keeps `needs-audit`. The solver fixes and pushes to the same branch (`orch fix --pr <n>` does this and then runs the review again).
