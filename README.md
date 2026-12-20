# PC-294: Sharp Stabilizer Rank–Extent Inequality and $\beta^2/16$ Lower Bound for $\chi_\delta(|H\rangle^{\otimes n})$

**Claim type:** `improvement of the published record`

## Result Summary

We give a self-contained proof sharpening the stabilizer rank–extent inequality of Sinha and Lovitz (`arXiv:2610.06819v1`, Oct 2026) from $2^{12\sqrt{k\log_2(2k)}}$ (Corollary 3.6) and $2^{(4+o(1))\sqrt{k\log_2(2k)}}$ (Theorem 3.5) to the zero-overhead uniform bound $\xi(|v\rangle) \le 2^{2\sqrt{2}\sqrt{k\log_2 k}}\||v\rangle\|^2$ for all $n, k \ge 1$ with $\chi(|v\rangle) \le k$ (with $1\log_2 1 = 0$), together with a strictly tighter finite recurrence $b_k$ certified by outward-rounded `flint.arb` arithmetic up to $k = 5000$. The improvement comes from three elementary observations: the discrete stabilizer-code overlap spectrum $\|P_1 P_2\|_{\mathrm{op}} \in \{0\} \cup \{2^{-c/2} : c \in \mathbb{Z}_{\ge 0}\}$, $q$-adaptive block elimination of all $q \in [r, \min(t, 2r-2)]$ clustered states at once, and a local-$t$ threshold with a convex cluster-sum bound.

For PC-000294, with $\beta = -2\log_2\cos(\pi/8) = \log_2(4 - 2\sqrt{2}) \ge 0.228446696836387$ (`ROUND_FLOOR`) and $L = \beta n - \log_2(1/(1-\delta^2)) > 4$, this gives the explicit unconditional lower bound $\chi_\delta(|H\rangle^{\otimes n}) > L^2 / (16\log_2 L - 24)$ (and $\ge \exp(W_0((L^2/8)\ln 2))$), raising the asymptotic constant in $\chi_\delta(|H\rangle^{\otimes n}) \ge C n^2/\log_2 n$ to $\beta^2/16 \ge 3.2617433309 \times 10^{-3}$ — exactly **$18\times$** over Sinha–Lovitz Corollary 3.6 ($\beta^2/288$) and **$2\times$** over optimally tuned Theorem 3.5 ($\beta^2/32$) — while the certified finite recurrence $b_k$ reaches $2.98\times$ vs Theorem 3.5 ($19.06\times$ vs Corollary 3.6) at $n = 500, \delta = 0.01$.

## Exact Scope

- Improves the *unconditional* $\Omega_\delta(n^2/\log n)$ lower bound on $\chi_\delta(|\phi\rangle^{\otimes n})$ for every single-qubit non-stabilizer pure state $|\phi\rangle$ and fixed $0 \le \delta < 1$, plus the underlying universal rank–extent inequality.
- Does **not** remove the $1/\log n$ factor, prove or refute unconditional exponential growth $2^{\Omega(n)}$ for $\chi(|H\rangle^{\otimes n})$ or $\chi_\delta(|H\rangle^{\otimes n})$, or improve upper-bound exponents.

## Duplicate Check

Checked GitHub issues in `OpenRSI-Foundation/physics-commons` (`PC-294`, `PC-000294`, `stabilizer rank`, `T-state stabilizer rank`), prior repair directories, and accepted lists. No prior solution exists for PC-294; the only PC-294 issues are upheld challenge issues **#2223** (conditional Dec 2026 lower bounds) and **#2307** (missing exact upper bound `arXiv:2106.07740`).

## Reproduction

```bash
python3 -B verify.py
```

Requires `python3`, `numpy`, and `python-flint`. Exits `0` in ~7.5 seconds and prints a full verification table followed by a `SUMMARY_JSON:` line (saved in `check_output.txt`).

## Files

- `proof.md` — Complete self-contained theorem, lemmas, proof, scope, prior issues checked, and sources.
- `verify.py` — Standalone verifier (exhaustive $n=1,2$ and random $n=3,4$ stabilizer-code checks, Pauli-projection checks, `flint.arb` certification of analytic inequalities and finite recurrence $b_k$ for $1 \le k \le 5000$, and comparison tables).
- `check_output.txt` — Full stdout of `python3 -B verify.py`.
- `log.md` — Honest chronological research log including abandoned avenues and resolved bugs.
- `candidate.json` — Structured submission metadata.

## Reproduction and provenance

Run `sh verify.sh` in this directory. The recorded output is in [check_output.txt](check_output.txt). The derivation is in [proof.md](proof.md) and the research summary in [log.md](log.md).

[Timestamped research trajectory](trace/events.jsonl) includes the recoverable research tool calls, their outputs and final verification. Each row is one pair. Timestamps are in UTC. Earlier screening results need not be part of the proof. Event names beginning with A refer to Antigravity and C to Codex. The last row records a fresh run of the packaged check. Failed attempts are retained where logged. The source harness may have truncated output. External works may be represented by their locators. Private conversation, internal reasoning, unrelated operations, local identifiers and access details are excluded or redacted. Historical commands depend on session state and should not be executed.

## Lean 4.35.0 Formalization (`submission/Solution.lean`)

In addition to the preserved lower-bound proof and verifier above (`proof.md`, `verify.py`, `verify.sh`, `check_output.txt`, `log.md`, `candidate.json`, `trace/events.jsonl` — all kept unchanged), this repository includes a self-contained, kernel-checked Lean 4.35.0 proof in [`submission/Solution.lean`](submission/Solution.lean) (`871666` bytes, `13762` lines, SHA-256 `b0524563b643fd7b743570e56936c33c3dedd5d089e00b827909de94db79ad3c`).

- **Theorem proved:** `PC000294.exactRank_improvedUpperExponent` — there exist `a` with `0 ≤ a < Real.log 3 / (4 * Real.log 2)` and `n₀` such that for all `n ≥ n₀`, `hadamardMagicPower n` admits an exact stabilizer expansion of rank `k ≤ 2 ^ (a * n)`.
- **Attribution:** Independent formalization of the recursive polynomial-interpolation construction of Tang, Zhu, Bai, and Wang (`arXiv:2612.26983v1`), adapted with an explicit rational / pure-tail parameter simplification (`q = 19/25`, `c = 17/1000`, `q_F = 760/983`, `η = 1/1000`, `k₀ = 9`, `ρ_tail = 7.9`, `K_cap = 2000`, `ε = 1/20000`, `C_Z = 240 * 140000^5`), `PowerSeries ℂ` branches for the trace/balanced interpolation lemma, and `Finset.exists_le_of_sum_le` for the probabilistic expectation bound.
- **Not proved:** `PC000294.approximateRank_exponentialLowerBound` is not proved and is omitted (no `sorry`).
- **Hygiene:** Narrowed from `import Mathlib` to 48 explicit `Mathlib.*` modules (including `Mathlib.Tactic`; no `import Challenge`; zero proof-body changes from commit `9ce55024ebfb`); zero occurrences of `sorry`, `sorryAx`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, `extern`, `skipKernelTC`, `elab_rules`, or `macro_rules`.
- **Local Lean 4.35.0 / Mathlib / `lake comparator` verdict (narrowed imports; 1.93× faster total than `9ce55024ebfb`'s `all:687s / exactRank:468s / approxRank:72s`):**
  - `{"valid": true, "level": "A", "milestone": "L3", "score": 1}`
  - `accepted 1/2: ['PC000294.exactRank_improvedUpperExponent']; time all:355s PC000294.exactRank_improvedUpperExponent:227s PC000294.approximateRank_exponentialLowerBound:55s`
  - Baseline `9ce55024ebfb` `#print axioms PC000294.exactRank_improvedUpperExponent`: `[propext, Classical.choice, Quot.sound]` (current file differs only in line 1 imports and passes `lake comparator`).
- **Trajectory:** [Redacted Lean formalization trajectory](trace/lean_events.jsonl) records 467 recoverable Antigravity research tool calls and outputs in UTC for the initial formalization (`9ce55024ebfb`), and [redacted import-optimization trajectory](trace/lean_opt_events.jsonl) records 306 recoverable tool calls and outputs in UTC for the narrow-import speedup (separate from the original lower-bound `trace/events.jsonl`; local identifiers, third-party paper text, and dataset verifier/challenge file reads are redacted).

Original text and data are offered under CC BY 4.0 and original code under Apache-2.0. External sources remain subject to their own terms.
