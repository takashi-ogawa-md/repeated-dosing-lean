# repeated-dosing-lean

**Accumulation and steady state in repeated drug dosing: machine-checked proofs in Lean 4.**

DOI: [10.5281/zenodo.24707475](https://doi.org/10.5281/zenodo.24707475)

When a drug is given repeatedly at a fixed interval, each dose adds to what is left of the earlier
ones. The concentration falls between doses, but the peaks and troughs rise from dose to dose and
approach a repeating pattern, the steady state (a periodic steady state, not a constant
concentration). Pharmacology textbooks summarize this with a few rules: steady state is reached
after "4–5 half-lives" (an approximate rule of thumb), the fraction of steady state reached after
a given number of doses does not depend on the dose, the accumulation factor is 1/(1 − e^(−kτ)),
a loading dose of "maintenance dose × accumulation factor" reaches steady state at once, and the
peak-to-trough ratio is e^(kτ). This repository contains Lean 4 (Mathlib) proofs of precise
versions of these statements in the one-compartment model with linear elimination and
instantaneous intravenous bolus doses, derived from the superposition of single doses rather than assumed. It also covers a constant-rate
infusion and, as a contrast, Michaelis–Menten (saturable) elimination. For Michaelis–Menten
elimination, only the steady state and some qualitative properties of solutions are proved; the
time to reach steady state is not formalized. (That this model has no constant half-life is
background, not a proved statement.)

The library has two layers. Layer A (`Geometric.lean`) is about a real number r with 0 ≤ r < 1
(the fraction of a dose left at the next dose) and a step a (the concentration added by one dose);
it is pure geometric-series mathematics and can be reused. Layer B (`Bolus.lean`) puts
a = D/V and r = e^(−kτ) and writes the results with the half-life t½ = log 2 / k.

## What is proved

Notation: D dose, V volume of distribution, k elimination rate constant, τ dosing interval,
r = e^(−kτ), t½ = log 2 / k, a = D/V, Pss = a/(1 − r) (steady-state peak),
Css,min = r·Pss (steady-state trough), R = 1/(1 − r) (accumulation factor); log is the natural
logarithm.

| # | Lean name(s) | Statement (plain words) |
|---|---|---|
| 1 | `peakOf`, `peakOf_succ`, `peakOf_const`, `peak_eq`, `peak_eq_peakSS_mul`, `peak_pk` | The concentration just after the n-th dose, defined as the sum of what is left of every dose given so far, equals a(1 − rⁿ)/(1 − r) = Pss(1 − rⁿ). |
| 1 | `conc`, `mem_dosesGiven`, `conc_eq`, `conc_at_dose`, `tendsto_conc_trough`, `conc_jump`, `conc_strictAntiOn` | The concentration at any time t ≥ 0, defined as the sum of the single-dose curves (D/V)e^(−k(t − jτ)) of the doses given at times jτ ≤ t, equals the (n+1)-th peak × e^(−k(t − nτ)) for nτ ≤ t < (n+1)τ (from the (n+1)-th dose until just before the next); it falls between doses, tends to the trough just before the next dose, and jumps by D/V at the second and every later dose (the first dose is not covered; see Conventions). |
| 2 | `peak_strictMono`, `peak_lt_peakSS`, `tendsto_peak`, `peak_pk_strictMono`, `peak_pk_lt_peakSS`, `tendsto_peak_pk` | Each dose gives a higher peak than the one before; every peak stays strictly below Pss; the peaks tend to Pss. |
| 2 | `trough_eq`, `trough_strictMono`, `trough_lt_troughSS`, `tendsto_trough`, `trough_pk_strictMono`, `trough_pk_lt_troughSS`, `tendsto_trough_pk` | The same for the troughs (concentration just before the next dose = r × peak), with limit Css,min = r·Pss. |
| 3 | `peak_div_peakSS`, `peak_div_peakSS_pk`, `trough_div_troughSS_pk` | After n doses the peak is the fraction 1 − rⁿ = 1 − 2^(−nτ/t½) of Pss. The n-th trough is the fraction 1 − 2^(−t/t½) of the steady-state trough, with t = nτ (for n ≥ 1, the elapsed time just before the (n+1)-th dose). Both equations also hold for n = 0, where both sides are 0. |
| 3 | `fraction_indep_dose`, `fraction_indep_dose_pk` | The fraction does not depend on D or V: two regimens with the same k and τ but different doses reach the same fraction of their own steady state after the same number of doses. A higher dose does not shorten the time needed to reach a given fraction of its own steady state (with the same k, τ and the same positive V, it raises the steady-state level itself). |
| 3 | `fractionAtTime_halfLives`, `fractionAtTime_one_to_five` | For k > 0, the formula `fractionAtTime` after m whole half-lives is 1 − 1/2^m: 1/2, 3/4, 7/8, 15/16, 31/32 for m = 1, …, 5 (for which concentrations this is the actual ratio: see the next row and Conventions). |
| 3 | `le_fractionAtTime_iff`, `ninety_percent_iff`, `three_lt_log_ten_div_log_two`, `three_halfLives_lt_ninety`, `ninety_le_four_halfLives` | For k > 0, the formula 1 − 2^(−t/t½) is at least 90 % exactly when t ≥ t½ · log 10 / log 2 (about 3.32 half-lives; this decimal value is not checked by Lean, which proves that the threshold lies strictly between 3 and 4 half-lives): 3 half-lives are not enough, 4 are. For τ > 0 and D/V ≠ 0 it is the ratio of the n-th trough (n ≥ 1, just before the dose at t = nτ) to the steady-state trough; for an infusion with R₀ ≠ 0 and V ≠ 0 it is the ratio C(t)/Css at time t, so that ratio is at least 90 % if and only if t ≥ t½ · log 10 / log 2 (`infusion_ninety_percent_iff`; only t ≥ 0 is meaningful). The peaks are one interval ahead: the ratio of the peak just after the n-th dose (given at (n − 1)τ) to the steady-state peak is 1 − 2^(−nτ/t½) (with τ = t½ the fourth peak, at t = 3 t½, is already 15/16 of Pss). |
| 4 | `peakSS_eq_mul_accumulation`, `accumulation_eq_div`, `accumulation_pk`, `accumulation_eq_rpow`, `accumulation_halfLife`, `accumulation_strictAntiOn`, `one_lt_accumulation_pk` | R = Pss/(D/V) = 1/(1 − 2^(−τ/t½)) (for D/V ≠ 0); R = 2 when τ = t½, i.e. the steady-state peak is twice the single-dose peak; the longer the interval, the smaller R; R > 1. |
| 5 | `loading_peak`, `loading_trough`, `loading_peak_pk`, `loading_trough_pk`, `loading_halfLife` | A first dose D·R followed by the maintenance dose D gives every peak exactly Pss and every trough exactly r·Pss; with τ = t½ the loading dose is 2D. |
| 5 | `loading_unique`, `loading_iff`, `loading_iff_pk` | Conversely, when every later dose is the same maintenance dose D at the same interval, D·R is the only first dose that makes all peaks equal (already the first two peaks being equal forces it; `loading_iff_pk` needs V ≠ 0). |
| 6 | `peakSS_div_troughSS`, `peak_div_trough`, `peakTroughRatio_pk`, `peakTroughRatio_eq_of_same_halfLives`, `peakTroughRatio_halfLife` | The peak-to-trough ratio is 1/r = e^(kτ) = 2^(τ/t½), at steady state and after every dose n ≥ 1 (`peak_div_trough` needs a nonzero peak, so not n = 0); it depends only on τ/t½ (it is 2 when τ = t½). |
| 7 | `peakOf_add`, `peakOf_switch`, `peakFrom_sub_peakSS`, `peakFrom_sub_peakSS_succ`, `doseChange_contraction_pk`, `doseChange_fraction`, `doseChange_fraction_pk`, `tendsto_peakFrom`, `tendsto_doseChange_pk` | After switching the maintenance dose at steady state from D₁ to D₂ (the first new dose one interval after the last old one), the difference between the peak and the new steady-state peak is multiplied by exactly r = e^(−kτ) < 1 per interval, so its size shrinks (unless it is already 0); the fraction of the change completed after n new doses is 1 − 2^(−nτ/t½), for any D₁ ≠ D₂ (with the same V ≠ 0). In layer A, `peakFrom_sub_peakSS(_succ)` are identities for this signed difference that need only r ≠ 1 and hold for any starting peak; `doseChange_fraction` gives the same ratio 1 − rⁿ of signed changes for any r ≠ 1 and a₁ ≠ a₂, which is a fraction completed in the usual sense only for 0 ≤ r < 1. |
| 8 | `infusionConc`, `hasDerivAt_infusionConc`, `infusion_unique`, `infusionConc_strictMono`, `infusionConc_lt_infusionSS`, `tendsto_infusionConc`, `infusionConc_div_infusionSS`, `infusion_ninety_percent_iff` | Constant-rate infusion: for k, V ≠ 0, C(t) = (R₀/(kV))(1 − e^(−kt)) solves C′ = R₀/V − kC with C(0) = 0, and it is the only solution (the equation is assumed for all real t; see Conventions); for R₀, V, k > 0 it rises strictly, stays below and tends to Css = R₀/(kV); for k > 0 and R₀, V ≠ 0 the ratio C(t)/Css at time t is 1 − 2^(−t/t½), independent of R₀ and V (the fraction of steady state when R₀, V > 0). |
| 9 | `mm_exists_steady_iff`, `mmElim_eq_iff`, `mmSS_pos`, `mm_const_solution`, `mm_no_steady` | Michaelis–Menten elimination Vmax·C/(Km + C) with infusion rate R₀ (Km > 0, R₀ > 0): a positive steady state exists iff R₀ < Vmax, and then Css = Km·R₀/(Vmax − R₀). |
| 9 | `mmSS_strictMonoOn`, `mmSS_strictConvexOn`, `mmSS_superproportional`, `mmSS_double`, `tendsto_mmSS` | For Km > 0 and Vmax > 0, the formula Css = Km·R₀/(Vmax − R₀) rises strictly and is strictly convex in R₀ on R₀ < Vmax, and grows without bound as R₀ approaches Vmax from below; for Km > 0 and R₀ > 0 it is more than proportional (multiplying the rate by c > 1 multiplies Css by more than c as long as cR₀ < Vmax; doubling the rate more than doubles Css as long as 2R₀ < Vmax). It is the positive steady state of the previous row when Km > 0 and 0 < R₀ < Vmax. |
| 9 | `mmElim_le`, `mmElim_lt`, `mm_strictMonoOn_of_le`, `mm_lower_bound`, `mm_tendsto_atTop` | If R₀ ≥ Vmax (Vmax > 0, Km > 0, V > 0), every nonnegative solution of V·C′ = R₀ − Vmax·C/(Km + C) on t ≥ 0 rises strictly for all t ≥ 0. With Vmax ≥ 0, Km ≥ 0 and V > 0, every nonnegative solution on t ≥ 0 satisfies C(t) ≥ C(0) + (R₀ − Vmax)t/V for t ≥ 0, and for R₀ > Vmax it tends to +∞. These statements are about solutions that satisfy the hypotheses (see Conventions); there is no general existence theorem. |

The table is a guide; the Lean statements are the authoritative versions. Unless a row says
otherwise, the plain-word statements of the bolus rows (sections 1–7) assume k > 0, τ > 0 and
D/V > 0 (in layer A, a > 0 and 0 < r < 1); the exact hypotheses of each theorem are in its Lean
statement, and the degenerate cases are described under Conventions. Every theorem of the four
main files has a docstring that states its meaning and its hypotheses.

## Model and assumptions

- One compartment, linear (first-order) elimination with a constant rate constant k > 0.
- Instantaneous intravenous bolus doses (no absorption phase), given at exactly the times
  0, τ, 2τ, …; the same dose every time, except for the loading dose and the dose change, which
  are modelled explicitly (`loadingSeq`, `switchSeq`, `peakFrom`).
- The parameters V, k, τ, R₀, Vmax and Km are constant over time, and so is the dose D apart
  from the loading dose and the dose change.
- Section 9 replaces linear elimination by Michaelis–Menten elimination for a constant infusion.
- Units are not formalized: all quantities are real numbers, and the user must keep the units
  consistent: τ and t in one time unit, k in the inverse of that unit (for example per hour if τ
  is in hours), R₀ and Vmax as amount per time, Km as a concentration.

The statements are about this mathematical model. They are not clinical dosing advice and say
nothing about how well the model fits a particular drug or patient.

## Conventions

- Each docstring of the four main files states the hypotheses of its theorem; the Lean
  statement is the authoritative, complete claim.
- `peak a r n` is the concentration just after the n-th dose (n counted from 1). The n-th dose is
  given at time (n − 1)τ. `trough a r n = r * peak a r n` is the concentration at the end of the
  n-th interval, just before dose n + 1: for τ > 0 and n ≥ 1 (with a = D/V and r = e^(−kτ)), the
  limit of `conc` as t increases to nτ (`tendsto_conc_trough`). For τ > 0, the value of `conc`
  at the time nτ itself already includes dose n + 1 (`conc_at_dose`). `peak a r 0 = 0` and `trough a r 0 = 0` are conventions for "no dose given
  yet", not a peak or trough of an actual dose.
- `peakOf d r n` is the same for a general dose sequence; `d j` is the concentration added by dose
  number j, counted from j = 0. It is defined as the superposition
  Σ_{j<n} d j · r^(n−1−j). `peakFrom c₀ a r n` is the peak after n new doses a when the
  concentration just after the last dose of the old regimen was c₀; the first new dose is given one
  interval after that last old dose. `peakOf_switch` connects it to `peakOf` for any finite
  number m of old doses; it does not assume that the old regimen was at steady state.
  "Switching at steady state" means c₀ = Pss of the old dose (reached exactly with a
  loading dose, `loading_peak`); `peakFrom_sub_peakSS` holds for any c₀.
- `ssFraction r n = 1 − rⁿ` and `fractionAtTime k t = 1 − 2^(−t/t½)` are the fractions of steady
  state as formulas; the theorems state when they equal concentration ratios. For bolus dosing
  (k > 0, τ > 0, D/V ≠ 0), `fractionAtTime k (nτ)` is the ratio of the n-th trough (n ≥ 1, just
  before the dose at time nτ) to the steady-state trough,
  and of the n-th peak (dose given at (n − 1)τ) to the steady-state peak; the formula is not
  claimed for the bolus concentration at other times. For a constant-rate infusion (k > 0,
  R₀ ≠ 0, V ≠ 0) it is the concentration ratio at every t (`infusionConc_div_infusionSS`; only
  t ≥ 0 is meaningful).
  "Does not depend on the dose" means: the fraction of each regimen's own steady state, for the
  same k and τ. It does not give the time to reach a fixed absolute concentration.
- `conc D V k τ t` is meant for t ≥ 0. Its index set `range (⌊t/τ⌋₊ + 1)` is exactly the set of
  doses given at times jτ ≤ t when τ > 0 and t ≥ 0 (`mem_dosesGiven`). For t < 0 the formula
  still counts the first dose (it is not defined to be 0 at negative times), so the jump at the first dose is not
  part of the formal statements; `conc_jump` covers the second and later doses.
- Degenerate parameters. With k = 0 or τ = 0 the decay factor is r = 1 and `peak a 1 n = n·a`:
  for a ≠ 0 there is no finite steady state (for a = 0 the concentration stays 0), and the values
  `peakSS a 1 = 0` and `accumulation 1 = 0` come from the division convention below and have no
  physical meaning. With τ = 0, `conc` counts only one dose. With a = 0 (for example D = 0; by
  the division convention also V = 0) nothing accumulates and the concentration ratios are 0/0,
  which Lean evaluates to 0.
  In layer A with r = 0, every peak from the first one on equals a and every trough is 0. Strict
  increase of the peaks needs a > 0 and r > 0; staying strictly below steady state also needs
  r < 1.
- `infusionConc R₀ V k t` is meant for t ≥ 0, k > 0 and V > 0. For k = 0 or V = 0 it returns 0
  (division convention), although without elimination (k = 0) the concentration would be R₀t/V. `infusion_unique`
  assumes the equation for every real t, also t < 0; uniqueness among functions that satisfy the
  equation only for t ≥ 0 is not proved.
- `mmElim Vmax Km C = Vmax·C/(Km + C)` and `mmSS Vmax Km R₀ = Km·R₀/(Vmax − R₀)`. The statement
  that the elimination rate stays below Vmax needs Vmax > 0, Km > 0 and C ≥ 0 (`mmElim_lt`).
  `mm_exists_steady_iff` is about positive steady states and assumes Km > 0 and R₀ > 0 (for
  R₀ = 0, C = 0 is a steady state). With Km = 0 the elimination rate is exactly Vmax for every
  C > 0; then for R₀ = Vmax every positive constant is a solution, so the strict increase for
  R₀ ≥ Vmax needs Km > 0. `mmSS Vmax Km Vmax = 0` and, with Km = 0, `mmElim Vmax 0 0 = 0` come
  from the division convention.
- Lean's real division is total (x/0 = 0), so the definitions also return values for parameters
  outside the model (for example `peakSS a 1 = 0`, `halfLife 0 = 0`). The model range is k > 0,
  τ > 0 and D/V > 0 for bolus dosing (so a > 0 and 0 < r < 1; layer A also gives r = 0 its usual
  meaning), k > 0, V > 0 and R₀ > 0 for the infusion, and Km > 0, Vmax > 0, V > 0 and
  0 < R₀ < Vmax for the Michaelis–Menten steady state. Many theorems are stated under weaker
  hypotheses (for example r ≠ 1 or D/V ≠ 0), and some for all parameter values. Where a value has
  no usual meaning (for example `peakSS a 1`), such a theorem is a statement about the formula
  only; the boundary cases that do have a meaning (such as a = 0, r = 0 or R₀ = 0) are described
  above. The hypotheses of each theorem are in its Lean statement.
- For the solutions in section 9, C is assumed continuous on [0, ∞) and differentiable at every
  t > 0, the equation and C(t) ≥ 0 are assumed for t > 0, and C′ is given as a function together
  with `HasDerivAt`; V > 0 is assumed. There is no general existence theorem for solutions; the
  constant solution for Km > 0 and 0 < R₀ < Vmax (`mm_const_solution`) and the explicit
  solutions in the witnesses are formalized.

## Build

Requires [elan](https://github.com/leanprover/elan). Lean version 4.36.0 (`lean-toolchain`),
Mathlib tag `v4.36.0` (commit pinned in `lake-manifest.json`).

```
lake exe cache get   # downloads the prebuilt Mathlib files (about 7 GB in .lake); do not build Mathlib from source
lake build
```

The build finishes without errors or warnings. The library (definitions and theorems) is in the
namespace `RepeatedDosing` (use `open RepeatedDosing`); the non-vacuity witnesses are in
`RepeatedDosing.Witnesses`. `import RepeatedDosing` imports everything. `Geometric.lean` is a
Lean `module` file (`public import Mathlib`, all declarations public); the other files are
ordinary Lean files.

Axiom audit. `RepeatedDosing/Axioms.lean` runs `#print axioms` exactly once on every theorem of
the four main files (119 theorems: 50 in `Geometric.lean`, 46 in `Bolus.lean`, 8 in
`Infusion.lean`, 15 in `MichaelisMenten.lean`, helper lemmas included). Each uses exactly
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Mathlib; this is what the
printed output shows. The audit checks the axioms that each declaration depends on, not the
tactics used: the audited declarations do not depend on `sorryAx` (which a `sorry` would add)
or on `Lean.ofReduceBool` (which `native_decide` would add), and the library declares no axioms
of its own. The same
file also walks through the Lean environment and makes the build fail if any theorem or definition
of the four main modules or of `RepeatedDosing.Witnesses` uses an axiom outside these three (the
check allows at most these three; it does not require all three), or if the number of
theorems is not 119 in the main modules and 54 in the witness module. Internal names and the
equation lemmas that Lean generates for definitions (`peak.eq_1`, …) are skipped. During the build
it prints

```
119 main theorems and 54 witness theorems checked: each uses at most propext, Classical.choice, Quot.sound
```

Files:

- `RepeatedDosing/Geometric.lean` — layer A: superposition sums, closed forms, peaks and troughs,
  limits, fraction of steady state, accumulation factor, loading dose, dose change, for a general
  r (sections 1–7 in abstract form).
- `RepeatedDosing/Bolus.lean` — layer B: r = e^(−kτ), half-lives, the concentration at any time,
  and the pharmacokinetic versions of sections 1–7.
- `RepeatedDosing/Infusion.lean` — constant-rate infusion (section 8).
- `RepeatedDosing/MichaelisMenten.lean` — Michaelis–Menten elimination (section 9).
- `RepeatedDosing/Axioms.lean` — the axiom audit described above.
- `RepeatedDosing/Witnesses.lean` — 54 theorems: concrete values, and proofs that apply 40 of
  the 87 theorems named in the table to them. For 39 of these 40 the values satisfy all
  hypotheses of the theorem applied (non-vacuity checks). `loading_unique` is used only inside a
  proof by contradiction (`use_loading_unique`), where its hypothesis that the first two peaks
  are equal is false, so this is not a non-vacuity check for it; values that satisfy its
  hypotheses (first dose 2, r = 1/2) appear in
  `wit_loading_direct`, but the theorem is not applied to them. The other 47 are not
  individually applied in this file. The numbers below are
  fictional round values chosen for easy
  arithmetic, not data of a real drug and not dosing recommendations. Examples: r = 1/2 with
  D/V = 1 (peaks 1, 3/2, 7/4, …, Pss = 2); a regimen with t½ = 8 h, τ = 8 h, D = 1000 mg,
  V = 50 L (r = 1/2, R = 2, Pss = 40 mg/L, Css,min = 20 mg/L, peaks 20, 30, 35, 37.5 mg/L);
  loading dose 2000 mg; a dose change from 500 mg to 1000 mg; an infusion of 100 mg/h; and
  Michaelis–Menten with Km = 4, Vmax = 10 (Css = 1, 8/3 and 4 for R₀ = 2, 4 and 5). For R₀ = Vmax
  the explicit solution C(t) = √(2t + 1) − 1 (Km = Vmax = V = 1) satisfies all hypotheses of
  `mm_strictMonoOn_of_le`. For R₀ > Vmax, `mm_lower_bound` and `mm_tendsto_atTop` are applied
  to the zero-order case Km = 0 (C(t) = 1 + t with Vmax = 1, R₀ = 2, V = 1), which their
  hypotheses (Km ≥ 0) allow. These are
  checks on concrete examples only.
- `RepeatedDosing.lean` — root module that imports all of the above.

## Scope and limitations / Not formalized

- For bolus dosing, "steady state" means the repeating pattern of peaks and troughs; in the
  model the concentration itself keeps falling between doses and jumping at each dose. The
  library proves the jump from the second dose on (`conc_jump`).
- The "4–5 half-lives" rule is an approximation, not an exact time at which steady state is
  reached and not a clinical target. For k > 0, the formula `fractionAtTime` gives
  15/16 ≈ 94 % after 4 half-lives and 31/32 ≈ 97 % after 5. For an infusion (R₀ ≠ 0, V ≠ 0)
  this is the ratio C(t)/Css at that time (the actual fraction of steady state for R₀ > 0 and
  V > 0). For bolus dosing (τ > 0, D/V ≠ 0)
  it is proved only for troughs and peaks: when 4 t½ or 5 t½ equals nτ, it is the ratio of the
  n-th trough (just before the dose at that time) to the steady-state trough, and of the n-th
  peak (just after the dose one interval earlier, at (n − 1)τ) to the steady-state peak. It is not claimed as the
  concentration ratio at other times, in particular not just after the dose at nτ.
- The jump of `conc` at the first dose, and uniqueness of the infusion solution among functions
  that satisfy the equation only for t ≥ 0 (see Conventions).
- Oral or other extravascular dosing (absorption phase, Bateman function), intermittent (short)
  infusions and lag times.
- Multi-compartment models (distribution phases, terminal versus effective half-life).
- Variability: between-patient and within-patient variability, changes of k or V over time
  (for example changing renal function), missed, late or irregular doses.
- For Michaelis–Menten elimination: the time to reach steady state, convergence of solutions to
  Css when R₀ < Vmax, any counterpart of the "4–5 half-lives" rule (there is no constant
  half-life; background, not proved), repeated bolus dosing,
  and unboundedness when R₀ = Vmax (only strict increase is proved in that case; the explicit
  solution √(2t + 1) − 1 in the witnesses is unbounded, but the general statement is not proved).
  There is no general existence or uniqueness theorem for solutions of the Michaelis–Menten
  equation.
- Pharmacodynamics (effects, therapeutic windows) and any clinical target values.
- The proofs say nothing about how often the model assumptions hold in practice.

## Related work

To our knowledge, as of 2026-12-01 (searched: GitHub repository search, Zenodo, arXiv, web search;
GitHub code search, Lean Zulip archives and the Isabelle AFP were not searched exhaustively),
we did not find a public Lean formalization of repeated dosing that derives the closed form,
steady state and accumulation factor. The closest work we found (as seen on 2026-12-01; the
comparisons below are limited to what we read):

- FormalBio ([github.com/stay-night-top/formalbio](https://github.com/stay-night-top/formalbio),
  created 2026-11-29; we checked commit `9de1b69` of 2026-11-30): problem FB-001
  (`problems/public-problems.json`, revision 2) states the
  steady-state peak a/(1 − q) and trough q·a/(1 − q) of repeated one-compartment intravenous
  dosing as given formulas and asks for inequalities about a therapeutic window; here the peak
  and trough are derived from the superposition of single doses.
- Vancomycert ([arXiv:2606.19532v1](https://arxiv.org/abs/2606.19532v1), in Rocq/Coq, not Lean):
  proves that a dosing controller never exceeds an upper (supratherapeutic) concentration bound;
  in what we read, it does not give the closed form, the steady state or the accumulation factor.
- K-Lean (Research Square preprint rs-10086537): in what we read, it does not cover repeated
  dosing.

The formulas themselves are standard pharmacokinetics (see, for example, M. Gibaldi and
D. Perrier, *Pharmacokinetics*, 2nd ed., Marcel Dekker, 1982; M. Rowland and T. N. Tozer,
*Clinical Pharmacokinetics and Pharmacodynamics: Concepts and Applications*, 4th ed., Lippincott Williams & Wilkins, 2011).
The contribution of this repository is their machine-checked derivation, not new formulas.

## Acknowledgement

Proofs and documentation were developed with the assistance of an AI model (Claude); every proof is machine-checked by Lean.

## Citation

Ogawa T. repeated-dosing-lean: Machine-checked proofs on accumulation and steady state in repeated
drug dosing (version 1.0.0). Zenodo; 2026. https://doi.org/10.5281/zenodo.24707475

See also `CITATION.cff`.

## License

MIT; see `LICENSE`.
