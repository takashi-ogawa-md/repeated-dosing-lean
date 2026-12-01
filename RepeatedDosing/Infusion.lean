import RepeatedDosing.Bolus

/-!
# Constant-rate intravenous infusion

One-compartment model with linear elimination and a constant infusion rate `R₀` started at
time `0` with no drug in the body: the concentration `C` satisfies
`C' = R₀ / V - k C`, `C 0 = 0`. For `k ≠ 0` and `V ≠ 0` the solution (unique among functions
that satisfy the equation for all real `t`, `infusion_unique`) is
`C t = R₀ / (k V) · (1 - exp (-k t))`; for `k > 0` and `V > 0` the steady state is
`R₀ / (k V)`. Physically only `t ≥ 0`, `k > 0` and `V > 0` are meant; for `k = 0` or `V = 0`
the formula returns `0` by the division convention `x / 0 = 0`, although without elimination
(`k = 0`) the concentration would be `R₀ t / V`.

For `k > 0` and nonzero `R₀` and `V`, the ratio `infusionConc / infusionSS` at every time `t` is
the formula `fractionAtTime k t = 1 - 2 ^ (-t / t½)` (`infusionConc_div_infusionSS`; for
`R₀ > 0` and `V > 0` this is the fraction of steady state). For repeated bolus
doses the same formula is proved only for troughs and peaks: evaluated at `t = n τ` (with
`τ > 0`, `D / V ≠ 0` and `n ≥ 1`) it gives the ratio of the `n`-th trough (just before the dose
at `n τ`) to the steady-state trough, and of the `n`-th peak (just after the dose at
`(n - 1) τ`) to the steady-state peak. It is not claimed for the bolus concentration at other
times, in particular not just after the dose at `n τ`.

Each docstring states the hypotheses of its theorem; the Lean statement is the authoritative,
complete claim.
-/

open Real Filter Topology

namespace RepeatedDosing

noncomputable section

/-- Concentration during a constant-rate infusion started at time `0`:
`R₀ / (k V) · (1 - exp (-k t))` (meant for `k > 0`, `V > 0` and `t ≥ 0`; for `k = 0` or `V = 0`
the value is `0` by the division convention). -/
def infusionConc (R₀ V k t : ℝ) : ℝ :=
  R₀ / (k * V) * (1 - exp (-(k * t)))

/-- The formula `R₀ / (k V)`. For `k > 0` it is the limit of `infusionConc` as `t → ∞`
(`tendsto_infusionConc`, for any `R₀` and `V`); read as the steady-state concentration of a
constant-rate infusion, it is meant for `k > 0` and `V > 0`. For `k = 0` or `V = 0` the value
`0` comes from the division convention and has no meaning. -/
def infusionSS (R₀ V k : ℝ) : ℝ :=
  R₀ / (k * V)

/-- No drug at the start of the infusion. -/
@[simp] theorem infusionConc_zero (R₀ V k : ℝ) : infusionConc R₀ V k 0 = 0 := by
  simp [infusionConc]

/-- For `k ≠ 0` and `V ≠ 0`, the infusion formula solves the model equation
`C' = R₀ / V - k C`. -/
theorem hasDerivAt_infusionConc {R₀ V k : ℝ} (hk : k ≠ 0) (hV : V ≠ 0) (t : ℝ) :
    HasDerivAt (infusionConc R₀ V k) (R₀ / V - k * infusionConc R₀ V k t) t := by
  have h1 : HasDerivAt (fun t => exp (-(k * t))) (exp (-(k * t)) * -(k * 1)) t :=
    ((hasDerivAt_id t).const_mul k).neg.exp
  have h2 := (h1.const_sub 1).const_mul (R₀ / (k * V))
  unfold infusionConc
  convert h2 using 1
  field_simp
  ring

/-- Uniqueness (for `k ≠ 0` and `V ≠ 0`): every solution of `C' = R₀ / V - k C` with `C 0 = 0`
is the infusion formula. The equation is assumed for every real `t` (also `t < 0`); uniqueness
among functions that satisfy it only for `t ≥ 0` is not proved here. (For `k = 0` the formula
returns `0` by the division convention, while the solution is `R₀ t / V`.) -/
theorem infusion_unique {R₀ V k : ℝ} (hk : k ≠ 0) (hV : V ≠ 0) {C : ℝ → ℝ}
    (hC : ∀ t, HasDerivAt C (R₀ / V - k * C t) t) (h0 : C 0 = 0) (t : ℝ) :
    C t = infusionConc R₀ V k t := by
  set g : ℝ → ℝ := fun t => (C t - infusionConc R₀ V k t) * exp (k * t) with hg
  have hderiv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have he : HasDerivAt (fun t => exp (k * t)) (exp (k * t) * (k * 1)) t :=
      ((hasDerivAt_id t).const_mul k).exp
    have := ((hC t).sub (hasDerivAt_infusionConc (R₀ := R₀) hk hV t)).mul he
    convert this using 1
    simp only [Pi.sub_apply]
    ring
  have hdiff : Differentiable ℝ g := fun t => (hderiv t).differentiableAt
  have hconst := is_const_of_deriv_eq_zero hdiff (fun t => (hderiv t).deriv) t 0
  simp only [hg, h0, infusionConc_zero, sub_zero, mul_zero, exp_zero, mul_one] at hconst
  have hpos : exp (k * t) ≠ 0 := (exp_pos _).ne'
  have : C t - infusionConc R₀ V k t = 0 := by
    rcases mul_eq_zero.mp hconst with h | h
    · exact h
    · exact absurd h hpos
  linarith

/-- For `R₀ > 0`, `V > 0` and `k > 0`, the concentration rises strictly during the infusion. -/
theorem infusionConc_strictMono {R₀ V k : ℝ} (hR : 0 < R₀) (hV : 0 < V) (hk : 0 < k) :
    StrictMono (infusionConc R₀ V k) := by
  intro s t hst
  unfold infusionConc
  have hc : 0 < R₀ / (k * V) := div_pos hR (mul_pos hk hV)
  refine mul_lt_mul_of_pos_left ?_ hc
  have : exp (-(k * t)) < exp (-(k * s)) := by
    rw [exp_lt_exp]
    nlinarith
  linarith

/-- For `R₀ > 0`, `V > 0` and `k > 0`, the concentration stays strictly below the steady
state. -/
theorem infusionConc_lt_infusionSS {R₀ V k : ℝ} (hR : 0 < R₀) (hV : 0 < V) (hk : 0 < k)
    (t : ℝ) : infusionConc R₀ V k t < infusionSS R₀ V k := by
  unfold infusionConc infusionSS
  have hc : 0 < R₀ / (k * V) := div_pos hR (mul_pos hk hV)
  have := exp_pos (-(k * t))
  nlinarith

/-- For `k > 0` (any `R₀` and `V`), `infusionConc` tends to the formula
`infusionSS R₀ V k = R₀ / (k V)` as `t → ∞`; for `V > 0` this limit is the steady-state
concentration. -/
theorem tendsto_infusionConc (R₀ V : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (infusionConc R₀ V k) atTop (𝓝 (infusionSS R₀ V k)) := by
  have he : Tendsto (fun t => exp (-(k * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have h := (he.const_sub (1 : ℝ)).const_mul (R₀ / (k * V))
  rw [sub_zero, mul_one] at h
  exact h

/-- During an infusion (with `k > 0` and nonzero `R₀` and `V`) the ratio
`infusionConc / infusionSS` at time `t` is `1 - 2 ^ (-t / t½)` (the fraction of steady state
when `R₀ > 0` and `V > 0`), and it does not depend on `R₀` or `V`. For repeated bolus
doses (with `τ > 0`, `D / V ≠ 0` and `n ≥ 1`) the same formula, evaluated at `t = n τ`, gives
both the ratio of the `n`-th trough (just before the dose at `n τ`) to the steady-state trough
and that of the `n`-th peak (just after the dose at `(n - 1) τ`) to the steady-state peak
(`trough_div_troughSS_pk`, `peak_div_peakSS_pk`); it is not claimed for the bolus concentration
at other times, in particular not just after the dose at `n τ`. -/
theorem infusionConc_div_infusionSS {R₀ V k : ℝ} (hR : R₀ ≠ 0) (hV : V ≠ 0) (hk : 0 < k)
    (t : ℝ) : infusionConc R₀ V k t / infusionSS R₀ V k = fractionAtTime k t := by
  have hc : R₀ / (k * V) ≠ 0 := div_ne_zero hR (mul_ne_zero hk.ne' hV)
  rw [infusionConc, infusionSS, mul_div_cancel_left₀ _ hc, fractionAtTime,
    ← decayFactor_eq_rpow hk.ne', decayFactor]

/-- For an infusion, too (with `k > 0` and nonzero `R₀` and `V`), the ratio
`infusionConc / infusionSS` at time `t` is at least 90 % if and only if
`t ≥ t½ · log 10 / log 2` (between 3 and 4 half-lives). -/
theorem infusion_ninety_percent_iff {R₀ V k : ℝ} (hR : R₀ ≠ 0) (hV : V ≠ 0) (hk : 0 < k)
    (t : ℝ) :
    9 / 10 ≤ infusionConc R₀ V k t / infusionSS R₀ V k ↔ halfLife k * (log 10 / log 2) ≤ t := by
  rw [infusionConc_div_infusionSS hR hV hk, ninety_percent_iff hk]

end

end RepeatedDosing
