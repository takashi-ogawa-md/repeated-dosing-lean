import RepeatedDosing.Infusion

/-!
# Nonlinear contrast: Michaelis–Menten elimination with a constant infusion

With saturable (Michaelis–Menten) elimination and a constant infusion rate `R₀`, the
concentration `C` satisfies
`V C' = R₀ - Vmax · C / (Km + C)`.
For `Vmax > 0`, `Km > 0` and `C ≥ 0` the elimination rate `Vmax · C / (Km + C)` stays below
`Vmax` (`mmElim_lt`). This file shows where the linear results stop holding:

* for `Km > 0` and `R₀ > 0`, a positive steady state exists if and only if `R₀ < Vmax`, and it is
  `Css = Km · R₀ / (Vmax - R₀)`;
* for `Km > 0` and `Vmax > 0`, the formula for `Css` is strictly increasing and strictly convex
  in `R₀` on `R₀ < Vmax` and grows without bound as `R₀` approaches `Vmax` from below; for
  `Km > 0` and `R₀ > 0` it is more than proportional (doubling the rate more than doubles `Css`,
  as long as `2 R₀ < Vmax`);
* if `R₀ ≥ Vmax` (and `Vmax > 0`, `Km > 0`, `V > 0`), every nonnegative solution rises strictly
  for all `t ≥ 0`; if `R₀ > Vmax` (with `Vmax ≥ 0`, `Km ≥ 0`, `V > 0`), it rises at least
  linearly, `C t ≥ C 0 + (R₀ - Vmax) t / V` for `t ≥ 0`, so it tends to `+∞`. These statements
  are about solutions that satisfy the stated hypotheses; there is no general existence theorem
  (a constant solution for `Km > 0` and `0 < R₀ < Vmax`, `mm_const_solution`, and explicit
  example solutions in the witnesses are formalized).

With `Km = 0` the elimination rate is exactly `Vmax` for every `C > 0`, so for `R₀ = Vmax` every
positive constant is a solution. The values `mmSS Vmax Km Vmax = 0` and, with `Km = 0`,
`mmElim Vmax 0 0 = 0` come from the division convention `x / 0 = 0`.

The time to reach steady state is not formalized for this model (see the README).

Each docstring states the hypotheses of its theorem; the Lean statement is the authoritative,
complete claim.
-/

open Real Filter Topology Set

namespace RepeatedDosing

noncomputable section

/-- Michaelis–Menten elimination rate at concentration `C`: `Vmax · C / (Km + C)`. -/
def mmElim (Vmax Km C : ℝ) : ℝ :=
  Vmax * C / (Km + C)

/-- The formula `Km · R₀ / (Vmax - R₀)`. For `Km > 0` and `0 < R₀ < Vmax` it is the positive
steady-state concentration (`mmElim_eq_iff`, `mmSS_pos`); outside these conditions it need not be
a steady state (for example `Km = 0`). (For `R₀ = Vmax` the value `0` comes from the division
convention and has no meaning.) -/
def mmSS (Vmax Km R₀ : ℝ) : ℝ :=
  Km * R₀ / (Vmax - R₀)

/-- The elimination rate never exceeds the maximal rate `Vmax` (for `Vmax ≥ 0`, `Km ≥ 0`,
`C ≥ 0`). -/
theorem mmElim_le {Vmax Km C : ℝ} (hV : 0 ≤ Vmax) (hKm : 0 ≤ Km) (hC : 0 ≤ C) :
    mmElim Vmax Km C ≤ Vmax := by
  unfold mmElim
  rw [mul_div_assoc]
  have : C / (Km + C) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  nlinarith

/-- With `Vmax > 0`, `Km > 0` and `C ≥ 0` the elimination rate stays strictly below `Vmax`:
saturation is never complete. -/
theorem mmElim_lt {Vmax Km C : ℝ} (hV : 0 < Vmax) (hKm : 0 < Km) (hC : 0 ≤ C) :
    mmElim Vmax Km C < Vmax := by
  unfold mmElim
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- For `Km > 0` and `R₀ < Vmax`, a nonnegative concentration is a steady state (elimination
equals the infusion rate) exactly when it equals `Km · R₀ / (Vmax - R₀)`. -/
theorem mmElim_eq_iff {Vmax Km R₀ C : ℝ} (hKm : 0 < Km) (hR : R₀ < Vmax) (hC : 0 ≤ C) :
    mmElim Vmax Km C = R₀ ↔ C = mmSS Vmax Km R₀ := by
  have h1 : Km + C ≠ 0 := by linarith
  have h2 : Vmax - R₀ ≠ 0 := by linarith
  unfold mmElim mmSS
  rw [div_eq_iff h1, eq_div_iff h2]
  constructor <;> intro h <;> linarith

/-- For `Km > 0` and `0 < R₀ < Vmax`, the steady-state concentration `mmSS` is positive. -/
theorem mmSS_pos {Vmax Km R₀ : ℝ} (hKm : 0 < Km) (hR0 : 0 < R₀) (hR : R₀ < Vmax) :
    0 < mmSS Vmax Km R₀ :=
  div_pos (mul_pos hKm hR0) (by linarith)

/-- For `Km > 0` and `R₀ > 0`, a positive steady state exists if and only if the infusion rate is
below `Vmax`. -/
theorem mm_exists_steady_iff {Vmax Km R₀ : ℝ} (hKm : 0 < Km) (hR0 : 0 < R₀) :
    (∃ C, 0 < C ∧ mmElim Vmax Km C = R₀) ↔ R₀ < Vmax := by
  constructor
  · rintro ⟨C, hC, h⟩
    unfold mmElim at h
    rw [div_eq_iff (by linarith)] at h
    nlinarith
  · intro hR
    exact ⟨mmSS Vmax Km R₀, mmSS_pos hKm hR0 hR,
      (mmElim_eq_iff hKm hR (mmSS_pos hKm hR0 hR).le).mpr rfl⟩

/-- For `Km > 0` and `0 < R₀ < Vmax`, the constant concentration `Css` solves the model equation
(zero derivative, infusion equals elimination). -/
theorem mm_const_solution {Vmax Km R₀ : ℝ} (V : ℝ) (hKm : 0 < Km) (hR0 : 0 < R₀)
    (hR : R₀ < Vmax) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => mmSS Vmax Km R₀) 0 t ∧
      V * 0 = R₀ - mmElim Vmax Km (mmSS Vmax Km R₀) := by
  refine ⟨hasDerivAt_const _ _, ?_⟩
  rw [(mmElim_eq_iff hKm hR (mmSS_pos hKm hR0 hR).le).mpr rfl]
  ring

/-- If `R₀ ≥ Vmax` (with `Vmax > 0` and `Km > 0`), there is no steady state at any nonnegative
concentration. (With `Km = 0` and `R₀ = Vmax` every positive concentration would be one.) -/
theorem mm_no_steady {Vmax Km R₀ C : ℝ} (hV : 0 < Vmax) (hKm : 0 < Km) (hR : Vmax ≤ R₀)
    (hC : 0 ≤ C) : mmElim Vmax Km C ≠ R₀ :=
  ((mmElim_lt hV hKm hC).trans_le hR).ne

/-- For `Km > 0` and `Vmax > 0`, the formula `mmSS` (`Km · R₀ / (Vmax - R₀)`) rises strictly with
the infusion rate on rates below `Vmax`; for `0 < R₀ < Vmax` it is the positive steady state
(`mmElim_eq_iff`, `mmSS_pos`). -/
theorem mmSS_strictMonoOn {Vmax Km : ℝ} (hKm : 0 < Km) (hV : 0 < Vmax) :
    StrictMonoOn (mmSS Vmax Km) (Iio Vmax) := by
  intro x hx y hy hxy
  simp only [mem_Iio] at hx hy
  unfold mmSS
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have := mul_pos (mul_pos hKm hV) (sub_pos.mpr hxy)
  nlinarith

/-- For `Km > 0` and `Vmax > 0`, the formula `mmSS` is a strictly convex function of the infusion
rate on rates below `Vmax`; for `0 < R₀ < Vmax` it is the positive steady state. -/
theorem mmSS_strictConvexOn {Vmax Km : ℝ} (hKm : 0 < Km) (hV : 0 < Vmax) :
    StrictConvexOn ℝ (Iio Vmax) (mmSS Vmax Km) := by
  refine ⟨convex_Iio Vmax, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [mem_Iio] at hx hy
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  set u := Vmax - x with hu
  set w := Vmax - y with hw
  have hu0 : 0 < u := by linarith
  have hw0 : 0 < w := by linarith
  have huw : u ≠ w := by
    intro h
    exact hxy (by linarith)
  have hs : Vmax - (a * x + (1 - a) * y) = a * u + (1 - a) * w := by
    rw [hu, hw]; ring
  have hs0 : 0 < a * u + (1 - a) * w := by nlinarith
  -- `mmSS z = Km * Vmax / (Vmax - z) - Km` for `z < Vmax`
  have hf : ∀ z, z < Vmax → mmSS Vmax Km z = Km * Vmax / (Vmax - z) - Km := by
    intro z hz
    unfold mmSS
    field_simp
    ring
  have hmix : a * x + (1 - a) * y < Vmax := by linarith
  rw [hf _ hmix, hf x hx, hf y hy, hs, ← hu, ← hw]
  -- key inequality: `1 / (a u + b w) < a / u + b / w`
  have key : 1 / (a * u + (1 - a) * w) < a / u + (1 - a) / w := by
    have hdiff : a / u + (1 - a) / w - 1 / (a * u + (1 - a) * w) =
        a * (1 - a) * (u - w) ^ 2 / (u * w * (a * u + (1 - a) * w)) := by
      field_simp
      ring
    have hpos : 0 < a * (1 - a) * (u - w) ^ 2 / (u * w * (a * u + (1 - a) * w)) := by
      apply div_pos
      · have : 0 < (u - w) ^ 2 := by
          have : u - w ≠ 0 := sub_ne_zero.mpr huw
          positivity
        have := mul_pos ha hb
        positivity
      · positivity
    linarith
  have hKV : 0 < Km * Vmax := mul_pos hKm hV
  have := mul_lt_mul_of_pos_left key hKV
  have e1 : Km * Vmax / (a * u + (1 - a) * w) = Km * Vmax * (1 / (a * u + (1 - a) * w)) := by
    ring
  have e2 : a * (Km * Vmax / u - Km) + (1 - a) * (Km * Vmax / w - Km) =
      Km * Vmax * (a / u + (1 - a) / w) - Km := by
    ring
  rw [e1, e2]
  linarith

/-- More than proportional: for `Km > 0` and `R₀ > 0`, multiplying the infusion rate by `c > 1`
(with `c R₀ < Vmax`) multiplies the steady state by more than `c`. -/
theorem mmSS_superproportional {Vmax Km R₀ c : ℝ} (hKm : 0 < Km) (hR0 : 0 < R₀) (hc : 1 < c)
    (hcR : c * R₀ < Vmax) : c * mmSS Vmax Km R₀ < mmSS Vmax Km (c * R₀) := by
  unfold mmSS
  have h1 : 0 < Vmax - c * R₀ := by linarith
  have h2 : 0 < Vmax - R₀ := by nlinarith
  rw [mul_div_assoc', div_lt_div_iff₀ h2 h1]
  have : 0 < c * Km * R₀ := by positivity
  have := mul_pos this (mul_pos (sub_pos.mpr hc) hR0)
  nlinarith

/-- Doubling the infusion rate (with `Km > 0`, `R₀ > 0` and `2 R₀ < Vmax`) more than doubles the
steady-state concentration. -/
theorem mmSS_double {Vmax Km R₀ : ℝ} (hKm : 0 < Km) (hR0 : 0 < R₀) (h2R : 2 * R₀ < Vmax) :
    2 * mmSS Vmax Km R₀ < mmSS Vmax Km (2 * R₀) :=
  mmSS_superproportional hKm hR0 one_lt_two h2R

/-- For `Km > 0` and `Vmax > 0`, as the infusion rate approaches `Vmax` from below, the formula
`mmSS` (there the positive steady state) grows without bound. -/
theorem tendsto_mmSS {Vmax Km : ℝ} (hKm : 0 < Km) (hV : 0 < Vmax) :
    Tendsto (mmSS Vmax Km) (𝓝[<] Vmax) atTop := by
  have h1 : Tendsto (fun R : ℝ => Km * R) (𝓝[<] Vmax) (𝓝 (Km * Vmax)) :=
    ((continuous_const.mul continuous_id).tendsto Vmax).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun R : ℝ => Vmax - R) (𝓝[<] Vmax) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun R : ℝ => Vmax - R) (𝓝 Vmax) (𝓝 (Vmax - Vmax)) :=
        (continuous_const.sub continuous_id).tendsto Vmax
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R hR
      simp only [mem_Iio] at hR
      simp only [mem_Ioi]
      linarith
  have h3 : Tendsto (fun R : ℝ => (Vmax - R)⁻¹) (𝓝[<] Vmax) atTop :=
    tendsto_inv_nhdsGT_zero.comp h2
  have := h1.pos_mul_atTop (mul_pos hKm hV) h3
  refine this.congr fun R => ?_
  unfold mmSS
  rw [div_eq_mul_inv]

/-- If the infusion rate is at least `Vmax` (with `Vmax > 0`, `Km > 0`), every nonnegative
solution of `V C' = R₀ - Vmax C / (Km + C)` (with `V > 0`) rises strictly on `t ≥ 0` (there is no
steady state at any nonnegative level, `mm_no_steady`). `C` is assumed continuous on `[0, ∞)`
and differentiable for `t > 0`; the equation and `C t ≥ 0` are assumed for `t > 0`.
`Km > 0` is needed: with `Km = 0` and `R₀ = Vmax` every positive constant is a solution. -/
theorem mm_strictMonoOn_of_le {Vmax Km R₀ V : ℝ} (hV : 0 < Vmax) (hKm : 0 < Km)
    (hR : Vmax ≤ R₀) (hVol : 0 < V) {C C' : ℝ → ℝ} (hcont : ContinuousOn C (Ici 0))
    (hderiv : ∀ t, 0 < t → HasDerivAt C (C' t) t)
    (hode : ∀ t, 0 < t → V * C' t = R₀ - mmElim Vmax Km (C t))
    (hnonneg : ∀ t, 0 < t → 0 ≤ C t) :
    StrictMonoOn C (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun t ht => ?_
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hderiv t ht).deriv]
  have h1 := hode t ht
  have h2 := mmElim_lt hV hKm (hnonneg t ht)
  have : 0 < V * C' t := by linarith
  exact pos_of_mul_pos_right this hVol.le

/-- Lower bound for every nonnegative solution: `C t ≥ C 0 + (R₀ - Vmax) t / V` for `t ≥ 0`
(here `Vmax ≥ 0`, `Km ≥ 0` and `V > 0` are enough; `C` is continuous on `[0, ∞)`, and it is
differentiable with the equation and `C t ≥ 0` for `t > 0`). -/
theorem mm_lower_bound {Vmax Km R₀ V : ℝ} (hV : 0 ≤ Vmax) (hKm : 0 ≤ Km) (hVol : 0 < V)
    {C C' : ℝ → ℝ} (hcont : ContinuousOn C (Ici 0))
    (hderiv : ∀ t, 0 < t → HasDerivAt C (C' t) t)
    (hode : ∀ t, 0 < t → V * C' t = R₀ - mmElim Vmax Km (C t))
    (hnonneg : ∀ t, 0 < t → 0 ≤ C t) {t : ℝ} (ht : 0 ≤ t) :
    C 0 + (R₀ - Vmax) * t / V ≤ C t := by
  set g : ℝ → ℝ := fun s => C s - (R₀ - Vmax) / V * s with hg
  have hgd : ∀ s, 0 < s → HasDerivAt g (C' s - (R₀ - Vmax) / V) s := by
    intro s hs
    have := (hderiv s hs).sub ((hasDerivAt_id s).const_mul ((R₀ - Vmax) / V))
    rw [mul_one] at this
    exact this
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact hcont.sub ((continuous_const.mul continuous_id).continuousOn)
    · rw [interior_Ici]
      exact fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici, mem_Ioi] at hs
      rw [(hgd s hs).deriv]
      have h1 := hode s hs
      have h2 := mmElim_le hV hKm (hnonneg s hs)
      have h3 : R₀ - Vmax ≤ V * C' s := by linarith
      rw [sub_nonneg, div_le_iff₀ hVol]
      linarith
  have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [hg, mul_zero, sub_zero] at this
  have e : (R₀ - Vmax) * t / V = (R₀ - Vmax) / V * t := by ring
  rw [e]
  linarith

/-- If the infusion rate exceeds `Vmax` (with `Vmax ≥ 0`, `Km ≥ 0` and `V > 0`), every
nonnegative solution on `t ≥ 0` grows without bound (the solution is given with the same
hypotheses as in `mm_lower_bound`; there is no general existence theorem here). -/
theorem mm_tendsto_atTop {Vmax Km R₀ V : ℝ} (hV : 0 ≤ Vmax) (hKm : 0 ≤ Km) (hR : Vmax < R₀)
    (hVol : 0 < V) {C C' : ℝ → ℝ} (hcont : ContinuousOn C (Ici 0))
    (hderiv : ∀ t, 0 < t → HasDerivAt C (C' t) t)
    (hode : ∀ t, 0 < t → V * C' t = R₀ - mmElim Vmax Km (C t))
    (hnonneg : ∀ t, 0 < t → 0 ≤ C t) :
    Tendsto C atTop atTop := by
  have hlin : Tendsto (fun t => C 0 + (R₀ - Vmax) / V * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      (tendsto_id.const_mul_atTop (div_pos (by linarith) hVol))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := mm_lower_bound hV hKm hVol hcont hderiv hode hnonneg ht
  have e : (R₀ - Vmax) * t / V = (R₀ - Vmax) / V * t := by ring
  rw [e] at this
  exact this

end

end RepeatedDosing
