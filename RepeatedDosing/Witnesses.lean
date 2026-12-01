import RepeatedDosing.MichaelisMenten

/-!
# Checking that the hypotheses can really be satisfied (non-vacuity witnesses)

Concrete values, and proofs that apply some of the main theorems to them. In every such proof
except one, the values satisfy the hypotheses of the theorem applied; the exception is
`use_loading_unique`, which uses `loading_unique` inside a proof by contradiction, where its
hypothesis that the first two peaks are equal is false. If no values satisfying the hypotheses
could be given, a theorem might be "vacuous"
(its hypotheses contradictory, so that it says nothing).

Values used (fictional round numbers chosen for easy arithmetic, not data of a real drug and not
dosing recommendations):

* layer A: single-dose peak `a = 1` and decay factor `r = 1/2` (half of the drug is left at the
  next dose), so the peaks are `1, 3/2, 7/4, …` and the steady-state peak is `2`;
* an illustrative bolus regimen with round numbers: half-life 8 h (`k = log 2 / 8` per hour), dose every 8 h
  (`τ = t½`), dose `D = 1000` mg, volume `V = 50` L, so that `D / V = 20` mg/L, the
  decay factor is `1/2`, the accumulation factor `2`, the steady-state peak `40` mg/L and the
  steady-state trough `20` mg/L;
* a dose change from 500 mg to 1000 mg every 8 h with the same volume;
* infusion: `R₀ = 100` mg/h, `V = 50` L, `k = log 2 / 8` per hour;
* Michaelis–Menten: `Km = 4` mg/L, `Vmax = 10` mg/h (volumes and rates in consistent units);
  explicit solutions for `R₀ = Vmax` (`C t = √(2 t + 1) - 1` with `Km = Vmax = V = 1`) and for
  zero-order elimination `Km = 0`, `Vmax = 1`, `R₀ = 2`, `V = 1` (`C t = 1 + t`).

These are checks on concrete examples only.
-/

open Real Finset Filter Topology Set

namespace RepeatedDosing.Witnesses

open RepeatedDosing

/-! ## 1. Layer A with `a = 1`, `r = 1/2` -/

/-- Peaks 1, 3/2, 7/4 after the first three doses. -/
theorem wit_peaks_half :
    peak 1 (1 / 2) 1 = 1 ∧ peak 1 (1 / 2) 2 = 3 / 2 ∧ peak 1 (1 / 2) 3 = 7 / 4 := by
  simp only [peak, sum_range_succ, sum_range_zero]
  norm_num

/-- The superposition by dose (`peakOf`) gives the same values. -/
theorem wit_peakOf_half : peakOf (fun _ => 1) (1 / 2) 3 = 7 / 4 := by
  simp only [peakOf, sum_range_succ, sum_range_zero]
  norm_num

/-- Steady-state peak 2, steady-state trough 1, accumulation factor 2. -/
theorem wit_ss_half :
    peakSS 1 (1 / 2) = 2 ∧ troughSS 1 (1 / 2) = 1 ∧ accumulation (1 / 2) = 2 := by
  simp only [peakSS, troughSS, accumulation]
  norm_num

/-- Troughs 1/2, 3/4, 7/8. -/
theorem wit_troughs_half :
    trough 1 (1 / 2) 1 = 1 / 2 ∧ trough 1 (1 / 2) 2 = 3 / 4 ∧ trough 1 (1 / 2) 3 = 7 / 8 := by
  simp only [trough, peak, sum_range_succ, sum_range_zero]
  norm_num

/-- Fractions of steady state 1/2, 3/4, 7/8 after 1, 2, 3 doses. -/
theorem wit_fraction_half :
    ssFraction (1 / 2) 1 = 1 / 2 ∧ ssFraction (1 / 2) 2 = 3 / 4 ∧ ssFraction (1 / 2) 3 = 7 / 8 := by
  simp only [ssFraction]
  norm_num

/-- `peak_eq` applied: `peak 1 (1/2) 3 = (1 - (1/2)^3) / (1 - 1/2)`. -/
theorem use_peak_eq : peak 1 (1 / 2) 3 = 1 * (1 - (1 / 2) ^ 3) / (1 - 1 / 2) :=
  peak_eq 1 (by norm_num) 3

/-- `peak_strictMono` applied. -/
theorem use_peak_strictMono : peak 1 (1 / 2) 2 < peak 1 (1 / 2) 3 :=
  peak_strictMono one_pos (by norm_num) (by norm_num)

/-- `peak_lt_peakSS` applied. -/
theorem use_peak_lt_peakSS : peak 1 (1 / 2) 10 < peakSS 1 (1 / 2) :=
  peak_lt_peakSS one_pos (by norm_num) (by norm_num) 10

/-- `tendsto_peak` applied: the peaks tend to 2. -/
theorem use_tendsto_peak : Tendsto (peak 1 (1 / 2)) atTop (𝓝 2) := by
  have h := tendsto_peak 1 (r := 1 / 2) (by norm_num) (by norm_num)
  rwa [wit_ss_half.1] at h

/-- `trough_lt_troughSS` and `tendsto_trough` applied: the troughs stay below 1 and tend to 1. -/
theorem use_trough : trough 1 (1 / 2) 10 < 1 ∧ Tendsto (trough 1 (1 / 2)) atTop (𝓝 1) := by
  have h1 := trough_lt_troughSS one_pos (r := 1 / 2) (by norm_num) (by norm_num) 10
  have h2 := tendsto_trough 1 (r := 1 / 2) (by norm_num) (by norm_num)
  rw [wit_ss_half.2.1] at h1 h2
  exact ⟨h1, h2⟩

/-- `fraction_indep_dose` applied: doses 1 and 5 reach the same fraction after 4 doses. -/
theorem use_fraction_indep_dose :
    peak 1 (1 / 2) 4 / peakSS 1 (1 / 2) = peak 5 (1 / 2) 4 / peakSS 5 (1 / 2) :=
  fraction_indep_dose one_ne_zero (by norm_num) (by norm_num) 4

/-- Loading dose 2 followed by maintenance dose 1 (`r = 1/2`): the first three peaks are all 2,
computed directly. -/
theorem wit_loading_direct :
    peakOf (loadingSeq 2 1) (1 / 2) 1 = 2 ∧ peakOf (loadingSeq 2 1) (1 / 2) 2 = 2 ∧
      peakOf (loadingSeq 2 1) (1 / 2) 3 = 2 := by
  simp only [peakOf, loadingSeq, sum_range_succ, sum_range_zero]
  norm_num

/-- `loading_peak` applied: every peak (`n ≥ 1`) of this regimen is 2. -/
theorem use_loading_peak (n : ℕ) (hn : 1 ≤ n) : peakOf (loadingSeq 2 1) (1 / 2) n = 2 := by
  rw [loading_peak (a := 1) (r := 1 / 2) (by norm_num) (by rw [wit_ss_half.1]) hn,
    wit_ss_half.1]

/-- `loading_unique` applied (contrapositive): a first dose of 1 (no loading) does not give equal
first two peaks. -/
theorem use_loading_unique :
    peakOf (loadingSeq 1 1) (1 / 2) 2 ≠ peakOf (loadingSeq 1 1) (1 / 2) 1 := by
  intro h
  have := loading_unique (by norm_num) h
  rw [wit_ss_half.1] at this
  norm_num at this

/-- Dose change from 1 to 2 at steady state (`r = 1/2`): the peaks go 2, 3, 7/2, 15/4 toward 4. -/
theorem wit_doseChange :
    peakFrom 2 2 (1 / 2) 1 = 3 ∧ peakFrom 2 2 (1 / 2) 2 = 7 / 2 ∧
      peakFrom 2 2 (1 / 2) 3 = 15 / 4 := by
  simp only [peakFrom, peak, sum_range_succ, sum_range_zero]
  norm_num

/-- `doseChange_fraction` applied: after 2 new doses, 3/4 of the change is completed. -/
theorem use_doseChange_fraction :
    (peakFrom (peakSS 1 (1 / 2)) 2 (1 / 2) 2 - peakSS 1 (1 / 2)) /
        (peakSS 2 (1 / 2) - peakSS 1 (1 / 2)) = 3 / 4 := by
  rw [doseChange_fraction (by norm_num) (by norm_num), ssFraction]
  norm_num

/-- `peakOf_switch` applied: 2 doses of 1, then 1 dose of 2. -/
theorem use_peakOf_switch :
    peakOf (switchSeq 2 1 2) (1 / 2) 3 = peakFrom (peak 1 (1 / 2) 2) 2 (1 / 2) 1 :=
  peakOf_switch 2 1 1 2 (1 / 2)

/-! ## 2. A fictional bolus regimen: t½ = 8 h, τ = 8 h, D = 1000 mg, V = 50 L -/

/-- The elimination rate constant for a half-life of 8 hours. -/
noncomputable def kEx : ℝ := log 2 / 8

theorem kEx_pos : 0 < kEx := div_pos (log_pos one_lt_two) (by norm_num)

/-- The half-life is 8 hours. -/
theorem wit_halfLife_eight : halfLife kEx = 8 := by
  have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  unfold halfLife kEx
  field_simp

/-- With dosing every 8 hours (`τ = t½`) the decay factor is 1/2. -/
theorem wit_decay_eight : decayFactor kEx 8 = 1 / 2 := by
  rw [← wit_halfLife_eight, decayFactor_halfLife kEx_pos.ne']

/-- Steady-state peak 40 mg/L, trough 20 mg/L, accumulation factor 2. -/
theorem wit_regimen_ss :
    peakSS (1000 / 50) (decayFactor kEx 8) = 40 ∧ troughSS (1000 / 50) (decayFactor kEx 8) = 20 ∧
      accumulation (decayFactor kEx 8) = 2 := by
  rw [wit_decay_eight]
  simp only [peakSS, troughSS, accumulation]
  norm_num

/-- Peaks 20, 30, 35, 37.5 mg/L after doses 1 to 4 (37.5 = 15/16 of 40). -/
theorem wit_regimen_peaks :
    peak (1000 / 50) (decayFactor kEx 8) 1 = 20 ∧ peak (1000 / 50) (decayFactor kEx 8) 2 = 30 ∧
      peak (1000 / 50) (decayFactor kEx 8) 3 = 35 ∧
        peak (1000 / 50) (decayFactor kEx 8) 4 = 75 / 2 := by
  rw [wit_decay_eight]
  simp only [peak, sum_range_succ, sum_range_zero]
  norm_num

/-- `conc_eq` applied: 4 hours after the third dose (t = 20 h). -/
theorem use_conc_eq :
    conc 1000 50 kEx 8 20 = peak (1000 / 50) (decayFactor kEx 8) 3 * exp (-(kEx * (20 - 2 * 8))) := by
  have := conc_eq (D := 1000) (V := 50) (k := kEx) (τ := 8) (n := 2) (t := 20) (by norm_num)
    (by norm_num) (by norm_num)
  simpa using this

/-- `conc_at_dose` applied: at the time of the fourth dose (t = 24 h), 37.5 mg/L. -/
theorem use_conc_at_dose : conc 1000 50 kEx 8 (3 * 8) = 75 / 2 := by
  have := conc_at_dose (D := 1000) (V := 50) (k := kEx) (τ := 8) (by norm_num) 3
  push_cast at this
  rw [this]
  exact wit_regimen_peaks.2.2.2

/-- `tendsto_conc_trough` applied: just before the second dose (t → 8 h from below) the
concentration tends to the trough 10 mg/L. -/
theorem use_tendsto_conc_trough : Tendsto (conc 1000 50 kEx 8) (𝓝[<] 8) (𝓝 10) := by
  have h := tendsto_conc_trough (D := 1000) (V := 50) (k := kEx) (τ := 8) (by norm_num) 0
  have hv : trough (1000 / 50) (decayFactor kEx 8) (0 + 1) = 10 := by
    rw [wit_decay_eight]
    simp only [trough, peak, sum_range_succ, sum_range_zero]
    norm_num
  rw [hv] at h
  simpa using h

/-- `conc_jump` applied: at the second dose the concentration jumps from 10 to 30 mg/L. -/
theorem use_conc_jump : conc 1000 50 kEx 8 ((0 + 1 : ℕ) * 8) = 10 + 20 := by
  rw [conc_jump (by norm_num) 0, wit_decay_eight]
  simp only [trough, peak, sum_range_succ, sum_range_zero]
  norm_num

/-- `conc_strictAntiOn` applied: between the first and second dose the concentration falls. -/
theorem use_conc_strictAntiOn : StrictAntiOn (conc 1000 50 kEx 8) (Ico ((0 : ℕ) * 8) ((0 + 1) * 8)) :=
  conc_strictAntiOn (by norm_num) kEx_pos (by norm_num) 0

/-- `peak_div_peakSS_pk` applied: the fourth peak (dose given at t = 24 h; `n τ` = 32 h =
4 half-lives) is 15/16 of the steady-state peak. -/
theorem use_peak_div_peakSS_pk :
    peak (1000 / 50) (decayFactor kEx 8) 4 / peakSS (1000 / 50) (decayFactor kEx 8) = 15 / 16 := by
  rw [peak_div_peakSS_pk (by norm_num) kEx_pos (by norm_num)]
  have := (fractionAtTime_one_to_five kEx_pos).2.2.2.1
  rw [wit_halfLife_eight] at this
  push_cast
  convert this using 2

/-- `fraction_indep_dose_pk` applied: 500 mg and 1000 mg every 8 h reach the same fraction. -/
theorem use_fraction_indep_dose_pk :
    peak (500 / 50) (decayFactor kEx 8) 3 / peakSS (500 / 50) (decayFactor kEx 8) =
      peak (1000 / 50) (decayFactor kEx 8) 3 / peakSS (1000 / 50) (decayFactor kEx 8) :=
  fraction_indep_dose_pk (by norm_num) (by norm_num) kEx_pos (by norm_num) 3

/-- `ninety_percent_iff` applied at 27 h: the formula is at least 90 % at 27 h exactly when
`8 · log 10 / log 2 ≤ 27`. (The threshold `8 · log 10 / log 2` is about 26.6 h; this decimal value
is not checked by Lean.) -/
theorem use_ninety_percent :
    9 / 10 ≤ fractionAtTime kEx 27 ↔ 8 * (log 10 / log 2) ≤ 27 := by
  rw [ninety_percent_iff kEx_pos, wit_halfLife_eight]

/-- At 24 h (three half-lives) the formula `fractionAtTime` is below 90 %. (By
`trough_div_troughSS_pk`, which is not applied here, this formula at 24 h is the ratio of the
trough just before the fourth dose to the steady-state trough. The fourth peak, just after the
dose given at 24 h, is already 15/16 of the steady-state peak; see `use_conc_at_dose`.) -/
theorem wit_three_halfLives_not_enough : ¬ (9 / 10 ≤ fractionAtTime kEx 24) := by
  have h := three_halfLives_lt_ninety kEx_pos
  rw [wit_halfLife_eight] at h
  norm_num at h ⊢
  linarith

/-- `loading_peak_pk` applied: loading dose 2000 mg, then 1000 mg every 8 h: every peak
(`n ≥ 1`) is 40 mg/L. -/
theorem use_loading_peak_pk (n : ℕ) (hn : 1 ≤ n) :
    peakOf (loadingSeq (1000 * accumulation (decayFactor kEx 8) / 50) (1000 / 50))
      (decayFactor kEx 8) n = 40 := by
  rw [loading_peak_pk kEx_pos (by norm_num) hn, wit_regimen_ss.1]

/-- `loading_iff_pk` applied: the loading dose is 2000 mg. -/
theorem use_loading_iff_pk :
    (∀ n, 1 ≤ n → peakOf (loadingSeq (2000 / 50) (1000 / 50)) (decayFactor kEx 8) n =
        peakOf (loadingSeq (2000 / 50) (1000 / 50)) (decayFactor kEx 8) 1) := by
  rw [loading_iff_pk (by norm_num) kEx_pos (by norm_num), wit_regimen_ss.2.2]
  norm_num

/-- `peakTroughRatio_halfLife` applied: peak/trough = 2 for dosing every half-life. -/
theorem use_peakTroughRatio :
    peakSS (1000 / 50) (decayFactor kEx 8) / troughSS (1000 / 50) (decayFactor kEx 8) = 2 := by
  have := peakTroughRatio_halfLife (D := 1000) (V := 50) (by norm_num) kEx_pos
  rwa [wit_halfLife_eight] at this

/-- `accumulation_strictAntiOn` applied: dosing every 8 h accumulates more than every 12 h. -/
theorem use_accumulation_strictAntiOn :
    accumulation (decayFactor kEx 12) < accumulation (decayFactor kEx 8) :=
  accumulation_strictAntiOn kEx_pos (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) < 12)
    (by norm_num)

/-- `doseChange_fraction_pk` applied: from 500 mg to 1000 mg every 8 h, after 2 new doses
3/4 of the change is completed. -/
theorem use_doseChange_fraction_pk :
    (peakFrom (peakSS (500 / 50) (decayFactor kEx 8)) (1000 / 50) (decayFactor kEx 8) 2 -
          peakSS (500 / 50) (decayFactor kEx 8)) /
        (peakSS (1000 / 50) (decayFactor kEx 8) - peakSS (500 / 50) (decayFactor kEx 8)) =
      3 / 4 := by
  rw [doseChange_fraction_pk (by norm_num) (by norm_num) kEx_pos (by norm_num)]
  have := (fractionAtTime_one_to_five kEx_pos).2.1
  rw [wit_halfLife_eight] at this
  push_cast
  convert this using 2

/-! ## 3. Constant-rate infusion: R₀ = 100 mg/h, V = 50 L, t½ = 8 h -/

/-- `hasDerivAt_infusionConc` applied. -/
theorem use_hasDerivAt_infusionConc (t : ℝ) :
    HasDerivAt (infusionConc 100 50 kEx) (100 / 50 - kEx * infusionConc 100 50 kEx t) t :=
  hasDerivAt_infusionConc kEx_pos.ne' (by norm_num) t

/-- `infusion_unique` applied to the infusion formula itself. -/
theorem use_infusion_unique (t : ℝ) : infusionConc 100 50 kEx t = infusionConc 100 50 kEx t :=
  infusion_unique kEx_pos.ne' (by norm_num) use_hasDerivAt_infusionConc (infusionConc_zero _ _ _) t

/-- `infusionConc_strictMono` and `tendsto_infusionConc` applied. -/
theorem use_infusion_mono_limit :
    StrictMono (infusionConc 100 50 kEx) ∧
      Tendsto (infusionConc 100 50 kEx) atTop (𝓝 (infusionSS 100 50 kEx)) :=
  ⟨infusionConc_strictMono (by norm_num) (by norm_num) kEx_pos, tendsto_infusionConc _ _ kEx_pos⟩

/-- `infusionConc_div_infusionSS` applied: after 16 h (2 half-lives) of infusion, 3/4 of
steady state. -/
theorem use_infusion_fraction :
    infusionConc 100 50 kEx 16 / infusionSS 100 50 kEx = 3 / 4 := by
  rw [infusionConc_div_infusionSS (by norm_num) (by norm_num) kEx_pos]
  have := (fractionAtTime_one_to_five kEx_pos).2.1
  rw [wit_halfLife_eight] at this
  convert this using 2
  norm_num

/-! ## 4. Michaelis–Menten: Km = 4, Vmax = 10 -/

/-- Steady states 1, 8/3 and 4 for the rates 2, 4 and 5: doubling the rate from 2 to 4 multiplies
`Css` by 8/3, and 2.5 times the rate (2 to 5) multiplies it by 4. -/
theorem wit_mmSS : mmSS 10 4 2 = 1 ∧ mmSS 10 4 4 = 8 / 3 ∧ mmSS 10 4 5 = 4 := by
  simp only [mmSS]
  norm_num

/-- `mm_exists_steady_iff` applied: with `R₀ = 5 < 10` a positive steady state exists. -/
theorem use_mm_exists_steady : ∃ C, 0 < C ∧ mmElim 10 4 C = 5 :=
  (mm_exists_steady_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- `mm_exists_steady_iff` applied: with `R₀ = 12 ≥ 10` there is none. -/
theorem use_mm_no_steady : ¬ ∃ C, 0 < C ∧ mmElim 10 4 C = 12 := by
  rw [mm_exists_steady_iff (by norm_num) (by norm_num)]
  norm_num

/-- `mmElim_eq_iff` applied: the steady state for `R₀ = 5` is 4. -/
theorem use_mmElim_eq_iff : mmElim 10 4 4 = 5 := by
  rw [mmElim_eq_iff (by norm_num) (by norm_num) (by norm_num), wit_mmSS.2.2]

/-- `mm_const_solution` applied. -/
theorem use_mm_const_solution (t : ℝ) :
    HasDerivAt (fun _ : ℝ => mmSS 10 4 5) 0 t ∧ 1 * 0 = 5 - mmElim 10 4 (mmSS 10 4 5) :=
  mm_const_solution 1 (by norm_num) (by norm_num) (by norm_num) t

/-- `mmSS_double` applied. -/
theorem use_mmSS_double : 2 * mmSS 10 4 2 < mmSS 10 4 (2 * 2) :=
  mmSS_double (by norm_num) (by norm_num) (by norm_num)

/-- `mmSS_strictConvexOn` and `tendsto_mmSS` applied. -/
theorem use_mmSS_convex_limit :
    StrictConvexOn ℝ (Iio 10) (mmSS 10 4) ∧ Tendsto (mmSS 10 4) (𝓝[<] 10) atTop :=
  ⟨mmSS_strictConvexOn (by norm_num) (by norm_num), tendsto_mmSS (by norm_num) (by norm_num)⟩

/-- An explicit solution for `R₀ = Vmax` (`Km = Vmax = R₀ = V = 1`): `C t = √(2 t + 1) - 1`. -/
noncomputable def solEq (t : ℝ) : ℝ := √(2 * t + 1) - 1

theorem solEq_hasDerivAt {t : ℝ} (ht : 0 < t) : HasDerivAt solEq (1 / √(2 * t + 1)) t := by
  have hpos : (2 * t + 1) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
  have h2 := ((Real.hasDerivAt_sqrt hpos).comp t h1).sub_const 1
  have hs : 0 < √(2 * t + 1) := Real.sqrt_pos.mpr (by linarith)
  have e : 1 / √(2 * t + 1) = 1 / (2 * √(2 * t + 1)) * 2 := by
    field_simp
  rw [e]
  exact h2

theorem solEq_ode {t : ℝ} (ht : 0 < t) : 1 * (1 / √(2 * t + 1)) = 1 - mmElim 1 1 (solEq t) := by
  have hs : 0 < √(2 * t + 1) := Real.sqrt_pos.mpr (by linarith)
  unfold mmElim solEq
  have : (1 : ℝ) + (√(2 * t + 1) - 1) = √(2 * t + 1) := by ring
  rw [this]
  field_simp
  ring

theorem solEq_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ solEq t := by
  unfold solEq
  have : (1 : ℝ) ≤ √(2 * t + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * t + 1 by linarith)
    rwa [Real.sqrt_one] at this
  linarith

theorem solEq_continuousOn : ContinuousOn solEq (Ici 0) := by
  unfold solEq
  fun_prop

/-- `mm_strictMonoOn_of_le` applied to the explicit solution with `R₀ = Vmax`. -/
theorem use_mm_strictMonoOn : StrictMonoOn solEq (Ici 0) :=
  mm_strictMonoOn_of_le (Vmax := 1) (Km := 1) (R₀ := 1) (V := 1) one_pos one_pos le_rfl one_pos
    solEq_continuousOn (fun _ ht => solEq_hasDerivAt ht) (fun _ ht => solEq_ode ht)
    (fun _ ht => solEq_nonneg ht)

/-- An explicit solution for zero-order elimination (`Km = 0`) with `R₀ = 2 > Vmax = 1`, `V = 1`:
`C t = 1 + t`. -/
theorem solLin_ode {t : ℝ} (ht : 0 < t) : 1 * 1 = 2 - mmElim 1 0 (1 + t) := by
  unfold mmElim
  have : (0 : ℝ) + (1 + t) ≠ 0 := by linarith
  field_simp
  ring

/-- `mm_lower_bound` and `mm_tendsto_atTop` applied to this solution. -/
theorem use_mm_unbounded :
    (∀ t, 0 ≤ t → (fun s : ℝ => 1 + s) 0 + (2 - 1) * t / 1 ≤ (fun s : ℝ => 1 + s) t) ∧
      Tendsto (fun s : ℝ => 1 + s) atTop atTop := by
  have hcont : ContinuousOn (fun s : ℝ => 1 + s) (Ici 0) := by fun_prop
  have hder : ∀ t, 0 < t → HasDerivAt (fun s : ℝ => 1 + s) ((fun _ => (1 : ℝ)) t) t := by
    intro t _
    simpa using (hasDerivAt_id t).const_add 1
  have hnn : ∀ t : ℝ, 0 < t → 0 ≤ (fun s : ℝ => 1 + s) t := fun t ht => by
    simp only; linarith
  refine ⟨fun t ht => ?_, ?_⟩
  · exact mm_lower_bound (Vmax := 1) (Km := 0) (R₀ := 2) (V := 1) zero_le_one le_rfl one_pos
      hcont hder (fun t ht => solLin_ode ht) hnn ht
  · exact mm_tendsto_atTop (Vmax := 1) (Km := 0) (R₀ := 2) (V := 1) zero_le_one le_rfl
      (by norm_num) one_pos hcont hder (fun t ht => solLin_ode ht) hnn

end RepeatedDosing.Witnesses
