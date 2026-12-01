import RepeatedDosing.Geometric

/-!
# Layer B: repeated intravenous bolus dosing

One-compartment model with linear (first-order) elimination: a dose `D` given as an
instantaneous intravenous bolus into a volume of distribution `V` raises the concentration by
`D / V`, and the concentration then decays as `exp (-k t)` with elimination rate constant `k`.
Doses are given at the exact times `0, τ, 2τ, …`.

The layer-A results are instantiated with `a = D / V` and `r = decayFactor k τ = exp (-k τ)`.
Elapsed times are converted to numbers of half-lives `t½ = log 2 / k`.

The model case is `k > 0`, `τ > 0` and `D / V > 0`. Each docstring states the hypotheses of its
theorem; the Lean statement is the authoritative, complete claim. Names such as
"steady-state peak", "steady-state trough" and "accumulation factor" refer to the layer-A
formulas evaluated at `r = decayFactor k τ`; they have their pharmacokinetic meaning only for
`k > 0` and `τ > 0` (then `0 < r < 1`).

Units are not formalized: all quantities are real numbers; `τ` and `t` must use one time unit
and `k` the inverse of that unit (for example per hour if `τ` is in hours).
-/

open Real Finset Filter Topology

namespace RepeatedDosing

noncomputable section

/-! ## Definitions -/

/-- The formula `exp (-k τ)`: for `k > 0` and `τ ≥ 0` the fraction of the concentration that is
left after a time `τ` (below one for `τ > 0`, `decayFactor_lt_one`). -/
def decayFactor (k τ : ℝ) : ℝ :=
  exp (-(k * τ))

/-- The formula `log 2 / k`: for `k > 0` the elimination half-life. `halfLife 0 = 0` comes from
the division convention and has no meaning. -/
def halfLife (k : ℝ) : ℝ :=
  log 2 / k

/-- The formula `1 - 2 ^ (-t / t½)` (the fraction of steady state after an elapsed time `t`,
written with half-lives; meant for `k > 0`). It is a formula only. For bolus dosing (with `k > 0`, `τ > 0` and
`D / V ≠ 0`) it equals the ratio of the `n`-th trough (`n ≥ 1`: the concentration just before
the dose at time `n τ`) to the steady-state trough, and of the `n`-th peak (dose given at
`(n - 1) τ`) to the steady-state peak, with `t = n τ` (`trough_div_troughSS_pk`,
`peak_div_peakSS_pk`); it is not claimed for the bolus concentration at other times. For a
constant-rate infusion (with `k > 0` and nonzero `R₀` and `V`) it holds at every time
(`infusionConc_div_infusionSS`). -/
def fractionAtTime (k t : ℝ) : ℝ :=
  1 - (2 : ℝ) ^ (-(t / halfLife k))

/-- Concentration at time `t ≥ 0` when the dose `D` is given at the times `0, τ, 2τ, …`
(meant for `τ > 0`; for `τ = 0` only one dose is counted):
the superposition of the single-dose curves `(D / V) exp (-k (t - j τ))` of all doses given so
far. The index set `range (⌊t / τ⌋₊ + 1)` is exactly the set of `j` with `j τ ≤ t`
(`mem_dosesGiven`, for `τ > 0` and `t ≥ 0`). For `t < 0` the formula still counts the first dose
(it is not defined to be zero at negative times), so only `t ≥ 0` is meaningful. -/
def conc (D V k τ t : ℝ) : ℝ :=
  ∑ j ∈ range (⌊t / τ⌋₊ + 1), D / V * exp (-(k * (t - j * τ)))

/-! ## Basic facts about the decay factor and the half-life -/

/-- The decay factor is positive. -/
theorem decayFactor_pos (k τ : ℝ) : 0 < decayFactor k τ :=
  exp_pos _

/-- With elimination (`k > 0`) and a positive interval, part of each dose is eliminated
before the next one: the decay factor is below one. -/
theorem decayFactor_lt_one {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) : decayFactor k τ < 1 := by
  rw [decayFactor, ← exp_zero, exp_lt_exp]
  have := mul_pos hk hτ
  linarith

/-- For `k > 0` and `τ > 0`, the decay factor is not one (needed for the closed forms). -/
theorem decayFactor_ne_one {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) : decayFactor k τ ≠ 1 :=
  (decayFactor_lt_one hk hτ).ne

/-- Decay over `n` intervals is decay over the time `n τ`. -/
theorem decayFactor_pow (k τ : ℝ) (n : ℕ) : decayFactor k τ ^ n = decayFactor k (n * τ) := by
  rw [decayFactor, decayFactor, ← exp_nat_mul]
  ring_nf

/-- For `k ≠ 0`, decay over the time `t` written with half-lives:
`exp (-k t) = 2 ^ (-t / t½)`. -/
theorem decayFactor_eq_rpow {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    decayFactor k t = (2 : ℝ) ^ (-(t / halfLife k)) := by
  have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [decayFactor, rpow_def_of_pos two_pos, halfLife]
  congr 1
  field_simp

/-- For `k > 0`, the half-life is positive. -/
theorem halfLife_pos {k : ℝ} (hk : 0 < k) : 0 < halfLife k :=
  div_pos (log_pos one_lt_two) hk

/-- For `k ≠ 0` (in the model, `k > 0`), over one half-life half of the concentration is
eliminated: the decay factor is `1 / 2`. -/
theorem decayFactor_halfLife {k : ℝ} (hk : k ≠ 0) : decayFactor k (halfLife k) = 1 / 2 := by
  rw [decayFactor, halfLife, mul_div_cancel₀ _ hk, exp_neg, exp_log two_pos]
  norm_num

/-! ## Superposition at any time -/

/-- For `τ > 0`, the doses counted in `conc` at time `t ≥ 0` are exactly those given at times
`j τ ≤ t` (for `τ = 0` only the first dose is counted). -/
theorem mem_dosesGiven {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (j : ℕ) :
    j ∈ range (⌊t / τ⌋₊ + 1) ↔ (j : ℝ) * τ ≤ t := by
  rw [mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (div_nonneg ht hτ.le), le_div_iff₀ hτ]

/-- Between doses: for `τ > 0` and `n τ ≤ t < (n + 1) τ` (after the `(n + 1)`-th dose, before
the next one), the superposition sum equals the peak after `n + 1` doses decayed over the time
`t - n τ`. -/
theorem conc_eq {D V k τ : ℝ} (hτ : 0 < τ) {n : ℕ} {t : ℝ}
    (h₁ : n * τ ≤ t) (h₂ : t < (n + 1) * τ) :
    conc D V k τ t = peak (D / V) (decayFactor k τ) (n + 1) * exp (-(k * (t - n * τ))) := by
  have ht : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg n) hτ.le) h₁
  have hfl : ⌊t / τ⌋₊ = n := by
    rw [Nat.floor_eq_iff (div_nonneg ht hτ.le), le_div_iff₀ hτ, div_lt_iff₀ hτ]
    exact ⟨h₁, h₂⟩
  unfold conc
  rw [hfl, ← peakOf_const, peakOf, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega, decayFactor_pow, decayFactor, mul_assoc,
    ← exp_add]
  congr 2
  push_cast [Nat.cast_sub hj]
  ring

/-- For `τ > 0`, at the moment of the `(n + 1)`-th dose (time `n τ`, the dose included), the
concentration is the peak after `n + 1` doses. -/
theorem conc_at_dose {D V k τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    conc D V k τ (n * τ) = peak (D / V) (decayFactor k τ) (n + 1) := by
  rw [conc_eq hτ le_rfl (by nlinarith), sub_self, mul_zero, neg_zero, exp_zero, mul_one]

/-- For `τ > 0`, just before the next dose: as `t` increases to `(n + 1) τ`, the concentration
tends to the trough `r * peak` after `n + 1` doses. -/
theorem tendsto_conc_trough {D V k τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    Tendsto (conc D V k τ) (𝓝[<] ((n + 1) * τ))
      (𝓝 (trough (D / V) (decayFactor k τ) (n + 1))) := by
  set f : ℝ → ℝ := fun t => peak (D / V) (decayFactor k τ) (n + 1) * exp (-(k * (t - n * τ)))
  have hf : Continuous f := by fun_prop
  have hval : f ((n + 1) * τ) = trough (D / V) (decayFactor k τ) (n + 1) := by
    simp only [f, trough, decayFactor]
    rw [mul_comm]
    congr 2
    ring
  have hlt : (n : ℝ) * τ < (n + 1) * τ := by nlinarith
  rw [← hval]
  refine (hf.tendsto _).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
  exact (conc_eq hτ ht.1.le ht.2).symm

/-- For `τ > 0`, at each dose from the second one on, the concentration jumps by `D / V`: the
concentration at the time of the `(n + 2)`-th dose is the trough before it plus the single-dose
concentration. (The first dose is not covered, since `conc` is not set to zero before time `0`.) -/
theorem conc_jump {D V k τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    conc D V k τ ((n + 1 : ℕ) * τ) = trough (D / V) (decayFactor k τ) (n + 1) + D / V := by
  rw [conc_at_dose hτ, peak_succ', trough]

/-- For `D / V > 0`, `k > 0` and `τ > 0`, the concentration decreases strictly between doses
(on each interval `[n τ, (n + 1) τ)`; elimination only). -/
theorem conc_strictAntiOn {D V k τ : ℝ} (hDV : 0 < D / V) (hk : 0 < k) (hτ : 0 < τ) (n : ℕ) :
    StrictAntiOn (conc D V k τ) (Set.Ico (n * τ) ((n + 1) * τ)) := by
  intro s hs t ht hst
  rw [conc_eq hτ hs.1 hs.2, conc_eq hτ ht.1 ht.2]
  have hp : 0 < peak (D / V) (decayFactor k τ) (n + 1) := by
    have := peak_strictMono hDV (decayFactor_pos k τ) (Nat.succ_pos n)
    rwa [peak_zero] at this
  refine mul_lt_mul_of_pos_left ?_ hp
  rw [exp_lt_exp]
  nlinarith

/-! ## Peaks, troughs and steady state with `r = exp (-k τ)` -/

/-- For `k > 0` and `τ > 0`, closed form of the peak after `n` doses:
`(D / V) (1 - e^{-nkτ}) / (1 - e^{-kτ})`. -/
theorem peak_pk {D V k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) (n : ℕ) :
    peak (D / V) (decayFactor k τ) n =
      D / V * (1 - exp (-(k * (n * τ)))) / (1 - exp (-(k * τ))) := by
  rw [peak_eq _ (decayFactor_ne_one hk hτ), decayFactor_pow, decayFactor, decayFactor]

/-- For `D / V > 0`, the peaks strictly increase with the number of doses. -/
theorem peak_pk_strictMono {D V k τ : ℝ} (hDV : 0 < D / V) :
    StrictMono (peak (D / V) (decayFactor k τ)) :=
  peak_strictMono hDV (decayFactor_pos k τ)

/-- For `D / V > 0`, `k > 0` and `τ > 0`, every peak is strictly below the steady-state peak
`(D / V) / (1 - e^{-kτ})`. -/
theorem peak_pk_lt_peakSS {D V k τ : ℝ} (hDV : 0 < D / V) (hk : 0 < k) (hτ : 0 < τ) (n : ℕ) :
    peak (D / V) (decayFactor k τ) n < peakSS (D / V) (decayFactor k τ) :=
  peak_lt_peakSS hDV (decayFactor_pos k τ) (decayFactor_lt_one hk hτ) n

/-- For `k > 0` and `τ > 0`, the peaks tend to the steady-state peak. -/
theorem tendsto_peak_pk (D V : ℝ) {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) :
    Tendsto (peak (D / V) (decayFactor k τ)) atTop (𝓝 (peakSS (D / V) (decayFactor k τ))) :=
  tendsto_peak _ (decayFactor_pos k τ).le (decayFactor_lt_one hk hτ)

/-- For `D / V > 0`, the troughs strictly increase with the number of doses. -/
theorem trough_pk_strictMono {D V k τ : ℝ} (hDV : 0 < D / V) :
    StrictMono (trough (D / V) (decayFactor k τ)) :=
  trough_strictMono hDV (decayFactor_pos k τ)

/-- For `D / V > 0`, `k > 0` and `τ > 0`, every trough is strictly below the steady-state
trough. -/
theorem trough_pk_lt_troughSS {D V k τ : ℝ} (hDV : 0 < D / V) (hk : 0 < k) (hτ : 0 < τ)
    (n : ℕ) : trough (D / V) (decayFactor k τ) n < troughSS (D / V) (decayFactor k τ) :=
  trough_lt_troughSS hDV (decayFactor_pos k τ) (decayFactor_lt_one hk hτ) n

/-- For `k > 0` and `τ > 0`, the troughs tend to the steady-state trough, `e^{-kτ}` times the
steady-state peak. -/
theorem tendsto_trough_pk (D V : ℝ) {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) :
    Tendsto (trough (D / V) (decayFactor k τ)) atTop
      (𝓝 (troughSS (D / V) (decayFactor k τ))) :=
  tendsto_trough _ (decayFactor_pos k τ).le (decayFactor_lt_one hk hτ)

/-! ## Time to steady state -/

/-- For `k > 0`, `τ > 0` and `D / V ≠ 0`, after `n` doses the peak is the fraction
`1 - 2 ^ (-n τ / t½)` of the steady-state peak:
the fraction depends only on `n τ / t½`, the length of `n` dosing intervals measured in
half-lives. The equation holds for every `n`, including `n = 0` (both sides are `0`); the
reading in terms of dosing times is for `n ≥ 1`: the `n`-th dose is given at time `(n - 1) τ`,
and `n τ` is the time at which the next dose is due. -/
theorem peak_div_peakSS_pk {D V k τ : ℝ} (hDV : D / V ≠ 0) (hk : 0 < k) (hτ : 0 < τ) (n : ℕ) :
    peak (D / V) (decayFactor k τ) n / peakSS (D / V) (decayFactor k τ) =
      fractionAtTime k (n * τ) := by
  rw [peak_div_peakSS hDV (decayFactor_ne_one hk hτ), ssFraction, fractionAtTime,
    decayFactor_pow, decayFactor_eq_rpow hk.ne']

/-- The troughs approach their steady state in the same way (for `k > 0`, `τ > 0` and
`D / V ≠ 0`): the `n`-th trough is the fraction `1 - 2 ^ (-t / t½)` of the steady-state
trough, with `t = n τ`. The equation holds for every `n`, including `n = 0` (both sides are
`0`); the reading as the concentration just before the `(n + 1)`-th dose, given at the elapsed
time `t = n τ`, is for `n ≥ 1`. -/
theorem trough_div_troughSS_pk {D V k τ : ℝ} (hDV : D / V ≠ 0) (hk : 0 < k) (hτ : 0 < τ)
    (n : ℕ) :
    trough (D / V) (decayFactor k τ) n / troughSS (D / V) (decayFactor k τ) =
      fractionAtTime k (n * τ) := by
  rw [trough_div_troughSS hDV (decayFactor_pos k τ).ne' (decayFactor_ne_one hk hτ), ssFraction,
    fractionAtTime, decayFactor_pow, decayFactor_eq_rpow hk.ne']

/-- A higher dose does not shorten the time to a given fraction of steady state: two regimens
with the same elimination rate constant `k > 0` and interval `τ > 0`, with nonzero `D / V` in
both regimens, reach the same fraction of their own steady state after the same number of
doses. -/
theorem fraction_indep_dose_pk {D₁ V₁ D₂ V₂ k τ : ℝ} (h₁ : D₁ / V₁ ≠ 0) (h₂ : D₂ / V₂ ≠ 0)
    (hk : 0 < k) (hτ : 0 < τ) (n : ℕ) :
    peak (D₁ / V₁) (decayFactor k τ) n / peakSS (D₁ / V₁) (decayFactor k τ) =
      peak (D₂ / V₂) (decayFactor k τ) n / peakSS (D₂ / V₂) (decayFactor k τ) :=
  fraction_indep_dose h₁ h₂ (decayFactor_ne_one hk hτ) n

/-- For `k > 0`, after a whole number `m` of half-lives the formula `fractionAtTime` equals
`1 - 1 / 2 ^ m`. -/
theorem fractionAtTime_halfLives {k : ℝ} (hk : 0 < k) (m : ℕ) :
    fractionAtTime k (m * halfLife k) = 1 - 1 / 2 ^ m := by
  rw [fractionAtTime, mul_div_cancel_right₀ _ (halfLife_pos hk).ne', rpow_neg two_pos.le,
    rpow_natCast, one_div]

/-- For `k > 0`, at 1, 2, 3, 4 and 5 half-lives the formula `fractionAtTime` equals 1/2, 3/4,
7/8, 15/16 and 31/32 (50 %, 75 %, 87.5 %, about 94 % and about 97 %). -/
theorem fractionAtTime_one_to_five {k : ℝ} (hk : 0 < k) :
    fractionAtTime k (1 * halfLife k) = 1 / 2 ∧ fractionAtTime k (2 * halfLife k) = 3 / 4 ∧
      fractionAtTime k (3 * halfLife k) = 7 / 8 ∧ fractionAtTime k (4 * halfLife k) = 15 / 16 ∧
        fractionAtTime k (5 * halfLife k) = 31 / 32 := by
  have h := fractionAtTime_halfLives hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h 1; norm_num at this ⊢; linarith
  · have := h 2; norm_num at this ⊢; linarith
  · have := h 3; norm_num at this ⊢; linarith
  · have := h 4; norm_num at this ⊢; linarith
  · have := h 5; norm_num at this ⊢; linarith

/-- The formula `fractionAtTime` increases strictly with time (for `k > 0`). -/
theorem fractionAtTime_strictMono {k : ℝ} (hk : 0 < k) : StrictMono (fractionAtTime k) := by
  intro s t hst
  have hs : (2 : ℝ) ^ (-(s / halfLife k)) = decayFactor k s := (decayFactor_eq_rpow hk.ne' s).symm
  have ht : (2 : ℝ) ^ (-(t / halfLife k)) = decayFactor k t := (decayFactor_eq_rpow hk.ne' t).symm
  rw [fractionAtTime, fractionAtTime, hs, ht, decayFactor, decayFactor]
  have : exp (-(k * t)) < exp (-(k * s)) := by
    rw [exp_lt_exp]
    nlinarith
  linarith

/-- For `k > 0` and `p < 1`, the formula `fractionAtTime` is at least `p` exactly for
`t ≥ t½ · (-log (1 - p) / log 2)` (which concentrations this formula describes: see the
README, Conventions). -/
theorem le_fractionAtTime_iff {k p : ℝ} (hk : 0 < k) (hp : p < 1) (t : ℝ) :
    p ≤ fractionAtTime k t ↔ halfLife k * (-log (1 - p) / log 2) ≤ t := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have h1p : 0 < 1 - p := by linarith
  have hE : (2 : ℝ) ^ (-(t / halfLife k)) = exp (-(k * t)) :=
    (decayFactor_eq_rpow hk.ne' t).symm
  rw [fractionAtTime, hE, halfLife]
  have hA : p ≤ 1 - exp (-(k * t)) ↔ exp (-(k * t)) ≤ exp (log (1 - p)) := by
    rw [exp_log h1p]
    constructor <;> intro h <;> linarith
  rw [hA, exp_le_exp]
  have hB : log 2 / k * (-log (1 - p) / log 2) = -log (1 - p) / k := by
    field_simp
  rw [hB, div_le_iff₀ hk]
  constructor <;> intro h <;> linarith

/-- For `k > 0`, the formula `fractionAtTime` is at least 90 % exactly for
`t ≥ t½ · log 10 / log 2` (about 3.32 half-lives; this decimal value is not checked by Lean,
see `three_lt_log_ten_div_log_two` for the bounds 3 and 4). For bolus dosing (with `τ > 0` and
`D / V ≠ 0`), at `t = n τ` with `n ≥ 1` this is the ratio of the `n`-th trough (the
concentration just before the dose at `n τ`) to the steady-state trough; the ratio of the peak
just after the `n`-th dose (given at `(n - 1) τ`) to the steady-state peak is the same value,
one interval earlier. -/
theorem ninety_percent_iff {k : ℝ} (hk : 0 < k) (t : ℝ) :
    9 / 10 ≤ fractionAtTime k t ↔ halfLife k * (log 10 / log 2) ≤ t := by
  rw [le_fractionAtTime_iff hk (by norm_num) t]
  have : -log (1 - 9 / 10 : ℝ) = log 10 := by
    rw [show (1 - 9 / 10 : ℝ) = 10⁻¹ by norm_num, log_inv, neg_neg]
  rw [this]

/-- The number `log 10 / log 2` lies strictly between 3 and 4. For `k > 0` it is the number of
half-lives at which the formula `fractionAtTime` reaches 90 % (`ninety_percent_iff`). -/
theorem three_lt_log_ten_div_log_two : 3 < log 10 / log 2 ∧ log 10 / log 2 < 4 := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have h16 : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have a : log 8 < log 10 := log_lt_log (by norm_num) (by norm_num)
  have b : log 10 < log 16 := log_lt_log (by norm_num) (by norm_num)
  constructor
  · rw [lt_div_iff₀ hl]; linarith
  · rw [div_lt_iff₀ hl]; linarith

/-- For `k > 0`, the formula `fractionAtTime` is below 90 % at three half-lives (7/8 = 87.5 %).
For bolus dosing (with `τ > 0` and `D / V ≠ 0`), when a dose is due at that time
(`3 t½ = n τ`), it is the ratio of the `n`-th trough (just before that dose) to the
steady-state trough, and of the `n`-th peak (one interval earlier) to the steady-state peak;
the formula is not claimed for the bolus concentration at other times. -/
theorem three_halfLives_lt_ninety {k : ℝ} (hk : 0 < k) :
    fractionAtTime k (3 * halfLife k) < 9 / 10 := by
  rw [(fractionAtTime_one_to_five hk).2.2.1]
  norm_num

/-- For `k > 0`, the formula `fractionAtTime` is at least 90 % at four half-lives
(15/16 ≈ 94 %). For bolus dosing (with `τ > 0` and `D / V ≠ 0`), when a dose is due at that
time (`4 t½ = n τ`), it is the ratio of the `n`-th trough (just before that dose) to the
steady-state trough, and of the `n`-th peak (one interval earlier) to the steady-state peak;
the formula is not claimed for the bolus concentration at other times. -/
theorem ninety_le_four_halfLives {k : ℝ} (hk : 0 < k) :
    9 / 10 ≤ fractionAtTime k (4 * halfLife k) := by
  rw [(fractionAtTime_one_to_five hk).2.2.2.1]
  norm_num

/-! ## Accumulation factor -/

/-- For `D / V ≠ 0`, the formula `accumulation (decayFactor k τ)` (the accumulation factor when
`k > 0` and `τ > 0`) is `peakSS` divided by the single-dose peak `D / V`. -/
theorem accumulation_pk {D V k τ : ℝ} (hDV : D / V ≠ 0) :
    accumulation (decayFactor k τ) = peakSS (D / V) (decayFactor k τ) / (D / V) :=
  accumulation_eq_div hDV _

/-- For `k ≠ 0`, the formula `accumulation (decayFactor k τ)` (the accumulation factor when
`k > 0` and `τ > 0`) written with half-lives: `1 / (1 - 2 ^ (-τ / t½))`. -/
theorem accumulation_eq_rpow {k : ℝ} (hk : k ≠ 0) (τ : ℝ) :
    accumulation (decayFactor k τ) = 1 / (1 - (2 : ℝ) ^ (-(τ / halfLife k))) := by
  rw [accumulation, decayFactor_eq_rpow hk]

/-- For `k ≠ 0` (in the model, `k > 0`), dosing once every half-life: the accumulation factor
is 2, i.e. the steady-state peak is twice the single-dose peak (and the steady-state trough
twice the single-dose trough). -/
theorem accumulation_halfLife {k : ℝ} (hk : k ≠ 0) :
    accumulation (decayFactor k (halfLife k)) = 2 := by
  rw [accumulation, decayFactor_halfLife hk]
  norm_num

/-- For `k > 0`, the longer the (positive) dosing interval, the smaller the accumulation
factor. -/
theorem accumulation_strictAntiOn {k : ℝ} (hk : 0 < k) :
    StrictAntiOn (fun τ => accumulation (decayFactor k τ)) (Set.Ioi 0) := by
  intro s hs t ht hst
  simp only [Set.mem_Ioi] at hs ht
  apply accumulation_strictMonoOn (decayFactor_lt_one hk ht) (decayFactor_lt_one hk hs)
  show decayFactor k t < decayFactor k s
  unfold decayFactor
  rw [exp_lt_exp]
  nlinarith

/-- For `k > 0` and `τ > 0`, the accumulation factor is greater than one. -/
theorem one_lt_accumulation_pk {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) :
    1 < accumulation (decayFactor k τ) :=
  one_lt_accumulation (decayFactor_pos k τ) (decayFactor_lt_one hk hτ)

/-! ## Loading dose -/

/-- For `k > 0` and `τ > 0`: a loading dose `D · R` (`R` the accumulation factor) followed by
the maintenance dose `D` gives every peak (`n ≥ 1`) exactly the steady-state peak. -/
theorem loading_peak_pk {D V k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    peakOf (loadingSeq (D * accumulation (decayFactor k τ) / V) (D / V)) (decayFactor k τ) n =
      peakSS (D / V) (decayFactor k τ) := by
  refine loading_peak (decayFactor_ne_one hk hτ) ?_ hn
  rw [peakSS_eq_mul_accumulation]
  ring

/-- For `k > 0` and `τ > 0`, with the same loading dose every trough (`n ≥ 1`) is exactly the
steady-state trough. -/
theorem loading_trough_pk {D V k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    decayFactor k τ *
        peakOf (loadingSeq (D * accumulation (decayFactor k τ) / V) (D / V)) (decayFactor k τ) n =
      troughSS (D / V) (decayFactor k τ) := by
  rw [loading_peak_pk hk hτ hn, troughSS]

/-- For `V ≠ 0`, `k > 0` and `τ > 0`: when every later dose is the maintenance dose `D` at the
same interval, the loading dose `D · R` is the only first dose `L` that makes all peaks equal.
(For `V = 0` every concentration is `0` by the division convention, so every `L` would do.) -/
theorem loading_iff_pk {D V k τ L : ℝ} (hV : V ≠ 0) (hk : 0 < k) (hτ : 0 < τ) :
    (∀ n, 1 ≤ n → peakOf (loadingSeq (L / V) (D / V)) (decayFactor k τ) n =
        peakOf (loadingSeq (L / V) (D / V)) (decayFactor k τ) 1) ↔
      L = D * accumulation (decayFactor k τ) := by
  rw [loading_iff (decayFactor_ne_one hk hτ), peakSS_eq_mul_accumulation]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    ring

/-- For `k ≠ 0` (in the model, `k > 0`), with dosing every half-life the loading dose is twice
the maintenance dose. -/
theorem loading_halfLife {D k : ℝ} (hk : k ≠ 0) :
    D * accumulation (decayFactor k (halfLife k)) = 2 * D := by
  rw [accumulation_halfLife hk]
  ring

/-! ## Peak-to-trough ratio -/

/-- For `D / V ≠ 0`, `k > 0` and `τ > 0`, the steady-state peak-to-trough ratio is
`e^{kτ} = 2 ^ (τ / t½)`: it depends only on the interval measured in half-lives. -/
theorem peakTroughRatio_pk {D V k τ : ℝ} (hDV : D / V ≠ 0) (hk : 0 < k) (hτ : 0 < τ) :
    peakSS (D / V) (decayFactor k τ) / troughSS (D / V) (decayFactor k τ) =
      (2 : ℝ) ^ (τ / halfLife k) := by
  rw [peakSS_div_troughSS hDV (decayFactor_pos k τ).ne' (decayFactor_ne_one hk hτ),
    decayFactor_eq_rpow hk.ne', rpow_neg two_pos.le, one_div, inv_inv]

/-- Two regimens with the same interval measured in half-lives have the same steady-state
peak-to-trough ratio, for any doses and volumes with nonzero `D / V` and any positive
elimination rate constants and intervals. -/
theorem peakTroughRatio_eq_of_same_halfLives {D₁ V₁ k₁ τ₁ D₂ V₂ k₂ τ₂ : ℝ}
    (h₁ : D₁ / V₁ ≠ 0) (h₂ : D₂ / V₂ ≠ 0) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (h : τ₁ / halfLife k₁ = τ₂ / halfLife k₂) :
    peakSS (D₁ / V₁) (decayFactor k₁ τ₁) / troughSS (D₁ / V₁) (decayFactor k₁ τ₁) =
      peakSS (D₂ / V₂) (decayFactor k₂ τ₂) / troughSS (D₂ / V₂) (decayFactor k₂ τ₂) := by
  rw [peakTroughRatio_pk h₁ hk₁ hτ₁, peakTroughRatio_pk h₂ hk₂ hτ₂, h]

/-- For `D / V ≠ 0` and `k > 0`, dosing once every half-life: the steady-state peak is twice the
trough. -/
theorem peakTroughRatio_halfLife {D V k : ℝ} (hDV : D / V ≠ 0) (hk : 0 < k) :
    peakSS (D / V) (decayFactor k (halfLife k)) / troughSS (D / V) (decayFactor k (halfLife k)) =
      2 := by
  rw [peakTroughRatio_pk hDV hk (halfLife_pos hk), div_self (halfLife_pos hk).ne', rpow_one]

/-! ## Change of the maintenance dose -/

/-- For `k > 0` and `τ > 0`: after switching the maintenance dose at steady state from `D₁` to
`D₂`, the difference between the peak and the new steady-state peak is multiplied by exactly the
factor `e^{-kτ} < 1` per interval, so its absolute value shrinks (unless it is `0`). -/
theorem doseChange_contraction_pk (D₁ D₂ V : ℝ) {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) (n : ℕ) :
    peakFrom (peakSS (D₁ / V) (decayFactor k τ)) (D₂ / V) (decayFactor k τ) (n + 1) -
        peakSS (D₂ / V) (decayFactor k τ) =
      decayFactor k τ * (peakFrom (peakSS (D₁ / V) (decayFactor k τ)) (D₂ / V)
        (decayFactor k τ) n - peakSS (D₂ / V) (decayFactor k τ)) :=
  peakFrom_sub_peakSS_succ _ _ (decayFactor_ne_one hk hτ) n

/-- For `k > 0` and `τ > 0`: after a dose change at steady state from `D₁` to `D₂ ≠ D₁` (with the
same `V ≠ 0`), the change of the peak after `n` new doses, divided by the change from the old to
the new steady-state peak, is `1 - 2 ^ (-n τ / t½)`, the same law as when starting from zero. -/
theorem doseChange_fraction_pk {D₁ D₂ V k τ : ℝ} (hV : V ≠ 0) (h12 : D₁ ≠ D₂) (hk : 0 < k)
    (hτ : 0 < τ) (n : ℕ) :
    (peakFrom (peakSS (D₁ / V) (decayFactor k τ)) (D₂ / V) (decayFactor k τ) n -
          peakSS (D₁ / V) (decayFactor k τ)) /
        (peakSS (D₂ / V) (decayFactor k τ) - peakSS (D₁ / V) (decayFactor k τ)) =
      fractionAtTime k (n * τ) := by
  have h : D₁ / V ≠ D₂ / V := by
    intro h
    exact h12 (by field_simp at h; exact h)
  rw [doseChange_fraction (decayFactor_ne_one hk hτ) h, ssFraction, fractionAtTime,
    decayFactor_pow, decayFactor_eq_rpow hk.ne']

/-- For `k > 0` and `τ > 0`, after a dose change at steady state (starting from the old
steady-state peak) the peaks tend to the new steady-state peak. -/
theorem tendsto_doseChange_pk (D₁ D₂ V : ℝ) {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) :
    Tendsto (peakFrom (peakSS (D₁ / V) (decayFactor k τ)) (D₂ / V) (decayFactor k τ)) atTop
      (𝓝 (peakSS (D₂ / V) (decayFactor k τ))) :=
  tendsto_peakFrom _ _ (decayFactor_pos k τ).le (decayFactor_lt_one hk hτ)

end

end RepeatedDosing
