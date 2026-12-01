module

public import Mathlib

/-!
# Layer A: repeated dosing as a geometric series

This file is the abstract layer of the library. It knows nothing about exponentials,
volumes or half-lives: a dose raises the concentration by an amount `a` (in the
pharmacokinetic layer, `a = D / V`), and over one dosing interval the concentration is
multiplied by a factor `r` (in the pharmacokinetic layer, `r = exp (-k τ)`). The model case is
`a > 0` and `0 ≤ r < 1` (and `0 < r` for the strict statements), but many identities need only
`r ≠ 1`. Names such as "steady-state peak" (`peakSS`), "steady-state trough" (`troughSS`),
"fraction of steady state" (`ssFraction`) and "accumulation factor" (`accumulation`) refer to
these formulas; they have their pharmacokinetic meaning only for `0 ≤ r < 1`. Each docstring
states the hypotheses of its theorem; the Lean statement is the authoritative, complete claim.

Indexing convention: `peak a r n` is the concentration just after the `n`-th dose, so
`peak a r 0 = 0` (nothing given yet), `peak a r 1 = a`, `peak a r 2 = a + r a`, and so on.
`trough a r n = r * peak a r n` is the concentration at the end of the `n`-th interval, just
before dose `n + 1`. `peak a r 0 = 0` and `trough a r 0 = 0` are conventions for "no dose given
yet", not a peak or trough of an actual dose.

For general dose sequences (loading dose, change of maintenance dose), `peakOf d r n` is the
concentration just after the `n`-th dose when the `j`-th dose (counted from `j = 0`) raises the
concentration by `d j`; it is defined literally as a superposition (sum over all doses given so
far, each multiplied by `r` once for every interval that has elapsed since it was given).
-/

open Finset Filter Topology

namespace RepeatedDosing

@[expose] public noncomputable section

/-! ## Definitions -/

/-- Concentration just after the `n`-th dose for a general dose sequence `d`
(dose number `j`, counted from `0`, raises the concentration by `d j`): the superposition
of all doses given so far, the `j`-th one having decayed over `n - 1 - j` intervals. -/
def peakOf (d : ℕ → ℝ) (r : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, d j * r ^ (n - 1 - j)

/-- Concentration just after the `n`-th dose with the same dose every time:
the sum over the doses given so far, `a * r ^ j` for the dose given `j` intervals ago. -/
def peak (a r : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, a * r ^ j

/-- Concentration just before the next dose (end of the `n`-th interval):
the peak after one more interval of decay. -/
def trough (a r : ℝ) (n : ℕ) : ℝ :=
  r * peak a r n

/-- The formula `a / (1 - r)`. For `0 ≤ r < 1` it is the steady-state peak, the limit of the
peaks (`tendsto_peak`). For `r = 1` the value `0` comes from the division convention `x / 0 = 0`
and has no meaning. -/
def peakSS (a r : ℝ) : ℝ :=
  a / (1 - r)

/-- The formula `r * a / (1 - r)` (`r` times `peakSS`). For `0 ≤ r < 1` it is the steady-state
trough, the limit of the troughs (`tendsto_trough`); for `r = 1` the value `0` has no meaning. -/
def troughSS (a r : ℝ) : ℝ :=
  r * peakSS a r

/-- The formula `1 - r ^ n`. For `a ≠ 0` and `r ≠ 1` it is the ratio of the peak after `n` doses
to `peakSS` (`peak_div_peakSS`); it is a fraction of steady state in the usual sense for
`0 ≤ r < 1`. -/
def ssFraction (r : ℝ) (n : ℕ) : ℝ :=
  1 - r ^ n

/-- The formula `1 / (1 - r)`. For `0 ≤ r < 1` it is the accumulation factor, the ratio of the
steady-state peak to the single-dose peak `a` (for `a ≠ 0`, `accumulation_eq_div`). For `r = 1`
the value `0` comes from the division convention and has no meaning. -/
def accumulation (r : ℝ) : ℝ :=
  1 / (1 - r)

/-- Dose sequence with a different first dose: `L` for the first dose, `a` for every later dose. -/
def loadingSeq (L a : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then L else a

/-- Peak just after the `n`-th new dose when the concentration just after the last dose of the
old regimen was `c₀` and every new dose raises the concentration by `a`
(the first new dose is given one interval after the last old dose; the old contribution has
decayed over `n` intervals). -/
def peakFrom (c₀ a r : ℝ) (n : ℕ) : ℝ :=
  c₀ * r ^ n + peak a r n

/-- Dose sequence that switches from `a₁` (first `m` doses) to `a₂` (all later doses). -/
def switchSeq (m : ℕ) (a₁ a₂ : ℝ) (j : ℕ) : ℝ :=
  if j < m then a₁ else a₂

/-! ## Superposition and the closed form -/

/-- With no dose given, the concentration is zero. -/
@[simp] theorem peakOf_zero (d : ℕ → ℝ) (r : ℝ) : peakOf d r 0 = 0 := by
  simp [peakOf]

/-- One more dose: the previous peak decays over one interval and the new dose is added. -/
theorem peakOf_succ (d : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    peakOf d r (n + 1) = r * peakOf d r n + d n := by
  unfold peakOf
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj : j < n := mem_range.mp hj
    have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
    rw [this, pow_succ]
    ring
  · simp

/-- Just after the first dose, the concentration is the step `d 0` added by that dose. -/
@[simp] theorem peakOf_one (d : ℕ → ℝ) (r : ℝ) : peakOf d r 1 = d 0 := by
  simp [peakOf]

/-- Superposition with a constant dose: summing over the doses by their number `j`
(`peakOf`, the `j`-th dose having decayed over `n - 1 - j` intervals) or by the number of
intervals elapsed since each dose was given (`peak`) gives the same result. -/
theorem peakOf_const (a r : ℝ) (n : ℕ) : peakOf (fun _ => a) r n = peak a r n := by
  unfold peakOf peak
  exact sum_range_reflect (fun j => a * r ^ j) n

/-- With no dose given, the concentration is zero. -/
@[simp] theorem peak_zero (a r : ℝ) : peak a r 0 = 0 := by
  simp [peak]

/-- One more dose adds the contribution `a * r ^ n` of the oldest dose to the sum. -/
theorem peak_succ (a r : ℝ) (n : ℕ) : peak a r (n + 1) = peak a r n + a * r ^ n := by
  simp [peak, sum_range_succ]

/-- One more dose: the previous peak decays over one interval and a new dose is added. -/
theorem peak_succ' (a r : ℝ) (n : ℕ) : peak a r (n + 1) = r * peak a r n + a := by
  rw [← peakOf_const, ← peakOf_const, peakOf_succ]

/-- The first peak is the single-dose peak. -/
@[simp] theorem peak_one (a r : ℝ) : peak a r 1 = a := by
  simp [peak]

/-- The peak is proportional to the dose. -/
theorem peak_mul_left (c a r : ℝ) (n : ℕ) : peak (c * a) r n = c * peak a r n := by
  simp [peak, mul_sum, mul_assoc]

/-- Closed form of the superposition sum for `r ≠ 1`: `peak a r n = a (1 - r ^ n) / (1 - r)`. -/
theorem peak_eq (a : ℝ) {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    peak a r n = a * (1 - r ^ n) / (1 - r) := by
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  unfold peak
  rw [← mul_sum, geom_sum_eq hr]
  field_simp
  ring

/-- For `r ≠ 1`, the peak after `n` doses is `1 - r ^ n` times `peakSS a r` (a fraction of the
steady-state peak when `0 ≤ r < 1`). -/
theorem peak_eq_peakSS_mul (a : ℝ) {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    peak a r n = peakSS a r * (1 - r ^ n) := by
  rw [peak_eq a hr, peakSS]
  ring

/-- For `r ≠ 1`, the signed difference between `peakSS a r` and the peak after `n` doses is
`r ^ n` times `peakSS a r`. -/
theorem peakSS_sub_peak (a : ℝ) {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    peakSS a r - peak a r n = peakSS a r * r ^ n := by
  rw [peak_eq_peakSS_mul a hr]
  ring

/-- For `r ≠ 1`, `peakSS a r` is a fixed point of "decay over one interval, then give a dose". -/
theorem peakSS_fixed (a : ℝ) {r : ℝ} (hr : r ≠ 1) : r * peakSS a r + a = peakSS a r := by
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  unfold peakSS
  field_simp
  ring

/-- For a positive step `a > 0` and `r < 1`, the steady-state peak is positive. -/
theorem peakSS_pos {a r : ℝ} (ha : 0 < a) (hr1 : r < 1) : 0 < peakSS a r :=
  div_pos ha (by linarith)

/-! ## Peaks: increase, bound, limit -/

/-- For `a > 0` and `r > 0`, each dose gives a higher peak than the one before: the peaks
strictly increase with the number of doses. -/
theorem peak_strictMono {a r : ℝ} (ha : 0 < a) (hr0 : 0 < r) : StrictMono (peak a r) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [peak_succ]
  have : 0 < a * r ^ n := mul_pos ha (pow_pos hr0 n)
  linarith

/-- For `a > 0` and `0 < r < 1`, every peak is strictly below the steady-state peak: it is not
reached in finitely many doses. -/
theorem peak_lt_peakSS {a r : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    peak a r n < peakSS a r := by
  have h := peakSS_sub_peak a hr1.ne n
  have : 0 < peakSS a r * r ^ n := mul_pos (peakSS_pos ha hr1) (pow_pos hr0 n)
  linarith

/-- With `a ≥ 0` and `0 ≤ r < 1` the peaks are at most the steady-state peak (equality needs
`a = 0`, or `r = 0`, when nothing is left of a dose at the next one). -/
theorem peak_le_peakSS {a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    peak a r n ≤ peakSS a r := by
  have h := peakSS_sub_peak a hr1.ne n
  have : 0 ≤ peakSS a r * r ^ n :=
    mul_nonneg (div_nonneg ha (by linarith)) (pow_nonneg hr0 n)
  linarith

/-- For `0 ≤ r < 1`, the peaks approach the steady-state peak as the number of doses grows. -/
theorem tendsto_peak (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (peak a r) atTop (𝓝 (peakSS a r)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h2 : Tendsto (fun n : ℕ => peakSS a r * (1 - r ^ n)) atTop
      (𝓝 (peakSS a r * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub h)
  rw [sub_zero, mul_one] at h2
  refine h2.congr fun n => ?_
  rw [peak_eq_peakSS_mul a hr1.ne]

/-! ## Troughs -/

/-- Closed form of the trough after `n` doses for `r ≠ 1`: `r a (1 - r ^ n) / (1 - r)`. -/
theorem trough_eq (a : ℝ) {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    trough a r n = r * a * (1 - r ^ n) / (1 - r) := by
  rw [trough, peak_eq a hr]
  ring

/-- For `r ≠ 1`, the trough after `n` doses is `1 - r ^ n` times `troughSS a r`. -/
theorem trough_eq_troughSS_mul (a : ℝ) {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    trough a r n = troughSS a r * (1 - r ^ n) := by
  rw [trough, troughSS, peak_eq_peakSS_mul a hr]
  ring

/-- For `a > 0` and `r > 0`, the troughs strictly increase with the number of doses. -/
theorem trough_strictMono {a r : ℝ} (ha : 0 < a) (hr0 : 0 < r) : StrictMono (trough a r) :=
  fun _ _ h => mul_lt_mul_of_pos_left (peak_strictMono ha hr0 h) hr0

/-- For `a > 0` and `0 < r < 1`, the troughs stay strictly below the steady-state trough. -/
theorem trough_lt_troughSS {a r : ℝ} (ha : 0 < a) (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    trough a r n < troughSS a r :=
  mul_lt_mul_of_pos_left (peak_lt_peakSS ha hr0 hr1 n) hr0

/-- For `0 ≤ r < 1`, the troughs approach the steady-state trough `r * peakSS`. -/
theorem tendsto_trough (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (trough a r) atTop (𝓝 (troughSS a r)) :=
  (tendsto_peak a hr0 hr1).const_mul r

/-- The formula `troughSS a r` written out: `r * a / (1 - r)` (the definition, restated; it holds
for every `a` and `r`). -/
theorem troughSS_eq (a r : ℝ) : troughSS a r = r * a / (1 - r) := by
  rw [troughSS, peakSS]
  ring

/-! ## Fraction of steady state -/

/-- For `a ≠ 0` and `r ≠ 1`, after `n` doses the peak divided by `peakSS a r` is
`ssFraction r n = 1 - r ^ n`. -/
theorem peak_div_peakSS {a r : ℝ} (ha : a ≠ 0) (hr : r ≠ 1) (n : ℕ) :
    peak a r n / peakSS a r = ssFraction r n := by
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hP : peakSS a r ≠ 0 := div_ne_zero ha h2
  rw [peak_eq_peakSS_mul a hr, ssFraction]
  field_simp

/-- For `a ≠ 0`, `r ≠ 0` and `r ≠ 1`, the trough after `n` doses divided by `troughSS a r` is the
same `1 - r ^ n` as for the peaks. -/
theorem trough_div_troughSS {a r : ℝ} (ha : a ≠ 0) (hr0 : r ≠ 0) (hr : r ≠ 1) (n : ℕ) :
    trough a r n / troughSS a r = ssFraction r n := by
  rw [trough, troughSS, mul_div_mul_left _ _ hr0, peak_div_peakSS ha hr]

/-- The ratio of the peak after `n` doses to `peakSS` does not depend on the step: two regimens
with the same interval decay factor `r ≠ 1` and nonzero steps `a` and `b` have the same ratio
`1 - r ^ n` after the same number of doses. It is a fraction of steady state in the usual sense
when `0 ≤ r < 1` (for `r = 2` and `n = 1` the ratio is `-1`). -/
theorem fraction_indep_dose {a b r : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 1) (n : ℕ) :
    peak a r n / peakSS a r = peak b r n / peakSS b r := by
  rw [peak_div_peakSS ha hr, peak_div_peakSS hb hr]

/-- For `0 < r < 1`, the formula `ssFraction r n` increases strictly with the number of doses. -/
theorem ssFraction_strictMono {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : StrictMono (ssFraction r) :=
  fun _ _ h => sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ hr0 hr1 h) 1

/-- For `r > 0`, the formula `ssFraction r n` is below one for every `n`. For `0 < r < 1` and
`a ≠ 0` this means that the steady-state peak is not reached exactly after finitely many doses
(with `r = 0` it is reached at the first dose). -/
theorem ssFraction_lt_one {r : ℝ} (hr0 : 0 < r) (n : ℕ) : ssFraction r n < 1 := by
  have := pow_pos hr0 n
  unfold ssFraction
  linarith

/-- For `0 ≤ r < 1`, the formula `ssFraction r n` tends to one. -/
theorem tendsto_ssFraction {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (ssFraction r) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_sub (1 : ℝ)
  rw [sub_zero] at h
  exact h

/-! ## Accumulation factor -/

/-- `peakSS a r` is the single-dose peak `a` multiplied by the accumulation factor (an identity of
the formulas, for every `a` and `r`). -/
theorem peakSS_eq_mul_accumulation (a r : ℝ) : peakSS a r = a * accumulation r := by
  rw [peakSS, accumulation]
  ring

/-- For `a ≠ 0`, the accumulation factor is the ratio of `peakSS a r` to the single-dose
peak `a`. -/
theorem accumulation_eq_div {a : ℝ} (ha : a ≠ 0) (r : ℝ) : accumulation r = peakSS a r / a := by
  rw [peakSS_eq_mul_accumulation]
  field_simp

/-- `troughSS a r` is the single-dose trough `r a` multiplied by the same accumulation factor (an
identity of the formulas, for every `a` and `r`). -/
theorem troughSS_eq_mul_accumulation (a r : ℝ) : troughSS a r = r * a * accumulation r := by
  rw [troughSS, peakSS_eq_mul_accumulation]
  ring

/-- For `0 ≤ r < 1`, the accumulation factor is at least one. -/
theorem one_le_accumulation {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 1 ≤ accumulation r := by
  rw [accumulation, le_div_iff₀ (by linarith)]
  linarith

/-- With `0 < r < 1` the accumulation factor is strictly greater than one. -/
theorem one_lt_accumulation {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 < accumulation r := by
  rw [accumulation, lt_div_iff₀ (by linarith)]
  linarith

/-- On `r < 1`, the formula `accumulation r = 1 / (1 - r)` increases strictly with `r`; for
`0 ≤ r < 1`, where it is the accumulation factor, this means that the more of a dose is left
at the next dose, the more the drug accumulates. -/
theorem accumulation_strictMonoOn : StrictMonoOn accumulation (Set.Iio 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Iio] at hx hy
  unfold accumulation
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-! ## Peak-to-trough ratio -/

/-- For `a ≠ 0`, `r ≠ 0` and `r ≠ 1`, the steady-state peak-to-trough ratio is `1 / r`. -/
theorem peakSS_div_troughSS {a r : ℝ} (ha : a ≠ 0) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    peakSS a r / troughSS a r = 1 / r := by
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  rw [troughSS, peakSS]
  field_simp

/-- For `r ≠ 0` and a nonzero peak `peak a r n ≠ 0` (so `n ≥ 1`; for example `a > 0`, `r > 0`
and `n ≥ 1`), the peak-to-trough ratio after the `n`-th dose is `1 / r`, not only at steady
state. -/
theorem peak_div_trough {a r : ℝ} (hr0 : r ≠ 0) {n : ℕ} (hp : peak a r n ≠ 0) :
    peak a r n / trough a r n = 1 / r := by
  rw [trough]
  field_simp

/-! ## Loading dose -/

/-- For `r ≠ 1`: with the loading dose `L = a / (1 - r)` (`peakSS a r`) followed by maintenance
doses `a`, every peak (`n ≥ 1`) is exactly `peakSS a r`. -/
theorem loading_peak {a r L : ℝ} (hr : r ≠ 1) (hL : L = peakSS a r) {n : ℕ} (hn : 1 ≤ n) :
    peakOf (loadingSeq L a) r n = peakSS a r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [loadingSeq, hL]
    · rw [peakOf_succ, ih hpos]
      have : loadingSeq L a n = a := by simp [loadingSeq, hpos.ne']
      rw [this, peakSS_fixed a hr]

/-- For `r ≠ 1`, with the same loading dose every trough (`n ≥ 1`) is exactly
`troughSS a r`. -/
theorem loading_trough {a r L : ℝ} (hr : r ≠ 1) (hL : L = peakSS a r) {n : ℕ} (hn : 1 ≤ n) :
    r * peakOf (loadingSeq L a) r n = troughSS a r := by
  rw [loading_peak hr hL hn, troughSS]

/-- The loading dose `peakSS a r` is the maintenance dose `a` multiplied by the accumulation
factor (an identity of the formulas, for every `a` and `r`; it is a loading dose for `r ≠ 1`,
`loading_peak`). -/
theorem loading_eq_mul_accumulation (a r : ℝ) : peakSS a r = a * accumulation r :=
  peakSS_eq_mul_accumulation a r

/-- Uniqueness (for `r ≠ 1`): when the second dose is `a`, if the first two peaks are equal, the
first dose must be the loading dose `a / (1 - r)`. -/
theorem loading_unique {a r L : ℝ} (hr : r ≠ 1)
    (h : peakOf (loadingSeq L a) r 2 = peakOf (loadingSeq L a) r 1) : L = peakSS a r := by
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [peakOf_succ, peakOf_one] at h
  simp only [loadingSeq, one_ne_zero, ite_false, ite_true] at h
  rw [peakSS, eq_div_iff h2]
  linarith

/-- For `r ≠ 1`: when every later dose is the maintenance dose `a`, a first dose `L` makes every
peak the same if and only if it is the loading dose `a / (1 - r)`; the common value is then
`peakSS a r`. -/
theorem loading_iff {a r L : ℝ} (hr : r ≠ 1) :
    (∀ n, 1 ≤ n → peakOf (loadingSeq L a) r n = peakOf (loadingSeq L a) r 1) ↔
      L = peakSS a r := by
  constructor
  · intro h
    exact loading_unique hr (h 2 (by norm_num))
  · intro hL n hn
    rw [loading_peak hr hL hn, loading_peak hr hL le_rfl]

/-! ## Change of the maintenance dose -/

/-- Superposition splits at any dose: the peak after `m + n` doses is the peak after `m` doses
decayed over `n` intervals, plus the peak produced by the next `n` doses alone. -/
theorem peakOf_add (d : ℕ → ℝ) (r : ℝ) (m n : ℕ) :
    peakOf d r (m + n) = peakOf d r m * r ^ n + peakOf (fun j => d (m + j)) r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, peakOf_succ, ih, peakOf_succ, pow_succ]
    ring

/-- After `m` doses `a₁` and then `n` doses `a₂`, the peak is the old peak decayed over `n`
intervals plus the peak of the new regimen alone (any finite `m`; the old regimen need not be at
steady state). -/
theorem peakOf_switch (m n : ℕ) (a₁ a₂ r : ℝ) :
    peakOf (switchSeq m a₁ a₂) r (m + n) = peakFrom (peak a₁ r m) a₂ r n := by
  rw [peakOf_add, peakFrom, ← peakOf_const a₂, ← peakOf_const a₁]
  congr 1
  · congr 1
    unfold peakOf
    refine sum_congr rfl fun j hj => ?_
    simp [switchSeq, mem_range.mp hj]
  · congr 1
    funext j
    simp [switchSeq]

/-- The recursion for the new regimen: decay over one interval, then add the new dose. -/
theorem peakFrom_succ (c₀ a r : ℝ) (n : ℕ) :
    peakFrom c₀ a r (n + 1) = r * peakFrom c₀ a r n + a := by
  rw [peakFrom, peakFrom, peak_succ', pow_succ]
  ring

/-- After a change of maintenance dose, the signed difference between the peak and the new
steady-state peak is `r ^ n` times the initial difference, whatever the starting peak `c₀`
(only `r ≠ 1` is assumed). -/
theorem peakFrom_sub_peakSS (c₀ a : ℝ) {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    peakFrom c₀ a r n - peakSS a r = r ^ n * (c₀ - peakSS a r) := by
  rw [peakFrom, peak_eq_peakSS_mul a hr]
  ring

/-- The signed difference from the new steady-state peak is multiplied by exactly `r` per
interval (so its absolute value shrinks when `0 ≤ r < 1`, unless it is `0`; only `r ≠ 1` is
assumed here). -/
theorem peakFrom_sub_peakSS_succ (c₀ a : ℝ) {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    peakFrom c₀ a r (n + 1) - peakSS a r = r * (peakFrom c₀ a r n - peakSS a r) := by
  rw [peakFrom_sub_peakSS c₀ a hr, peakFrom_sub_peakSS c₀ a hr, pow_succ]
  ring

/-- Switching the maintenance dose at steady state from `a₁` to `a₂` (with `a₁ ≠ a₂` and
`r ≠ 1`): after `n` new doses the signed change of the peak so far, divided by the change from
the old to the new steady-state peak, equals `1 - r ^ n`. It is the fraction of the change
completed in the usual sense when `0 ≤ r < 1` (for `r = 2` and `n = 1` the ratio is `-1`). -/
theorem doseChange_fraction {a₁ a₂ r : ℝ} (hr : r ≠ 1) (h12 : a₁ ≠ a₂) (n : ℕ) :
    (peakFrom (peakSS a₁ r) a₂ r n - peakSS a₁ r) / (peakSS a₂ r - peakSS a₁ r) =
      ssFraction r n := by
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hne : peakSS a₂ r - peakSS a₁ r ≠ 0 := by
    unfold peakSS
    rw [← sub_div]
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm h12)) h2
  have key : peakFrom (peakSS a₁ r) a₂ r n - peakSS a₁ r =
      (1 - r ^ n) * (peakSS a₂ r - peakSS a₁ r) := by
    have := peakFrom_sub_peakSS (peakSS a₁ r) a₂ hr n
    linear_combination this
  rw [key, ssFraction, mul_div_assoc, div_self hne, mul_one]

/-- For `0 ≤ r < 1`, after a dose change (from any starting peak `c₀`) the peaks tend to the new
steady-state peak. -/
theorem tendsto_peakFrom (c₀ a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (peakFrom c₀ a r) atTop (𝓝 (peakSS a r)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const c₀
  have h2 := (tendsto_peak a hr0 hr1).add h
  rw [zero_mul, add_zero] at h2
  refine h2.congr fun n => ?_
  rw [peakFrom]
  ring

end

end RepeatedDosing
