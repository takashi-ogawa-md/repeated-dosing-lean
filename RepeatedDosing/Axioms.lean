import Lean
import RepeatedDosing.Geometric
import RepeatedDosing.Bolus
import RepeatedDosing.Infusion
import RepeatedDosing.MichaelisMenten
import RepeatedDosing.Witnesses

/-!
# Axiom audit

Every theorem of the four main files is listed exactly once below (119 theorems:
50 in `Geometric.lean`, 46 in `Bolus.lean`, 8 in `Infusion.lean` and
15 in `MichaelisMenten.lean`). Each may depend only on `propext`, `Classical.choice` and
`Quot.sound` (so no unfinished proofs, no `Lean.ofReduceBool` and no extra axioms). These three are the
standard axioms used throughout Mathlib.

The check at the end of this file goes through the environment instead of this list: it collects
every declaration of the four main modules and of `RepeatedDosing.Witnesses` (skipping internal
names and the equation lemmas that Lean generates for definitions), and makes the build fail if any
theorem or definition uses another axiom, or if the number of theorems is not 119 in the main
modules and 54 in the witness module. (The check allows at most these three axioms; it does not
require every declaration to use all three.)
-/

open RepeatedDosing

/-! ## RepeatedDosing/Geometric.lean (50 theorems) -/
#print axioms peakOf_zero
#print axioms peakOf_succ
#print axioms peakOf_one
#print axioms peakOf_const
#print axioms peak_zero
#print axioms peak_succ
#print axioms peak_succ'
#print axioms peak_one
#print axioms peak_mul_left
#print axioms peak_eq
#print axioms peak_eq_peakSS_mul
#print axioms peakSS_sub_peak
#print axioms peakSS_fixed
#print axioms peakSS_pos
#print axioms peak_strictMono
#print axioms peak_lt_peakSS
#print axioms peak_le_peakSS
#print axioms tendsto_peak
#print axioms trough_eq
#print axioms trough_eq_troughSS_mul
#print axioms trough_strictMono
#print axioms trough_lt_troughSS
#print axioms tendsto_trough
#print axioms troughSS_eq
#print axioms peak_div_peakSS
#print axioms trough_div_troughSS
#print axioms fraction_indep_dose
#print axioms ssFraction_strictMono
#print axioms ssFraction_lt_one
#print axioms tendsto_ssFraction
#print axioms peakSS_eq_mul_accumulation
#print axioms accumulation_eq_div
#print axioms troughSS_eq_mul_accumulation
#print axioms one_le_accumulation
#print axioms one_lt_accumulation
#print axioms accumulation_strictMonoOn
#print axioms peakSS_div_troughSS
#print axioms peak_div_trough
#print axioms loading_peak
#print axioms loading_trough
#print axioms loading_eq_mul_accumulation
#print axioms loading_unique
#print axioms loading_iff
#print axioms peakOf_add
#print axioms peakOf_switch
#print axioms peakFrom_succ
#print axioms peakFrom_sub_peakSS
#print axioms peakFrom_sub_peakSS_succ
#print axioms doseChange_fraction
#print axioms tendsto_peakFrom

/-! ## RepeatedDosing/Bolus.lean (46 theorems) -/
#print axioms decayFactor_pos
#print axioms decayFactor_lt_one
#print axioms decayFactor_ne_one
#print axioms decayFactor_pow
#print axioms decayFactor_eq_rpow
#print axioms halfLife_pos
#print axioms decayFactor_halfLife
#print axioms mem_dosesGiven
#print axioms conc_eq
#print axioms conc_at_dose
#print axioms tendsto_conc_trough
#print axioms conc_jump
#print axioms conc_strictAntiOn
#print axioms peak_pk
#print axioms peak_pk_strictMono
#print axioms peak_pk_lt_peakSS
#print axioms tendsto_peak_pk
#print axioms trough_pk_strictMono
#print axioms trough_pk_lt_troughSS
#print axioms tendsto_trough_pk
#print axioms peak_div_peakSS_pk
#print axioms trough_div_troughSS_pk
#print axioms fraction_indep_dose_pk
#print axioms fractionAtTime_halfLives
#print axioms fractionAtTime_one_to_five
#print axioms fractionAtTime_strictMono
#print axioms le_fractionAtTime_iff
#print axioms ninety_percent_iff
#print axioms three_lt_log_ten_div_log_two
#print axioms three_halfLives_lt_ninety
#print axioms ninety_le_four_halfLives
#print axioms accumulation_pk
#print axioms accumulation_eq_rpow
#print axioms accumulation_halfLife
#print axioms accumulation_strictAntiOn
#print axioms one_lt_accumulation_pk
#print axioms loading_peak_pk
#print axioms loading_trough_pk
#print axioms loading_iff_pk
#print axioms loading_halfLife
#print axioms peakTroughRatio_pk
#print axioms peakTroughRatio_eq_of_same_halfLives
#print axioms peakTroughRatio_halfLife
#print axioms doseChange_contraction_pk
#print axioms doseChange_fraction_pk
#print axioms tendsto_doseChange_pk

/-! ## RepeatedDosing/Infusion.lean (8 theorems) -/
#print axioms infusionConc_zero
#print axioms hasDerivAt_infusionConc
#print axioms infusion_unique
#print axioms infusionConc_strictMono
#print axioms infusionConc_lt_infusionSS
#print axioms tendsto_infusionConc
#print axioms infusionConc_div_infusionSS
#print axioms infusion_ninety_percent_iff

/-! ## RepeatedDosing/MichaelisMenten.lean (15 theorems) -/
#print axioms mmElim_le
#print axioms mmElim_lt
#print axioms mmElim_eq_iff
#print axioms mmSS_pos
#print axioms mm_exists_steady_iff
#print axioms mm_const_solution
#print axioms mm_no_steady
#print axioms mmSS_strictMonoOn
#print axioms mmSS_strictConvexOn
#print axioms mmSS_superproportional
#print axioms mmSS_double
#print axioms tendsto_mmSS
#print axioms mm_strictMonoOn_of_le
#print axioms mm_lower_bound
#print axioms mm_tendsto_atTop

/-! ## Machine check over the whole environment -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checkModules (mods : List Name) : CommandElabM Nat := do
    let mut n : Nat := 0
    let mut bad : Array (Name × Array Name) := #[]
    for mod in mods do
      let some idx := env.getModuleIdx? mod | throwError m!"module {mod} not found"
      let some data := env.header.moduleData[idx.toNat]? | throwError m!"no data for {mod}"
      for name in data.constNames do
        if name.isInternal then continue
        -- equation lemmas generated for definitions (`peak.eq_1`, `peak.eq_def`, ...) are skipped
        let isEqn : Bool := match name with
          | .str p s => s.startsWith "eq_" && (env.find? p).any (fun c => c matches .defnInfo _)
          | _ => false
        if isEqn then continue
        let some info := env.find? name | continue
        let isThm := info matches .thmInfo _
        let isDef := info matches .defnInfo _
        if !(isThm || isDef) then continue
        if isThm then n := n + 1
        let axs ← liftCoreM (collectAxioms name)
        if axs.any (fun ax => !(allowed.contains ax)) then bad := bad.push (name, axs)
    if !bad.isEmpty then
      throwError m!"declarations with other axioms: {bad}"
    return n
  let nMain ← checkModules [`RepeatedDosing.Geometric, `RepeatedDosing.Bolus,
    `RepeatedDosing.Infusion, `RepeatedDosing.MichaelisMenten]
  if nMain != 119 then
    throwError m!"expected 119 theorems in the main modules, found {nMain}"
  let nWit ← checkModules [`RepeatedDosing.Witnesses]
  if nWit != 54 then
    throwError m!"expected 54 theorems in the witness module, found {nWit}"
  logInfo m!"{nMain} main theorems and {nWit} witness theorems checked: each uses at most propext, Classical.choice, Quot.sound"
