/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Burke

/-! # Level relabel -/

@[expose] public section

/-!
# Relabeling the upper stationary environment

Z, `eq:shifted-zero-temperature-limit`: remove the lowest Brownian path
and renumber the remaining levels. Iteration gives any upper environment.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY.R.LevelRelabel

/-- Remove the lowest path, as in Z, `eq:shifted-zero-temperature-limit`. -/
def dropEnvironment {n : ℕ} (B : Environment (n + 1)) : Environment n :=
  fun i => B i.succ

private theorem terminalEnvironment_one {n : ℕ} (B : Environment n) :
    terminalEnvironment 1 B = B := by
  funext i
  simp only [terminalEnvironment, one_smul, ite_self]

private theorem tail_dimension {n : ℕ} (i : Fin (n + 1)) :
    n - i.val = n + 1 - i.succ.val := by
  simp only [Fin.val_succ, Nat.add_sub_add_right]

private theorem jump_heq {m m' : ℕ} (hd : m = m')
    {γ : JumpTimes m} {γ' : JumpTimes m'} (hγ : HEq γ γ')
    {j : Fin (m + 1)} {j' : Fin (m' + 1)} (hj : j.val = j'.val) :
    jump γ j = jump γ' j' := by
  subst m'
  cases hγ
  cases Fin.ext hj
  rfl

/-- The Hamiltonian is preserved by removing the lowest level;
Z, `eq:H` and `eq:shifted-zero-temperature-limit`. -/
theorem H_drop {n : ℕ} (B : Environment (n + 1)) (x : ℝ)
    (i : Fin (n + 1)) :
    HEq (StationaryOCY.H (dropEnvironment B) x i)
      (StationaryOCY.H B x i.succ) := by
  -- The terminal evaluation and every bulk increment have the same labels.
  have hd := tail_dimension i
  apply Function.hfunext (congrArg JumpTimes hd)
  intro γ γ' hγ
  apply heq_of_eq
  unfold StationaryOCY.H
  apply congrArg₂ (· + ·)
  · rw [jump_heq hd hγ (j := Fin.last (n - i.val))
      (j' := Fin.last (n + 1 - i.succ.val)) hd]
    rfl
  · apply Fintype.sum_equiv (finCongr hd)
    intro j
    have hi : (⟨i.val + j.val, by omega⟩ : Fin (n + 1)).succ =
        ⟨i.succ.val + (finCongr hd j).val, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_succ, finCongr_apply, Fin.val_cast]
      omega
    change B _ _ - B _ _ = _
    rw [hi, jump_heq hd hγ (show j.succ.val = (finCongr hd j).succ.val from rfl),
      jump_heq hd hγ (show j.castSucc.val = (finCongr hd j).castSucc.val from rfl)]

private theorem energy_heq {m m' : ℕ} (hd : m = m')
    {f : JumpTimes m → ℝ} {g : JumpTimes m' → ℝ} (hf : HEq f g) :
    HEq (fun γ : closedSimplex m => f γ.val - jump γ.val (Fin.last m))
      (fun γ : closedSimplex m' => g γ.val - jump γ.val (Fin.last m')) := by
  subst m'
  cases hf
  rfl

private theorem range_eq_of_heq {A A' : Type} (hd : A = A')
    {f : A → ℝ} {g : A' → ℝ} (hf : HEq f g) : range f = range g := by
  subst A'
  cases hf
  rfl

private theorem partition_eq_of_heq {m m' : ℕ} (hd : m = m')
    {f : JumpTimes m → ℝ} {g : JumpTimes m' → ℝ} (hf : HEq f g)
    (β : PositiveReal)
    (_ : Integrable (fun γ => Real.exp (β.val * f γ)) (reference β m)) :
    normalization β m * (∫ γ, Real.exp (β.val * f γ) ∂reference β m) =
      normalization β m' * (∫ γ, Real.exp (β.val * g γ) ∂reference β m') := by
  subst m'
  cases hf
  rfl

private theorem integral_domain_iff_of_heq {m m' : ℕ} (hd : m = m')
    {f : JumpTimes m → ℝ} {g : JumpTimes m' → ℝ} (hf : HEq f g)
    (β : PositiveReal) :
    (Integrable (fun γ => Real.exp (β.val * f γ)) (reference β m) ∧
      0 < normalization β m * (∫ γ, Real.exp (β.val * f γ) ∂reference β m)) ↔
    (Integrable (fun γ => Real.exp (β.val * g γ)) (reference β m') ∧
      0 < normalization β m' * (∫ γ, Real.exp (β.val * g γ) ∂reference β m')) := by
  subst m'
  cases hf
  rfl

/-- The last-passage energy is preserved by the same relabeling;
Z, `eq:BLPP-value` and `eq:shifted-zero-temperature-limit`. -/
theorem last_passage_energy_drop {n : ℕ} (B : Environment (n + 1)) (x : ℝ)
    (i : Fin (n + 1)) :
    HEq (lastPassageEnergy (dropEnvironment B) x i)
      (lastPassageEnergy B x i.succ) := by
  exact energy_heq (tail_dimension i) (H_drop B x i)

/-- The upper environment retains every integral and supremum guard;
Z, `eq:shifted-zero-temperature-limit`. -/
theorem domain_drop {n : ℕ} (M : R.Model 1 (n + 1)) :
    zero_temperature_domain 1 (dropEnvironment M.val) := by
  have hM : (∀ β : PositiveReal, integral_domain β M.val) ∧
      last_passage_domain M.val := by
    simpa only [zero_temperature_domain, terminalEnvironment_one] using M.property
  rw [zero_temperature_domain, terminalEnvironment_one]
  constructor
  · intro β x i
    -- The reference dimension and the partition integral are unchanged.
    exact (integral_domain_iff_of_heq (tail_dimension i) (H_drop M.val x i) β).mpr
      (hM.1 β x i.succ)
  · intro x i
    rw [range_eq_of_heq (congrArg (fun m => ↥(closedSimplex m)) (tail_dimension i))
      (last_passage_energy_drop M.val x i)]
    exact hM.2 x i.succ

/-- Restrict the common-domain model to its upper levels;
Z, `eq:shifted-zero-temperature-limit`. -/
def dropModel {n : ℕ} (M : R.Model 1 (n + 1)) : R.Model 1 n :=
  ⟨dropEnvironment M.val, domain_drop M⟩

/-- Relabeling is measurable on the common model domain;
Z, `eq:shifted-zero-temperature-limit`. -/
theorem measurable_dropModel (n : ℕ) :
    Measurable (dropModel : R.Model 1 (n + 1) → R.Model 1 n) := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun i =>
    (measurable_pi_apply i.succ).comp measurable_subtype_coe

/-- Relabeling preserves the free-energy profile at every upper level;
Z, `eq:Z` and `eq:shifted-zero-temperature-limit`. -/
theorem free_energy_drop {n : ℕ} (M : R.Model 1 (n + 1)) (β : PositiveReal)
    (x : ℝ) (i : Fin (n + 1)) :
    StationaryOCY.F (atTemperature (dropModel M) β) x i =
      StationaryOCY.F (atTemperature M β) x i.succ := by
  -- Equality is inside the actual positive integral domain on both sides.
  simp only [StationaryOCY.F, StationaryOCY.Z, atTemperature, dropModel,
    terminalEnvironment_one, weight]
  have hi := ((dropModel M).property.1 β x i).1
  simp only [terminalEnvironment_one, dropModel] at hi
  exact congrArg (fun z => β.val⁻¹ * Real.log z)
    (partition_eq_of_heq (tail_dimension i) (H_drop M.val x i) β hi)

/-- Relabeling preserves the last-passage profile at every upper level;
Z, `eq:BLPP-value` and `eq:shifted-zero-temperature-limit`. -/
theorem last_passage_drop {n : ℕ} (M : R.Model 1 (n + 1))
    (x : ℝ) (i : Fin (n + 1)) :
    StationaryOCY.L (atZero (dropModel M)) x i =
      StationaryOCY.L (atZero M) x i.succ := by
  simp only [StationaryOCY.L, atZero, dropModel, terminalEnvironment_one]
  rw [range_eq_of_heq (congrArg (fun m => ↥(closedSimplex m)) (tail_dimension i))
    (last_passage_energy_drop M.val x i)]

/-- The whole compact uniform error is invariant under level relabeling;
Z, `eq:shifted-zero-temperature-limit`. -/
theorem uniform_error_drop {n : ℕ} (M : R.Model 1 (n + 1))
    (β : PositiveReal) (i : Fin (n + 1)) (J : Set ℝ) :
    uniformError (dropModel M) β i J = uniformError M β i.succ J := by
  simp only [uniformError, StationaryOneLevel.compactError,
    free_energy_drop, last_passage_drop]

/-- The terminal error vanishes identically, including the zero-level model;
Z, `eq:top`, `eq:BLPP-value`, and `eq:shifted-zero-temperature-limit`. -/
theorem uniform_error_terminal {n : ℕ} (M : R.Model 1 n)
    (β : PositiveReal) (J : Set ℝ) :
    uniformError M β (Fin.last n) J = 0 := by
  unfold uniformError StationaryOneLevel.compactError
  simp only [(terminal_level_provider _ _).2.1,
    lpp_terminal_level_provider, atTemperature, atZero, sub_self,
    abs_zero, ENNReal.ofReal_zero]
  exact le_antisymm (iSup_le fun _ => le_rfl) bot_le

/-- The full joint environment law is pushed forward by deleting its bottom
coordinate; Z, `eq:shifted-zero-temperature-limit`. -/
theorem joint_environment_law_drop {n : ℕ} (P : Measure (R.Model 1 (n + 1))) :
    (P.map dropModel).map Subtype.val =
      P.map (fun M i => M.val i.succ) := by
  rw [Measure.map_map measurable_subtype_coe (measurable_dropModel n)]
  rfl

/-- Each retained path remains Brownian under the relabeled law;
Z, `eq:shifted-zero-temperature-limit`. -/
theorem brownian_drop {n : ℕ} (P : Measure (R.Model 1 (n + 1)))
    [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) :
    ∀ i, IsTwoSidedBrownianReal (fun M : R.Model 1 n => M.val i)
      (P.map dropModel) := by
  intro i
  have he : Measurable (fun M : R.Model 1 n => M.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have hid : IdentDistrib (fun M : R.Model 1 (n + 1) => M.val i.succ)
      (fun M : R.Model 1 n => M.val i) P (P.map dropModel) := by
    refine ⟨((measurable_pi_apply i.succ).comp measurable_subtype_coe).aemeasurable,
      ((measurable_pi_apply i).comp measurable_subtype_coe).aemeasurable, ?_⟩
    rw [Measure.map_map he (measurable_dropModel n)]
    rfl
  -- Transport the continuous-path law, not just separate time marginals.
  exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider _ _).mpr
    (brownian_drift_of_identDistrib
      ((isTwoSidedBrownianReal_iff_drift_one_zero_provider _ _).mp (hB i.succ)) hid)

/-- Deleting a coordinate preserves the joint independence of all retained
paths; Z, `eq:shifted-zero-temperature-limit`. -/
theorem independent_drop {n : ℕ} (P : Measure (R.Model 1 (n + 1)))
    [IsProbabilityMeasure P]
    (hind : iIndepFun (fun i M => M.val i) P) :
    iIndepFun (fun i (M : R.Model 1 n) => M.val i) (P.map dropModel) := by
  -- Restrict the independent family, then identify its joint pushforward.
  have hi := hind.precomp (g := Fin.succ) (Fin.succ_injective _)
  have hm := measurable_dropModel n
  have he (i : Fin (n + 1)) : Measurable (fun M : R.Model 1 n => M.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (he i).aemeasurable)).mpr
  rw [Measure.map_map (show Measurable (fun M : R.Model 1 n => fun i => M.val i)
    from Measurable.of_eval he) hm]
  simp_rw [Measure.map_map (he _) hm]
  exact hi.map_fun_eq_pi_map (fun i =>
    ((measurable_pi_apply i.succ).comp measurable_subtype_coe).aemeasurable)

end PathLaws.StationaryOCY.R.LevelRelabel

end
