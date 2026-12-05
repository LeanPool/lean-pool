/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109GapWitnesses
public import LeanPool.WeightedClockIdentifiability.Headline.C109BranchPolynomial

/-! The exact small anchor and mixed residuals give separate positive
point witnesses for every corresponding finite branch guard. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109LocalWitnessLift
open C109SubdivisionTransfer C109PhysicalReadout C109AnchorSeed C109SmallSeed
open C109BranchGuards C109BranchPolynomial

namespace C109LocalBranchWitnesses

noncomputable section

variable {n : ℕ}

/-- Read the three anchor columns with the candidate pair orientations. -/
def anchorBlock (ab ac bc : Bool) (V : Values 2) (i k : Fin 3) : ℝ :=
  if hasSwap ab ac bc i k then V.2.2 (.inl k) (.inl i) else V.2.2 (.inl i) (.inl k)

/-- Exact cleared anchor residual in the local data. -/
def anchor (ab ac bc : Bool) (V : Values 2) : ℝ :=
  let X := anchorBlock ab ac bc V
  let C := fun i ↦ X i 1 - X i 2
  let R := fun i ↦ X i 0 - X i 2
  (C 0 * R 1 - C 1 * R 0) ^ 2 + (C 0 * R 2 - C 2 * R 0) ^ 2

/-- Read an entry from either direction of a mixed pair. -/
def mixed (V : Values 2) (i : Fin 2) (k : Fin 3) (fl : Bool) : ℝ :=
  if fl then V.2.2 (.inl k) (.inr i) else V.2.2 (.inr i) (.inl k)

/-- The (B1) row-(e) mixed residual, with the true surviving anchor block. -/
def mixedGuard (i : Fin 2) (af bf cf : Bool) (V : Values 2) : ℝ :=
  let α := V.2.2 a b - V.2.2 a c
  let β := V.2.2 a a - V.2.2 a c
  α * (mixed V i 0 af - mixed V i 2 cf) - (mixed V i 1 bf - mixed V i 2 cf) * β

private theorem Z_continuous (i k : Scope 2) : Continuous (fun V : Values 2 ↦ V.2.2 i k) :=
  (continuous_apply_apply i k).comp continuous_snd.snd

private theorem anchorBlock_continuous (ab ac bc : Bool) (i k : Fin 3) :
    Continuous (fun V : Values 2 ↦ anchorBlock ab ac bc V i k) := by
  unfold anchorBlock
  split_ifs <;> apply Z_continuous

theorem anchor_continuous (ab ac bc : Bool) : Continuous (anchor ab ac bc) := by
  let C := fun i ↦ (anchorBlock_continuous ab ac bc i 1).sub (anchorBlock_continuous ab ac bc i 2)
  let R := fun i ↦ (anchorBlock_continuous ab ac bc i 0).sub (anchorBlock_continuous ab ac bc i 2)
  exact (((C 0).mul (R 1)).sub ((C 1).mul (R 0))).pow 2 |>.add
    ((((C 0).mul (R 2)).sub ((C 2).mul (R 0))).pow 2)

private theorem mixed_continuous (i : Fin 2) (k : Fin 3) (b : Bool) :
    Continuous (fun V : Values 2 ↦ mixed V i k b) := by
  unfold mixed
  split_ifs <;> apply Z_continuous

theorem mixedGuard_continuous (i : Fin 2) (af bf cf : Bool) : Continuous (mixedGuard i af bf cf) :=
  (((Z_continuous a b).sub (Z_continuous a c)).mul
    ((mixed_continuous i 0 af).sub (mixed_continuous i 2 cf))).sub
  (((mixed_continuous i 1 bf).sub (mixed_continuous i 2 cf)).mul
    ((Z_continuous a a).sub (Z_continuous a c)))

private theorem anchorLabel (i : Fin 3) : labels (toFive i) = .inl i := by
  fin_cases i <;> rfl

private theorem pathLabel_eq (i : Fin 2) : labels (pathLabel i) = path i := by
  fin_cases i <;> rfl

private theorem anchorBlock_exact (s : Fin 2 ↪ Path 0) (ab ac bc : Bool) (i k : Fin 3) :
    anchorBlock ab ac bc (values s (C109EnergyModel.seed 0)) i k =
      (anchorAlt ab ac bc i k : ℝ) := by
  unfold anchorBlock anchorAlt
  split_ifs
  · change Z (C109EnergyModel.seed 0) (.inl k) (.inl i) =
      (seedEntries (toFive k) (toFive i) : ℝ)
    simpa only [anchorLabel] using entry_exact (toFive k) (toFive i)
  · change Z (C109EnergyModel.seed 0) (.inl i) (.inl k) =
      (seedEntries (toFive i) (toFive k) : ℝ)
    simpa only [anchorLabel] using entry_exact (toFive i) (toFive k)

theorem small_anchor (s : Fin 2 ↪ Path 0) (ab ac bc : Bool)
    (hn : (ab || ac || bc) = true) :
    anchor ab ac bc (values s (C109EnergyModel.seed 0)) ≠ 0 := by
  have h := (seed_anchor_guards ab ac bc).2 hn
  unfold coefficient C109AnchorSeed.rhs at h
  simp only [anchor,anchorBlock_exact]
  exact_mod_cast h

private theorem mixed_exact (s : Fin 2 ↪ Path 0) (i : Fin 2) (k : Fin 3) (fl : Bool) :
    mixed (values s (C109EnergyModel.seed 0)) i k fl = (mixedEntry (s i) k fl : ℝ) := by
  unfold mixed mixedEntry
  split_ifs
  · change Z (C109EnergyModel.seed 0) (.inl k) (path (s i)) =
      (seedEntries (toFive k) (pathLabel (s i)) : ℝ)
    simpa only [anchorLabel,pathLabel_eq] using entry_exact (toFive k) (pathLabel (s i))
  · change Z (C109EnergyModel.seed 0) (path (s i)) (.inl k) =
      (seedEntries (pathLabel (s i)) (toFive k) : ℝ)
    simpa only [anchorLabel,pathLabel_eq] using entry_exact (pathLabel (s i)) (toFive k)

theorem small_mixed (s : Fin 2 ↪ Path 0) (i : Fin 2) (af bf cf : Bool)
    (hn : (af || bf || cf) = true) :
    mixedGuard i af bf cf (values s (C109EnergyModel.seed 0)) ≠ 0 := by
  have h₁ := entry_exact 0 0
  have h₂ := entry_exact 0 1
  have h₃ := entry_exact 0 2
  change Z (C109EnergyModel.seed 0) a a = _ at h₁
  change Z (C109EnergyModel.seed 0) a b = _ at h₂
  change Z (C109EnergyModel.seed 0) a c = _ at h₃
  change (Z (C109EnergyModel.seed 0) a b - Z (C109EnergyModel.seed 0) a c) *
      (mixed (values s (C109EnergyModel.seed 0)) i 0 af -
        mixed (values s (C109EnergyModel.seed 0)) i 2 cf) -
      (mixed (values s (C109EnergyModel.seed 0)) i 1 bf -
        mixed (values s (C109EnergyModel.seed 0)) i 2 cf) *
        (Z (C109EnergyModel.seed 0) a a - Z (C109EnergyModel.seed 0) a c) ≠ 0
  rw [h₁,h₂,h₃,mixed_exact,mixed_exact,mixed_exact]
  have hm : mixedResidual (s i) af bf cf ≠ 0 := by
    intro hz
    have hv := (seed_mixed_guards (s i) af bf cf).mp hz
    rw [hn] at hv
    exact Bool.noConfusion hv
  have hm' : -(mixedEntry (s i) 0 af : ℝ) + (1/3) * (mixedEntry (s i) 1 bf : ℝ) +
      (2/3) * (mixedEntry (s i) 2 cf : ℝ) ≠ 0 := by
    have hc : (mixedResidual (s i) af bf cf : ℝ) ≠ 0 := by exact_mod_cast hm
    unfold mixedResidual at hc
    push_cast at hc
    exact hc
  intro he
  norm_num [seedEntries] at he
  apply hm'
  linear_combination (-870 / 7619 : ℝ) * he

theorem anchor_witness (s : Fin 2 ↪ Path n) (ab ac bc : Bool)
    (hn : (ab || ac || bc) = true) : Witness s (anchor ab ac bc) := by
  apply every_length _ (anchor_continuous ab ac bc) (by decide)
  intro s₀
  let x := C109EnergyModel.seed 0
  exact ⟨x.f,x.r,x.hf,x.hr,fun k ↦ C109EnergyModel.seed_signal 0 (embed s₀ k),
    small_anchor s₀ ab ac bc hn⟩

theorem mixed_witness (s : Fin 2 ↪ Path n) (i : Fin 2) (af bf cf : Bool)
    (hn : (af || bf || cf) = true) : Witness s (mixedGuard i af bf cf) := by
  apply every_length _ (mixedGuard_continuous i af bf cf) (by decide)
  intro s₀
  let x := C109EnergyModel.seed 0
  exact ⟨x.f,x.r,x.hf,x.hr,fun k ↦ C109EnergyModel.seed_signal 0 (embed s₀ k),
    small_mixed s₀ i af bf cf hn⟩

end

end C109LocalBranchWitnesses

end
