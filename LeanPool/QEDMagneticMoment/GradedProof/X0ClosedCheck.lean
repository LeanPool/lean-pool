/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.X0ClosedOne
public import LeanPool.QEDMagneticMoment.GradedProof.X0OneCtEnum

/-!
# (X₀): the closed fermion loop criterion for the one-loop contractions

Helper level for the Phase 5 Stage 2 goal (X₀)
`QED.Graded.jointEnergyFirstIntegrable_connectedPart_five` (decision D-57). For a `(1, 1)`
contraction let `zOf C` be the fermion vertices off the cycle of the external field. `ClosedCrit`
asks that `zOf C` is one cycle, that the loop momentum runs exactly through its fermion lines, and
the counts `d ≤ 4`, `d < 2 r` of `jointEnergyFirstIntegrable_closedOne`. For each of the eleven
kind sequences of `OneLoopGoal`, every attached connected contraction with a fermion field off the
external cycle passes `ClosedCrit` (kernel evaluation, `decide +kernel`). With the open-line part
(`jointEnergyFirstIntegrable_openCt_five`) this proves `OneLoopGoal` under the block hypotheses
of (X₀) (`oneLoopGoal`).
-/

@[expose] public section

namespace QED.GradedProof.X0

open QED.WickModel (Params Contraction ExternalsAttached VerticesConnected loopCount FermionLine
  PhotonLine Line)
open QED.TwoLoop.Enumeration (withSigmaK mem_withSigmaK IsInvolK lineData reachE
  verticesConnected_iff le_sum_order filter_order_eq_five_one filter_order_eq_five_two
  filter_order_eq_five_three filter_order_eq_five_four filter_order_eq_five_five
  kindsGgC invs_ggC_invol invs_ggC_complete kindsGCg invs_gCg_invol invs_gCg_complete kindsCgg
  invs_Cgg_invol invs_Cgg_complete kindsGggf invs_gggf_invol invs_gggf_complete kindsGgfg
  invs_ggfg_invol invs_ggfg_complete kindsGfgg invs_gfgg_invol invs_gfgg_complete kindsFggg
  invs_fggg_invol invs_fggg_complete kindsGggp invs_gggp_invol invs_gggp_complete kindsGgpg
  invs_ggpg_invol invs_ggpg_complete kindsGpgg invs_gpgg_invol invs_gpgg_complete kindsPggg
  invs_pggg_invol invs_pggg_complete involutionsGgC involutionsGCg involutionsCgg involutionsGggf
    involutionsGgfg involutionsGfgg
  involutionsFggg involutionsGggp involutionsGgpg involutionsGpgg involutionsPggg)

variable {nA N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The fermion vertices off the cycle of the external field. -/
def zOf (C : Contraction 1 nA κ) (s : Wick.FermionVertex κ) : Prop :=
  ¬ C.val.1.SameCycle (.inr s) (.inl 0)

instance (C : Contraction 1 nA κ) : DecidablePred (zOf C) := fun _ => by
  unfold zOf; infer_instance

theorem isZ_zOf (C : Contraction 1 nA κ) (x : Fin 1 ⊕ Wick.FermionVertex κ) :
    isZ (zOf C) x = !decide (C.val.1.SameCycle x (.inl 0)) := by
  rcases x with i | s
  · obtain rfl := Subsingleton.elim i 0
    simp [isZ, Equiv.Perm.SameCycle.refl]
  · simp [isZ, zOf]

theorem isZ_zOf_apply (C : Contraction 1 nA κ) (x : Fin 1 ⊕ Wick.FermionVertex κ) :
    isZ (zOf C) (C.val.1 x) = isZ (zOf C) x := by
  rw [isZ_zOf, isZ_zOf]
  exact congrArg (!·) (decide_eq_decide.mpr Equiv.Perm.sameCycle_apply_left)

/-- **The closed one-loop test.** -/
def ClosedCrit (C : Contraction 1 1 κ) : Prop :=
  (∃ t₀, zOf C t₀ ∧ ∀ t, zOf C t → C.val.1.SameCycle (.inr t) (.inr t₀)) ∧
  (∀ f : FermionLine C, QED.GradedProof.X0.loopCoeff C (.inl f) 0 ≠ 0 ↔ zOf C f.val) ∧
  (∀ g : PhotonLine C, QED.GradedProof.X0.loopCoeff C (.inr g) 0 = 0) ∧
  Fintype.card (ZLine C (zOf C)) +
      ∑ s : {s // zOf C s}, vDeg (fun l => QED.GradedProof.X0.loopCoeff C l 0) s.val.val ≤ 4 ∧
  Fintype.card (ZLine C (zOf C)) +
      ∑ s : {s // zOf C s}, vDeg (fun l => QED.GradedProof.X0.loopCoeff C l 0) s.val.val <
    2 * Fintype.card (ZLine C (zOf C))

instance (C : Contraction 1 1 κ) : Decidable (ClosedCrit C) := by
  unfold ClosedCrit; infer_instance

/-- The kernel test for one kind sequence and one fermion pairing. -/
def ClosedCheckσ (invs : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot κ)))
    (hinv : ∀ τ ∈ invs, IsInvolK τ) (σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex κ)) : Prop :=
  ∀ C ∈ withSigmaK invs hinv σ, C.val.2 (.inl 0) ≠ .inl 0 →
    (∀ (h : 0 < N) (w : Fin N), w ∈ reachE (lineData C) (fun _ => true) ⟨0, h⟩ N) →
      ClosedCrit C

instance (invs : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot κ)))
    (hinv : ∀ τ ∈ invs, IsInvolK τ) (σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex κ)) :
    Decidable (ClosedCheckσ invs hinv σ) := by
  unfold ClosedCheckσ; infer_instance

/-- The kernel test for one kind sequence. -/
def ClosedCheck (invs : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot κ)))
    (hinv : ∀ τ ∈ invs, IsInvolK τ) : Prop :=
  ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex κ), ¬ (∀ x, Equiv.Perm.SameCycle σ x (.inl 0)) →
    σ (.inl 0) ≠ .inl 0 → ClosedCheckσ invs hinv σ

instance (invs : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot κ)))
    (hinv : ∀ τ ∈ invs, IsInvolK τ) : Decidable (ClosedCheck invs hinv) := by
  unfold ClosedCheck; infer_instance

theorem closedCrit_of_check {invs : List (Equiv.Perm (Fin 1 ⊕ Wick.PhotonSlot κ))}
    {hinv : ∀ τ ∈ invs, IsInvolK τ} (hcomp : ∀ τ, IsInvolK τ → τ ∈ invs)
    (hchk : ClosedCheck invs hinv) (C : Contraction 1 1 κ) (hA : ExternalsAttached C)
    (hcyc : ¬ ∀ x, Equiv.Perm.SameCycle C.val.1 x (.inl 0)) (hV : VerticesConnected C) :
    ClosedCrit C :=
  hchk C.val.1 hcyc (hA.1 0 0) C (mem_withSigmaK hinv hcomp C) (hA.2 0 0)
    ((verticesConnected_iff C).mp hV)

end QED.GradedProof.X0

end
