/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeLorentzScalar
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual Host Ground. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Metric
open scoped MatrixGroups UpperHalfPlane Cardinal
noncomputable section

/-- The real entries of all original host deck matrices. -/
def actualHostEntries (Γ : Subgroup PGL(2, ℝ)) : Set ℝ :=
  Set.range (fun s : Γ × Fin 3 × Fin 3 =>
    actualDeckMatrix (s.1 : PGL(2, ℝ)) s.2.1 s.2.2)

/-- The subfield of the reals generated over the rationals by the host deck entries. -/
def actualHostGround (Γ : Subgroup PGL(2, ℝ)) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (actualHostEntries Γ)

theorem actual_deck_countable (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] : Countable Γ := by
  let u : ℍ := ⟨⟨0, 1⟩, by norm_num⟩
  let shell (n : ℕ) : Set Γ := {g | dist u (g • u) ≤ (n : ℝ)}
  have hfin (n : ℕ) : (shell n).Finite := by
    apply (finite_disjoint_inter_image (Γ := Γ) (isCompact_singleton (x := u))
      (isCompact_closedBall u (n : ℝ))).subset
    intro g hg
    refine ⟨g • u, ⟨u, by simp, rfl⟩, ?_⟩
    exact mem_closedBall'.2 (show dist u (g • u) ≤ (n : ℝ) from hg)
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion fun n => (hfin n).countable).mono
  intro g _
  obtain ⟨n, hn⟩ := exists_nat_ge (dist u (g • u))
  exact Set.mem_iUnion.2 ⟨n, hn⟩

theorem actual_host_ground_countable (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] : Countable (actualHostGround Γ) := by
  let _ : Countable Γ := actual_deck_countable Γ
  have hs : (actualHostEntries Γ).Countable := Set.countable_range _
  apply Cardinal.mk_le_aleph0_iff.mp
  exact (IntermediateField.cardinalMk_adjoin_le ℚ (actualHostEntries Γ)).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 hs.le_aleph0) le_rfl)

theorem actual_host_ground_entry_mem (Γ : Subgroup PGL(2, ℝ)) (g : Γ) (i j : Fin 3) :
    actualDeckMatrix (g : PGL(2, ℝ)) i j ∈ actualHostGround Γ :=
  IntermediateField.subset_adjoin ℚ (actualHostEntries Γ) ⟨(g, i, j), rfl⟩

end
end C179Cover
