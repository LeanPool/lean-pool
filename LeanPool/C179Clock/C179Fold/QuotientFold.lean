/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
public import LeanPool.C179Clock.C179Fold.ProjectiveHost

/-! The compact native PGL-host trace theorem, stable under independent
changes of the two port lifts. All adaptive quantifiers remain inside AE. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify Matrix UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane
noncomputable section
local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

/-- The absence of an injective integer-scaled host trace satisfying the tested fold relations. -/
def FoldFree (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) : Prop :=
    ∀ (labels : ℕ → Γ) (j L : ℕ) (b : ℕ → ℝ) (τ : ℝ), 2≤j →
    (L=4 ∨ (L=2 ∧ PositiveHost Γ)) →
    Function.Injective (fun i : Fin (L+3) => b i.val) →
    (∀ k : Fin L, Real.cosh (b (k.val+3))-Real.cosh (b k.val) =
      τ*(Real.cosh (b (k.val+2))-Real.cosh (b (k.val+1)))) →
    ¬ ∀ i, i<L+3 → b i=(j:ℝ)*dist u (labels i • v)

/-- No matrix representatives, countability, eigenvalue tests, or
normalization hypotheses occur in this statement. -/
theorem ae_quotient_trace (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (Quotient (MulAction.orbitRel Γ ℍ))] :
    ∀ᵐ x : Fin 4 → ℝ, ∀ u v, x=portTuple u v → FoldFree Γ u v := by
  have : Countable Γ := countable_of_proper UpperHalfPlane.I
  obtain ⟨A,hn,hA,hu⟩ := projective_host_data Γ
  filter_upwards [ae_no_integer_trace_chain A hn hu] with x hx
  intro u v h labels j L b τ hj hm hi ht H
  apply hx u v h labels j L b τ hj _ hi ht
  · intro i he
    rw [H i he,← pglMk_smul,hA]
    rfl
  · rcases hm with hL|⟨hL,hg⟩
    · exact Or.inl hL
    · refine Or.inr ⟨hL,fun i _ => ?_⟩
      have eq1 (k : Γ) : (A k).val.det=1 := by
        have hs := congrArg Units.val (hg k)
        rw [←hA,ProjGenLinGroup.val_signDet_mk] at hs
        rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp (hn k) with he|he
        · exact he
        · rw [he] at hs; norm_num at hs
      rw [eq1,eq1]

/-- For each good port pair, *every* pair of representatives of the same
quotient ports is good. Independent changes of lift induce a relabelling;
this is a pointwise assertion, not an informal push of a null set. -/
theorem change_lifts (Γ : Subgroup PGL(2, ℝ)) {u v : ℍ} (H : FoldFree Γ u v) (a b : Γ) :
    FoldFree Γ (a • u) (b • v) := by
  intro labels j L f τ hj hm hi ht HF
  apply H (fun i => a⁻¹*labels i*b) j L f τ hj hm hi ht
  intro i hh
  rw [HF i hh,←subgroup_dist Γ a u ((a⁻¹*labels i*b) • v),←mul_smul]
  simp [mul_assoc,mul_smul]

/-- The fold exclusion holds for every pair of lifts of the two quotient ports. -/
def QuotientFree (Γ : Subgroup PGL(2, ℝ)) (pair : HostSurface Γ × HostSurface Γ) : Prop :=
  ∀ u v : ℍ, Quotient.mk _ u=pair.1 → Quotient.mk _ v=pair.2 → FoldFree Γ u v

theorem all_representatives (Γ : Subgroup PGL(2, ℝ)) {u v : ℍ} (H : FoldFree Γ u v) :
    QuotientFree Γ (Quotient.mk _ u,Quotient.mk _ v) := by
  intro u' v' hu hv
  obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hu))
  obtain ⟨b,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hv))
  exact change_lifts Γ H a b

end
end A62U5.Deck
