/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScDefs
public import LeanPool.AbstractElementaryCategoricity.Section4.Prop43BAF

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:867-870
- step: countable exhaustion of a target by bounded lists.
- excerpt: aec.tex 4492 "Choose countable exhaustions of the two targets by bounded lists; these
  exist because the eligible level µ has cofinality ω and there are only finitely many vertex
  sorts."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496
  (Dec 15). Every vertex of an object at μ has cardinality μ (WorkingScheme.vertex_card). Proved
  (Dec 15): the occurrences of the face form a set of size μ (finitely many vertices of size μ),
  and exists_countable_set_exhaustion (Section 4) splits it into countably many sets of size below
  μ.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
  {W : WorkingScheme K S} {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))}

theorem infra_11_9_sc_exhaust (Gd : GLSchemeData W D n L) {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} (hcof : Ordinal.cof μ.ord = ℵ₀) (Y : W.Object μ hμ) :
    ∃ (ι : ℕ → Type u) (d : ∀ k, ι k → Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier),
      (∀ k, #(ι k) < μ) ∧ ∀ t (y : ((Gd.G Y).vertex t).carrier), ∃ k i, d k i = ⟨t, y⟩ := by
  classical
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hv : ∀ t, #((Gd.G Y).vertex t).carrier = μ := by
    intro t
    have h1 := W.vertex_card hμ Y ((Gd.F Y).vertex.symm t)
    have e1 := (Gd.F Y).carrier ((Gd.F Y).vertex.symm t)
    rw [Equiv.apply_symm_apply] at e1
    rw [← Cardinal.mk_congr e1]
    exact h1
  have hX : #(Σ t : Finset (Fin n), ((Gd.G Y).vertex t).carrier) = μ := by
    rw [Cardinal.mk_sigma]
    simp only [hv, Cardinal.sum_const, Cardinal.lift_uzero]
    have hfin : Cardinal.lift.{u} #(Finset (Fin n)) < ℵ₀ := by
      rw [Cardinal.lift_lt_aleph0]
      exact Cardinal.lt_aleph0_of_finite _
    refine Cardinal.mul_eq_right hinf (hfin.le.trans hinf) ?_
    rw [Ne, Cardinal.lift_eq_zero, Cardinal.mk_eq_zero_iff, not_isEmpty_iff]
    exact ⟨∅⟩
  obtain ⟨A, hAk, -, hAc⟩ := exists_countable_set_exhaustion hX hinf hcof
  refine ⟨fun k => ↥(A k), fun k i => i.1, hAk, fun t y => ?_⟩
  obtain ⟨k, hk⟩ := hAc ⟨t, y⟩
  exact ⟨k, ⟨_, hk⟩, rfl⟩

end
end AEC
