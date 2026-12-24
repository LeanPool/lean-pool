/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1111

/-!
- result: Claim 11.11, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:706-707
- step: the free lift has the diagram of the original type without parameters.
- excerpt: aec.tex 4454 "In the free lift to V, each coordinate has the same marginal as a."; 4637
  "The free lift of p^X_s along an arrow X → V"
- note: proved (Dec 15). Stub (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_11_fl_approx` (see HOLES-NOTES "infra_11_11_fl_approx split").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The tied free lift, queried on the empty parameter list, has the parameter-free diagram of the
type (aec.tex 4454). -/
theorem infra_11_11_fl_value_diag {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X V : W.Object μ hμ} (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ V))
    (hf : W.permitted (X := X) (Y := V) f) (p : TupleOver K S W hμ X)
    (q : TupleOver K S W hμ V) (e : p.idx ≃ q.idx) (htf : General.IsTiedFree f p q e)
    (seq : ApproximationSequence p) (hlen : seq.τ + ℵ₀ < #seq.κIndex) (hidx : #p.idx < μ) :
    W.DiagramEq (X := p.host) (Y := q.host) p.val (fun j => q.val (e j)) := by
  classical
  let Z : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ V) := fun j => j.elim
  let Z0 : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ X) := fun j => j.elim
  have h0 : #PEmpty.{u+1} = 0 := Cardinal.mk_eq_zero _
  have hτ0 : #PEmpty.{u+1} ≤ seq.τ := by rw [h0]; exact zero_le
  have hμ0 : #PEmpty.{u+1} < μ := by
    rw [h0]; exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite μ hμ)
  have hlt : #(p.idx ⊕ PEmpty.{u+1}) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, h0, add_zero]; exact hidx
  have hmove : General.infra73IsMove f seq Z Z0 := by
    intro i
    have h := W.diagram_preserved X V f hf (seqJoint (seq.family i) Z0) hlt hlt
    have heq : (fun t => (⟨(seqJoint (seq.family i) Z0 t).1,
        f.onVertex (seqJoint (seq.family i) Z0 t).1 (seqJoint (seq.family i) Z0 t).2⟩ :
          Occurrence K S (W.asSystem hμ V))) =
        seqJoint (fun j => (⟨(seq.family i j).1, f.onVertex (seq.family i j).1
          (seq.family i j).2⟩ : Occurrence K S (W.asSystem hμ V))) Z := by
      funext t
      cases t with
      | inl j => rfl
      | inr j => exact j.elim
    rw [heq] at h
    exact h
  have hT := htf seq Z Z0 hlen hτ0 hμ0 hmove
  have hA : General.infra612Anchored e q.incl q.val Z =
      Sum.elim (fun j => q.val (e j)) (fun j : PEmpty.{u+1} => j.elim) := by
    funext t
    cases t with
    | inl j => rfl
    | inr j => exact j.elim
  have hB : typeJoint (p := p) Z0 = Sum.elim p.val (fun j : PEmpty.{u+1} => j.elim) := by
    funext t
    cases t with
    | inl j => rfl
    | inr j => exact j.elim
  rw [hA, hB] at hT
  exact (W.diagram_restrict p.host q.host p.val (fun j => q.val (e j)) _ _ hT).1

end
end AEC
