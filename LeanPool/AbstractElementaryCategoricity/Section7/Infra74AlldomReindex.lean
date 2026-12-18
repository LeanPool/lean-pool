/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolation

/-!
- result: Definition 7.4 (all-dominated objects)
- step: all-domination over `X + b` depends only on the list `b`, not on how it is indexed.
- excerpt: "Y is all-dominated over X + b when, for every bounded tuple c from Y, tp(b, c/X) is
  isolated relative to b" (Definition 7.4). Renaming the coordinates of `b` along a bijection
  changes neither the tuple nor its types.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- All-domination is invariant under reindexing the dominating list along a bijection. -/
theorem infra_74_alldom_reindex {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx ι : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) (σ : ι ≃ bIdx)
    (h : AllDominated incl hincl bIdx b) :
    AllDominated incl hincl ι (fun i => b (σ i)) := by
  intro cIdx c hc
  obtain ⟨ζ, Z, hZ, hiso⟩ := h cIdx c hc
  refine ⟨ζ, Z, hZ, fun q' e' hν hmarg hdiag => ?_⟩
  let τ : ι ⊕ cIdx ≃ bIdx ⊕ cIdx := Equiv.sumCongr σ (Equiv.refl _)
  have hm : SameGaloisType ((asTuple incl hincl (seqJoint b c)).marginal
      (Equiv.refl (bIdx ⊕ cIdx))) (q'.marginal (e'.trans τ)) (Equiv.refl bIdx)
      (Equiv.refl bIdx) := by
    obtain ⟨ρ, hρ, top, f1, f2, p1, p2, hc', hv⟩ := hmarg
    refine ⟨ρ, hρ, top, f1, f2, p1, p2, hc', fun i => ?_⟩
    have := hv (σ.symm i)
    change (⟨(b (σ (σ.symm i))).1, f1.onVertex (b (σ (σ.symm i))).1 (b (σ (σ.symm i))).2⟩ :
        Occurrence K S (W.asSystem hρ top)) =
      ⟨(q'.val (e'.symm (Sum.inl (σ.symm i)))).1,
        f2.onVertex (q'.val (e'.symm (Sum.inl (σ.symm i)))).1
          (q'.val (e'.symm (Sum.inl (σ.symm i)))).2⟩ at this
    rw [σ.apply_symm_apply] at this
    exact this
  have hd : W.DiagramEq (X := (asTuple incl hincl (seqJoint b c)).host) (Y := q'.host)
      (alignJoint (Equiv.refl (bIdx ⊕ cIdx))
        (typeJoint (p := asTuple incl hincl (seqJoint b c)) Z))
      (alignJoint (e'.trans τ) (typeJoint (p := q') Z)) := by
    have := (W.diagram_reindex _ _ (Equiv.sumCongr τ (Equiv.refl ζ)) _ _).1 hdiag
    have k1 : alignJoint (Equiv.refl (bIdx ⊕ cIdx))
        (typeJoint (p := asTuple incl hincl (seqJoint b c)) Z) =
        fun x => alignJoint (Equiv.refl (ι ⊕ cIdx))
          (typeJoint (p := asTuple incl hincl (seqJoint (fun i => b (σ i)) c)) Z)
          ((Equiv.sumCongr τ (Equiv.refl ζ)).symm x) := by
      funext x
      rcases x with ((i | j) | z)
      · exact congrArg b (σ.apply_symm_apply i).symm
      · rfl
      · rfl
    have k2 : alignJoint (e'.trans τ) (typeJoint (p := q') Z) =
        fun x => alignJoint e' (typeJoint (p := q') Z)
          ((Equiv.sumCongr τ (Equiv.refl ζ)).symm x) := by
      funext x
      rcases x with ((i | j) | z) <;> rfl
    rw [k1, k2]
    exact this
  obtain ⟨ρ, hρ, top, f1, f2, p1, p2, hc', hv⟩ := hiso q' (e'.trans τ) hν hm hd
  refine ⟨ρ, hρ, top, f1, f2, p1, p2, hc', fun k => ?_⟩
  have := hv (τ k)
  rw [show (e'.trans τ).symm (τ k) = e'.symm k by simp] at this
  rcases k with k | k <;> exact this

end
end AEC
