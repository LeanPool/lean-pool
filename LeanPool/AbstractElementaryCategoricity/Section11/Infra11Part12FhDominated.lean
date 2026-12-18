/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: all-domination over X + b transfers along a scheme isomorphism Z ≅ U.
- excerpt: aec.tex 4528 "Call its image U."; Definition 7.4 (all-dominated) is stated by types over
  X, which isomorphisms over X preserve.
- note: proved (Dec 15); takes #ι < μ (INTERPRETATION, aec.tex 4524 "A finite tuple d of Y"). Split
  (Dec 15), REPAIR OF STUB DECOMPOSITION: split of `infra_11_12_fh_image` ("Call its image U",
  aec.tex 4528). Route: types over X are computed in hosts; the isomorphism moves each relative
  isolation witness (DiagramEq transport along k and kinv).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- All-domination is invariant under isomorphisms of the extension (aec.tex 4528). -/
theorem infra_11_12_fh_dominated {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Z U : W.Object μ hμ}
    (sz : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hsz : W.permitted (X := X) (Y := Z) sz)
    (k : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
    (hk : W.permitted (X := Z) (Y := U) k)
    (kinv : SystemArrow K S (W.asSystem hμ U) (W.asSystem hμ Z))
    (hkinv : W.permitted (X := U) (Y := Z) kinv)
    (hl : ∀ v x, kinv.onVertex v (k.onVertex v x) = x)
    (hr : ∀ v y, k.onVertex v (kinv.onVertex v y) = y)
    {ι : Type u} (b : ι → Occurrence K S (W.asSystem hμ Z)) (hι : #ι < μ)
    (hb : AllDominated sz hsz ι b) :
    AllDominated (SystemArrow.comp sz k) (W.comp sz k hsz hk) ι (fun i => k.mapOcc (b i)) := by
  intro cIdx c' hc
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  let c : cIdx → Occurrence K S (W.asSystem hμ Z) := fun j => kinv.mapOcc (c' j)
  obtain ⟨ι', Zp, hZ, hiso⟩ := hb cIdx c hc
  refine ⟨ι', Zp, hZ, fun q' e' hν hmarg hdiag => ?_⟩
  -- the marginal condition for the tuple in Z
  have hmargZ : SameGaloisType
      ((asTuple sz hsz (seqJoint b c)).marginal (Equiv.refl (ι ⊕ cIdx)))
      (q'.marginal e') (Equiv.refl ι) (Equiv.refl ι) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, h3, h4⟩ := hmarg
    exact ⟨ρ, hρ, top, SystemArrow.comp k f1, f2, W.comp k f1 hk hf1, hf2, fun v => h3 v,
      fun i => h4 i⟩
  -- the diagram condition for the tuple in Z
  have hjoint : (alignJoint (Equiv.refl (ι ⊕ cIdx))
        (typeJoint (p := asTuple (SystemArrow.comp sz k) (W.comp sz k hsz hk)
          (seqJoint (fun i => k.mapOcc (b i)) c')) Zp)) =
      fun a => ⟨(alignJoint (Equiv.refl (ι ⊕ cIdx))
        (typeJoint (p := asTuple sz hsz (seqJoint b c)) Zp) a).1,
        k.onVertex _ (alignJoint (Equiv.refl (ι ⊕ cIdx))
          (typeJoint (p := asTuple sz hsz (seqJoint b c)) Zp) a).2⟩ := by
    funext a
    rcases a with (i | j) | z
    · rfl
    · change c' j = ⟨(c' j).1, k.onVertex _ (kinv.onVertex _ (c' j).2)⟩
      rw [hr]
    · rfl
  have hbound : #((ι ⊕ cIdx) ⊕ ι') < μ := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf (Cardinal.add_lt_of_lt hinf hι hc) hZ
  have hdiagZ := W.diagram_trans _ _ _ _ _ _
    (W.diagram_preserved Z U k hk
      (alignJoint (Equiv.refl (ι ⊕ cIdx)) (typeJoint (p := asTuple sz hsz (seqJoint b c)) Zp))
      hbound hbound)
    (hjoint ▸ hdiag)
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, h3, h4⟩ := hiso q' e' hν hmargZ hdiagZ
  refine ⟨ρ, hρ, top, SystemArrow.comp kinv f1, f2, W.comp kinv f1 hkinv hf1, hf2,
    fun v => ?_, fun a => ?_⟩
  · rw [← h3 v]
    ext x
    change f1.onVertex v (kinv.onVertex v (k.onVertex v (sz.onVertex v x))) = _
    rw [hl]
    rfl
  · rw [← h4 a]
    rcases a with i | j
    · change (⟨(b i).1, f1.onVertex _ (kinv.onVertex _ (k.onVertex _ (b i).2))⟩ :
        Occurrence K S _) = ⟨(b i).1, f1.onVertex _ (b i).2⟩
      rw [hl]
    · rfl

end
end AEC
