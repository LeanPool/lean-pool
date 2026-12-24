/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMiOverA

/-!
Inside the second small base, realize a copy of this list over the second small approximation list
and the required base entries. This is a bounded realization problem: the diagram of the second
list is unchanged under its mixed embedding, and mixed saturation in the underlying scheme realizes
the joint diagram.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3331): "Inside the second small base, realize a copy of
this list over the second small approximation list and the required base entries. This is a bounded
realization problem: the diagram of the second list is unchanged under its mixed embedding, and
mixed
saturation in the underlying scheme realizes the joint diagram."
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub realized the copy `Wcopy` of the
transported list `β f₁ Z` alone, so nothing tied it to the second pair's tuple and the types step
could not be proved. The copy is now realized *over the second small approximation list* `Z₂`, as
the English says: the joint list `(Z₂, Wcopy)` of `M₂.X` has the diagram of `(f₂ Z₂, β f₁ Z)` in
`N₂.X`. Proof: `f₂` preserves the diagram of `Z₂` ("unchanged under its mixed embedding"),
saturation (Definition 5.2(3), `IsSaturated`) realizes the joint diagram in an extension, and
same-level homogeneity pulls it back into `M₂.X` (the argument of
`General.general_615_saturated_in_object`, "Consequently all objects at any one eligible level are
isomorphic"). -/
theorem infra_82_mixed_reflect_realize {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (_hR : EligibleSubclass W.eligible R) :
    ∃ θ : Cardinal.{u},
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ R → θ ≤ M₁.μ → M₁.μ = M₂.μ → N₁.μ ∈ R → θ ≤ N₁.μ → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (_t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (_t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ (β : MarkedArrow K S W P N₁ N₂) {γ : Type u}
            (Z : γ → Occurrence K S (W.asSystem M₁.hμ M₁.X)),
            #γ < M₁.μ →
            W.DiagramEq (X := N₁.X) (Y := N₂.X)
              (fun j => f₁.onX.mapOcc (Z j))
              (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))) →
          ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M₂.hμ M₂.X)),
            #γ₂ < M₁.μ →
            ∃ Wcopy : γ → Occurrence K S (W.asSystem M₂.hμ M₂.X),
              W.DiagramEq (X := M₂.X) (Y := N₂.X) (Sum.elim Z₂ Wcopy)
                (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j))
                  (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j)))) := by
  classical
  refine ⟨0, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ _hMR _hθ hMeq _hNR _hθN hNeq hlt ι _t₁ _t₂ _hι β γ Z hγ _hD γ₂ Z₂ hγ₂
  have hinf : ℵ₀ ≤ M₂.μ := W.eligible_infinite _ M₂.hμ
  have hγM : #γ < M₂.μ := hMeq ▸ hγ
  have hγ₂M : #γ₂ < M₂.μ := hMeq ▸ hγ₂
  have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
  have hsum : #(γ₂ ⊕ γ) < M₂.μ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hγ₂M hγM
  -- the diagram of the second list is unchanged under its mixed embedding
  have hpres := W.diagram_preserved M₂.X N₂.X f₂.onX f₂.onX_arrow Z₂ hγ₂M (hγ₂M.trans hlt2)
  -- saturation realizes the joint diagram in an extension
  obtain ⟨Y, g, zs, hg, hzs1, hzs2⟩ := hpack.2.2.1.saturated M₂.X N₂.X Z₂
    (fun j => f₂.onX.mapOcc (Z₂ j))
    (Sum.elim (fun j => f₂.onX.mapOcc (Z₂ j)) (fun j => β.onX.mapOcc (f₁.onX.mapOcc (Z j))))
    hγ₂M hγM (fun _ => rfl) hpres
  -- same-level homogeneity pulls the realization back into `M₂.X`
  have hd1 := W.diagram_preserved M₂.X Y g hg Z₂ hγ₂M hγ₂M
  obtain ⟨θ, hθ, hθx⟩ := (W.diagram_iso M₂.X Y Z₂ _ hγ₂M).1 hd1
  have hbij := W.isStructIso_bijective M₂.X Y θ hθ
  choose x hx using fun j : γ₂ ⊕ γ => (hbij (zs j).1).2 (zs j).2
  let zs' : γ₂ ⊕ γ → Occurrence K S (W.asSystem M₂.hμ M₂.X) := fun j => ⟨(zs j).1, x j⟩
  have hleft : ∀ i, zs' (Sum.inl i) = Z₂ i := by
    intro i
    have key : ∀ (a : Occurrence K S (W.asSystem M₂.hμ Y))
        (y : ((W.asSystem M₂.hμ M₂.X).obj a.1).carrier) (b : Occurrence K S (W.asSystem M₂.hμ
          M₂.X)),
        a = ⟨b.1, θ.onVertex b.1 b.2⟩ → θ.onVertex a.1 y = a.2 →
          (⟨a.1, y⟩ : Occurrence K S (W.asSystem M₂.hμ M₂.X)) = b := by
      rintro ⟨v, a2⟩ y ⟨v', b2⟩ h hy
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have h' := eq_of_heq h
      subst h'
      exact congrArg (Sigma.mk v) ((hbij v).1 hy)
    exact key (zs (Sum.inl i)) (x (Sum.inl i)) (Z₂ i) ((hzs1 i).trans (hθx i)) (hx _)
  have h6 : W.DiagramEq (X := M₂.X) (Y := Y) zs' zs :=
    (W.diagram_iso M₂.X Y zs' zs hsum).2 ⟨θ, hθ, fun j => Sigma.ext rfl (heq_of_eq (hx j).symm)⟩
  have hfin := W.diagram_trans _ _ _ _ _ _ h6 hzs2
  refine ⟨fun j => zs' (Sum.inr j), infra_72s_dEq_congr hfin ?_ (fun _ => rfl)⟩
  rintro (j | j)
  · exact hleft j
  · rfl

end
end AEC
