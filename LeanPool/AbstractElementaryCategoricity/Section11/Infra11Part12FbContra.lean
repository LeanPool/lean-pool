/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:796-799
- step: "This is impossible by Claim 11.11: the free lift of its fresh singleton marginal must be
  fresh over U, whereas a_n ∈ P(U_s)."
- Claim 11.11's first clause (`FreeLiftFresh`) applied to `tp(a_k/X)` and its lift `tp(a_k/U)`
  along `X → U`: freshness over `U` through the identity arrow puts `a_k` outside `U`'s own piece.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- `tp(a_k/U)` is not free from `X`: Claim 11.11. -/
theorem infra_11_12_fb_contra (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (T : Set Cardinal.{u}) (hT : Tail W.eligible T)
    (hfresh : FreeLiftFresh K S W Gd T hT)
    (μ : Cardinal.{u}) (hμ : μ ∈ T) (X U Y : W.Object μ (Tail.mem hT hμ))
    (sf : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
    (sg : SystemArrow K S (W.asSystem _ X) (W.asSystem _ U))
    (hsg : W.permitted (X := X) (Y := U) sg)
    (sh : SystemArrow K S (W.asSystem _ U) (W.asSystem _ Y))
    (f : PointedSystemMap (Gd.P X) (Gd.P Y)) (g : GeometricArrow K (Gd.G X) (Gd.G U))
    (h : PointedSystemMap (Gd.P U) (Gd.P Y))
    (extra : ∀ s, s ∈ L → Set ((Gd.G U).vertex s).carrier)
    {ι : Type u} (dU : ι → Occurrence K S (W.asSystem _ U))
    (s : Finset (Fin n)) (hs : s ∈ L) (a : ℕ → ((Gd.G U).vertex s).carrier)
    (hset : FreshSequenceSetting K S W Gd sf sg hsg sh f g h extra dU s hs a) (k : ℕ) :
    ¬ General.IsTiedFree sg (singleOver sg hsg (seqOcc K S W Gd hs a k))
      (selfTuple W U (seqOcc K S W Gd hs a k)) (Equiv.refl _) := by
  classical
  intro hk
  obtain ⟨hfa, hsub, -, -, ha, hfr⟩ := hset
  obtain ⟨-, hagg, -, hgP, -, hpiece⟩ := hsub
  -- the identity arrow of `U`'s face
  let idG : GeometricArrow K (Gd.G U) (Gd.G U) :=
    { onVertex := fun t => Language.Embedding.refl K.τ ((Gd.G U).vertex t).carrier
      onVertex_strong := fun t => K.strong_refl _ ((Gd.G U).inK t)
      comm := fun _ => by ext; rfl
      extends_piece := fun s hs => by
        rintro _ ⟨z, hz, rfl⟩
        exact hz
      indep_image := fun t S => iff_of_eq (congrArg ((Gd.G U).indep t) (Set.image_id S).symm) }
  have hidP : idG.IsPointed (Gd.P U) (Gd.P U) := fun t => by ext; rfl
  have hidA : SchemeFacesAgree idG (SystemArrow.refl _) (Gd.F U) (Gd.F U) :=
    fun v => ⟨rfl, fun x => rfl⟩
  have cc : ∀ {s t : Finset (Fin n)} (h : s = t) (x : ((Gd.G U).vertex t).carrier),
      castCarrier h (castCarrier h.symm x) = x := by
    intro s t h x; subst h; rfl
  have hvt : (Gd.F U).vertex ((Gd.F U).vertex.symm s) = s := (Gd.F U).vertex.apply_symm_apply s
  have hval : ∀ (hv : (Gd.F U).vertex ((Gd.F U).vertex.symm s) = s),
      castCarrier hv ((Gd.F U).carrier ((Gd.F U).vertex.symm s)
        (((Gd.F U).carrier ((Gd.F U).vertex.symm s)).symm
          (castCarrier ((Gd.F U).vertex.apply_symm_apply s).symm (a k)))) = a k := by
    intro hv
    rw [((Gd.F U).carrier ((Gd.F U).vertex.symm s)).apply_symm_apply
      (castCarrier ((Gd.F U).vertex.apply_symm_apply s).symm (a k))]
    exact cc hv (a k)
  have hfr1 : JointlyFreshIndexed g (fun _ : PUnit.{u + 1} => s) (fun _ => hs)
      (fun _ => a k) :=
    JointlyFreshIndexed.comp hfr (fun _ : PUnit.{u + 1} => k) (fun _ _ _ => Subsingleton.elim _ _)
  have hpre : ∃ hv : (Gd.F U).vertex ((seqOcc K S W Gd hs a k).1) = s,
      JointlyFreshIndexed g (fun _ : PUnit.{u + 1} => s) (fun _ => hs)
        (fun _ => castCarrier hv ((Gd.F U).carrier ((seqOcc K S W Gd hs a k).1)
          ((seqOcc K S W Gd hs a k).2))) := by
    refine ⟨hvt, ?_⟩
    have : (fun _ : PUnit.{u + 1} => castCarrier hvt ((Gd.F U).carrier
        ((seqOcc K S W Gd hs a k).1) ((seqOcc K S W Gd hs a k).2))) = fun _ => a k :=
      funext fun _ => hval hvt
    convert hfr1 using 1
    exact this
  obtain ⟨hv', ⟨-, -, extra', hdisj, -, hmem⟩, -⟩ :=
    hfresh μ hμ X U sg hsg (singleOver sg hsg (seqOcc K S W Gd hs a k))
      (selfTuple W U (seqOcc K S W Gd hs a k)) (Equiv.refl _) (Equiv.refl _) s hs g g idG rfl rfl
      hgP hgP hidP hk hagg hagg hidA hpre
  have h1 := hmem PUnit.unit
  have h1' : a k ∈ extra' s hs := by
    exact (hval hv') ▸ h1
  have h2 : a k ∈ idG.onVertex s '' (Gd.G U).piece s hs := by
    refine ⟨a k, ?_, rfl⟩
    rw [← (hpiece s hs).2]
    exact Or.inr (ha k)
  exact Set.disjoint_left.mp (hdisj s hs) h2 h1'

end
end AEC
