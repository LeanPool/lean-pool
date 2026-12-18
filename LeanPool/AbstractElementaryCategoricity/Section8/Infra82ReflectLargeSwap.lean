/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTiedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82JointExt
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTypeIsoGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMixedIsolated
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72sMiOverA
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Lemma 8.2 (The pair isomorphism test)
- source: source/openai-tex/build/sections/08-marked-increments.tex:112-120
- step: Each list computes the free extension of its small type there.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Lemma 8.2 proof, reflection (aec.tex 3333): "Match that test upstairs over both approximation
lists. Each list computes the free extension of its small type there". The image joint
`(b, f t)` over the large base `N.X` is the free extension of `tp(b, t/M.X)` (Lemma 7.2, mixed form,
3329 "Their joint types with the marks lift freely by the mixed-level form of Lemma 7.2"), so the
pushed small approximation list `f Z₂` computes it (Lemma 7.2 "Moreover", 2827-2830 "Moreover this
type is isolated relative to u, using the same isolating fragment as q. The second assertion also
holds when A is at a smaller eligible level than B"). Consequently two bounded lists `L`, `L'` of
`N.X` with one diagram over `f Z₂` have one diagram together with the image joint: underlying
homogeneity (Definition 5.2(3)) gives an automorphism of `N.X` fixing `f Z₂` and taking `L` to `L'`;
it preserves the prescribed type of the mark (Definition 8.1, 3303 "The assignment commutes with
isomorphisms") and the diagram over `f Z₂`, hence the whole joint type.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): new stub isolating the "each list computes"
sentence of 3333 for the second approximation list; the classes are the closure refinements of
Lemma 7.2 (2816 "at sufficiently closed eligible levels") and Theorem 6.6 amalgamation (2643). -/
theorem infra_82_reflect_large_swap {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W) (hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N),
        M.μ ∈ T → N.μ ∈ T → M.μ < N.μ →
        ∀ {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
        ∀ {γ₂ : Type u} (Z₂ : γ₂ → Occurrence K S (W.asSystem M.hμ M.X)),
          IsIsolatingFragment (asTuple M.incl M.incl_arrow (seqJoint M.b t))
            (Equiv.refl (M.bIdx ⊕ ι)) Z₂ →
        ∀ {γ : Type u} (L L' : γ → Occurrence K S (W.asSystem N.hμ N.X)), #γ < M.μ →
          W.DiagramEq (X := N.X) (Y := N.X)
            (Sum.elim (fun j => f.onX.mapOcc (Z₂ j)) L)
            (Sum.elim (fun j => f.onX.mapOcc (Z₂ j)) L') →
          W.DiagramEq (X := N.Y) (Y := N.Y)
            (typeJoint (p := asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))) L)
            (typeJoint (p := asTuple N.incl N.incl_arrow
              (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))) L') := by
  classical
  obtain ⟨T1, hT1, hIso⟩ := infra_72s_mixed_isolated W hpack R hR
  have hT1W : EligibleSubclass W.eligible T1 := EligibleSubclass.trans hT1 hR
  obtain ⟨T, hT, Ham⟩ := infra_79s_amalgam_subclass W hpack T1 hT1W
  refine ⟨T, EligibleSubclass.trans hT hT1, ?_⟩
  intro M N f hMT hNT hlt ι t hι γ₂ Z₂ hZ₂ γ L L' hγ hD
  have hM1 : M.μ ∈ T1 := hT.1 hMT
  have hN1 : N.μ ∈ T1 := hT.1 hNT
  have hinfM : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hinfN : ℵ₀ ≤ N.μ := W.eligible_infinite N.μ N.hμ
  have hfin : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity M.hμ M.X)).symm
  have hb : #M.bIdx < M.μ := (Cardinal.lt_aleph0_of_finite _).trans_le hinfM
  have hidx : #(M.bIdx ⊕ ι) < M.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfM hb hι
  have hγ₂ : #γ₂ < M.μ := hZ₂.1
  have hsumN : #(γ₂ ⊕ γ) < N.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfN (hγ₂.trans hlt) (hγ.trans hlt)
  have hjoint : #((M.bIdx ⊕ ι) ⊕ γ) < N.μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinfN (hidx.trans hlt) (hγ.trans hlt)
  -- the image joint type is computed by the pushed list (Lemma 7.2 "Moreover", mixed levels)
  have hMark := infra_82_mark_tied_general P hTA hlt.le M.incl M.incl_arrow N.incl
    N.incl_arrow f.onX f.onX_arrow f.onY f.onY_arrow f.comm M.b N.b f.markMap M.realEq
    M.realizes N.realEq N.realizes f.preserves_mark
  let Q := asTuple N.incl N.incl_arrow
    (seqJoint (fun k => N.b (f.markMap k)) (fun i => f.onY.mapOcc (t i)))
  have H := hIso M.X N.X f.onX f.onX_arrow
    (asTuple M.incl M.incl_arrow (seqJoint M.b t)) Q
    (Equiv.refl _) (Equiv.refl _) Z₂ hlt.le hM1 hN1 hidx rfl rfl hZ₂
    (infra_82_joint_ext f t) hMark
  -- underlying homogeneity: an automorphism of `N.X` fixing `f Z₂` and taking `L` to `L'`
  obtain ⟨θ, hθ, hθmap⟩ := (W.diagram_iso N.X N.X _ _ hsumN).mp hD
  have hθp : W.permitted (X := N.X) (Y := N.X) θ := W.structural_iso N.X N.X θ hθ
  have hθb := W.isStructIso_bijective N.X N.X θ hθ
  have hfix : ∀ j, θ.mapOcc (f.onX.mapOcc (Z₂ j)) = f.onX.mapOcc (Z₂ j) := fun j =>
    (hθmap (Sum.inl j)).symm
  have hmove : ∀ j, θ.mapOcc (L j) = L' j := fun j => (hθmap (Sum.inr j)).symm
  -- the automorphism preserves the prescribed type of the mark (Definition 8.1)
  have I := infra_82_mark_type_iso_general hpack P hiso N N rfl (Ham N.μ hNT N.hμ) θ hθp hθb
  have hE1 : (N.realEq.trans (((P.arity N.hμ N.X).trans (P.arity N.hμ N.X).symm).trans
      N.realEq.symm)) = Equiv.refl _ := by
    ext k; simp
  rw [hE1] at I
  have hmarg : SameGaloisType (Q.marginal ((Equiv.refl _).symm.trans (Equiv.refl _)))
      ((Q.restrict θ hθp).marginal ((Equiv.refl _).symm.trans (Equiv.refl _)))
      (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, g1, g2, h1, h2, hc, hv⟩ := I
    exact ⟨ρ, hρ, top, g1, g2, h1, h2, hc, fun k => hv (f.markMap k)⟩
  -- and the diagram over `f Z₂`
  have hdiag : W.DiagramEq (X := Q.host) (Y := (Q.restrict θ hθp).host)
      (alignJoint ((Equiv.refl _).symm.trans (Equiv.refl _))
        (typeJoint (p := Q) (General.pushParams f.onX Z₂)))
      (alignJoint ((Equiv.refl _).symm.trans (Equiv.refl _))
        (typeJoint (p := Q.restrict θ hθp) (General.pushParams f.onX Z₂))) := by
    refine infra_72s_dEq_congr (W.diagram_refl N.Y _) (fun _ => rfl) ?_
    rintro (k | j)
    · rfl
    · exact (congrArg (fun o => N.incl.mapOcc o) (hfix j)).symm
  have Hs := H.2 (Q.restrict θ hθp) ((Equiv.refl _).symm.trans (Equiv.refl _)) rfl hmarg hdiag
  have D := infra_79s_diagramEq_of_sameGalois Hs L hjoint hjoint
  refine infra_72s_dEq_congr D ?_ ?_
  · rintro (k | j) <;> rfl
  · rintro (k | j)
    · rfl
    · exact congrArg (fun o => N.incl.mapOcc o) (hmove j)

end
end AEC
