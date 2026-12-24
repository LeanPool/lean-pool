/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7PrimeAvoid
public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTied
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedLevel
public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreePoint

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:35-37
- step: bridge step (b): a realization of p₀ outside a model A ≥ M₀ of size λ₀ is the tied free
  lift (`IsTiedFreeMixed`) of p₀ along the coded copy of M₀ in A, read in the single-model scheme.
- excerpt: aec.tex 3941 (Proposition 10.2) "over every $ M_{0} \leq_K A ∈ K $ of size \(λ_{0},\)
  there is exactly one nonalgebraic extension of $ p_{0}.$ This extension is its free lift."; 2688
  (Proposition 6.12) "For bounded types $ p(x) $, $ q(y) $ over $ A $, realize $ p $ in an
  extension $ B \ge A $ and then realize $ q^{B} $ in a further extension. The joint type of $ (x,
  y) $ over $ A $, denoted $ p \otimes q $, is independent of all choices."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): bridge step (b) of `infra_10_3_swap_tail`.
  Proposition 10.2's last sentence identifies the unique nonalgebraic extension with the free lift;
  here the free lift is Theorem 6.10's tied free lift in the single-model scheme. Plan: the tied
  free lift of p₀ to A exists (Theorem 6.10), restricts to p₀ and is nonalgebraic, so it realizes
  p₀ outside A (`RealizesStrong`), and `unique_ext` identifies it with the given realization. No
  paper statement changes. Proved (Dec 15): the argument of `infra_10_7_free_point` with
  `RealizesStrong` in place of the product axioms (the coded realizations are nonalgebraic by
  `D.nonalgebraic`, the tied free lift realizes p₀ through the Galois amalgam, `unique_ext` plus
  `exists_section_two` give a size-λ₀ amalgam, and `infra_612_tiedFreeMixed_copy` transfers tied
  freeness).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_free (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (H : Model K.τ) (hH : K.Mem H) (hHc : Model.card H = D.lam0)
      (fH : Language.Embedding K.τ D.M0.carrier H.carrier) (b : H.carrier)
      (iH : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel H hH hHc))),
      K.Strong fH → D.realizes H fH b →
      (∀ m, iH.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) =
        (SMObject.ofModelEquiv H hH hHc) (fH m)) →
    ∀ (A N : Model K.τ) (hA : K.Mem A) (hN : K.Mem N) (hAc : Model.card A = D.lam0)
      (hNc : Model.card N = D.lam0) (fA : Language.Embedding K.τ D.M0.carrier A.carrier)
      (g : Language.Embedding K.τ A.carrier N.carrier) (a : N.carrier)
      (iA : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel D.M0 D.inM0 D.card_eq))
          ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel A hA hAc)))
      (j : SystemArrow K oneVertexShape ((singleModelDataOfCategorical K).scheme.asSystem
        hD0.2.1 (SMObject.ofModel A hA hAc))
        ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 (SMObject.ofModel N hN hNc))),
      K.Strong fA → K.Strong g →
      (∀ m, iA.onVertex PUnit.unit ((SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq) m) =
        SMObject.ofModelEquiv A hA hAc (fA m)) →
      (∀ x, j.onVertex PUnit.unit (SMObject.ofModelEquiv A hA hAc x) =
        SMObject.ofModelEquiv N hN hNc (g x)) →
      D.realizes N (g.comp fA) a → (∀ x, g x ≠ a) →
      IsTiedFreeMixed iA (pointsOver K D hD0 iH trivial (idx := PUnit.{u+1}) (fun _ =>
        (SMObject.ofModelEquiv H hH hHc) b))
        (pointsOver K D hD0 j trivial (idx := PUnit.{u+1})
          (fun _ => SMObject.ofModelEquiv N hN hNc a))
        (Equiv.refl _) := by
  classical
  intro H hH hHc fH b iH hfH hb hiH A N hA hN hAc hNc fA g a iA j hfA hg hiA hj haN hnaN
  let P := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hrec : D.lam0 ∈ recursionClosedLevels P ℵ₀ := lamClosed_rec0 K D hD0
  have hls : ls K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
  let X : SMObject K D.lam0 := SMObject.ofModel D.M0 D.inM0 D.card_eq
  let Y : SMObject K D.lam0 := SMObject.ofModel A hA hAc
  let Hp : SMObject K D.lam0 := SMObject.ofModel H hH hHc
  let Hq : SMObject K D.lam0 := SMObject.ofModel N hN hNc
  let e0 := SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq
  let eH := SMObject.ofModelEquiv H hH hHc
  let eA := SMObject.ofModelEquiv A hA hAc
  let eN := SMObject.ofModelEquiv N hN hNc
  let c0 : Language.Embedding K.τ D.M0.carrier X.model.carrier := e0.toEmbedding
  have hc0 : K.Strong c0 := strong_of_equiv K e0 D.inM0
  let aH : Hp.model.carrier := eH b
  let bN : Hq.model.carrier := eN a
  have ha' : D.realizes Hp.model ((iH.onVertex PUnit.unit).comp c0) aH := by
    have hemb : (iH.onVertex PUnit.unit).comp c0 = eH.toEmbedding.comp fH := by
      ext m
      exact hiH m
    rw [hemb]
    exact (hreal H Hp.model fH eH.toEmbedding b hH Hp.mem hfH (strong_of_equiv K eH hH)).mp hb
  have hna' : ∀ x, iH.onVertex PUnit.unit x ≠ aH := by
    intro x' hx
    let m : D.M0.carrier := e0.symm x'
    have hxm : x' = e0 m := (e0.apply_symm_apply x').symm
    have h1 : iH.onVertex PUnit.unit x' = eH b := hx
    rw [hxm, hiH m] at h1
    have h2 : fH m = b := eH.injective h1
    have h3 := (hreal D.M0 H (Language.Embedding.refl K.τ D.M0.carrier) fH m D.inM0 hH
      (K.strong_refl D.M0 D.inM0) hfH).mpr
    have h4 : D.realizes H ((fH).comp (Language.Embedding.refl K.τ D.M0.carrier)) (fH m) := by
      rw [h2]; exact hb
    exact D.nonalgebraic m (h3 h4)
  have hb' : D.realizes Hq.model
      ((j.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0)) bN := by
    have hemb : (j.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0) =
        eN.toEmbedding.comp (g.comp fA) := by
      ext m
      change j.onVertex PUnit.unit (iA.onVertex PUnit.unit (e0 m)) = eN (g (fA m))
      rw [hiA m, hj]
    rw [hemb]
    exact (hreal N Hq.model (g.comp fA) eN.toEmbedding a hN Hq.mem (K.strong_trans _ _ hfA hg)
      (strong_of_equiv K eN hN)).mp haN
  have hnb' : ∀ y, j.onVertex PUnit.unit y ≠ bN := by
    intro y hy
    have h1 := hj (eA.symm y)
    rw [show (SMObject.ofModelEquiv A hA hAc) (eA.symm y) = y from eA.apply_symm_apply y] at h1
    rw [h1] at hy
    exact hnaN _ (eN.injective hy)
  let p : TupleOver K oneVertexShape P.scheme hμ X := pointOver K D hD0 iH aH
  have hpidx : #p.idx ≤ ℵ₀ := by
    change #(PUnit.{u + 1}) ≤ ℵ₀
    exact Cardinal.mk_le_aleph0
  obtain ⟨y, ey, hyν, hS, hT⟩ :=
    infra_610_tied_free_lift P ℵ₀ le_rfl hμ hrec (Order.succ_le_of_lt h0) iA trivial p rfl hpidx
  rcases y with ⟨ν', hν', Hy, iy, hiy, idx, val⟩
  dsimp only at hyν
  subst hyν
  let y : TupleOver K oneVertexShape P.scheme hμ Y := ⟨D.lam0, hν', Hy, iy, hiy, idx, val⟩
  let c : Hy.model.carrier := (val (ey PUnit.unit)).2
  have hval : ∀ i : idx, val i = Hy.occ c := by
    intro i
    have hi : i = ey PUnit.unit :=
      (ey.apply_symm_apply i).symm.trans (congrArg ey (Subsingleton.elim (α := PUnit.{u + 1}) _ _))
    rw [hi]
    exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq rfl)
  -- the free lift is outside `Y` (Lemma 10.1)
  have hfreeM : General.IsTiedFreeMixed iA p y ey :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  have hpn : ∀ (i : p.idx) (x : ((P.scheme.asSystem hμ X).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2 := fun i x hx => hna' x hx
  obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hμ hrec
    (Order.succ_le_of_lt h0) p rfl hpidx (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
  have hcout : ∀ w : Y.model.carrier, iy.onVertex PUnit.unit w ≠ c := by
    intro w hw
    exact infra_10_1_remaining P.scheme P.isWorkingPackage iA trivial le_rfl p y ey
      ⟨Equiv.refl _⟩ hpn seq hlong ht hfreeM (ey PUnit.unit) w hw
  -- the free lift realizes `p₀`: its restriction to `X` is `tp(aH/X)`
  have hcreal : D.realizes Hy.model
      ((iy.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0)) c := by
    obtain ⟨ρ, hρ, top, f1, f2, -, -, hcomm, hv⟩ := hS
    have hv1 := hv (ey PUnit.unit)
    have hac : f1.onVertex PUnit.unit aH = f2.onVertex PUnit.unit c := by
      have := congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hρ top) => o.2)
        (show (⟨PUnit.unit, f1.onVertex PUnit.unit aH⟩ :
            Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
          ⟨PUnit.unit, f2.onVertex PUnit.unit c⟩ from hv1)
      exact this
    have hstr1 : K.Strong (f1.onVertex PUnit.unit) := f1.onVertex_strong PUnit.unit
    have hstr2 : K.Strong (f2.onVertex PUnit.unit) := f2.onVertex_strong PUnit.unit
    have hipc : K.Strong ((iH.onVertex PUnit.unit).comp c0) :=
      K.strong_trans _ _ hc0 (iH.onVertex_strong PUnit.unit)
    have hiyc : K.Strong ((iy.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0)) :=
      K.strong_trans _ _ (K.strong_trans _ _ hc0 (iA.onVertex_strong PUnit.unit))
        (iy.onVertex_strong PUnit.unit)
    have h1 : D.realizes top.model
        ((f1.onVertex PUnit.unit).comp ((iH.onVertex PUnit.unit).comp c0))
        (f1.onVertex PUnit.unit aH) :=
      (hreal _ _ _ (f1.onVertex PUnit.unit) aH Hp.mem top.mem hipc hstr1).mp ha'
    have hemb : (f1.onVertex PUnit.unit).comp ((iH.onVertex PUnit.unit).comp c0) =
        (f2.onVertex PUnit.unit).comp
          ((iy.onVertex PUnit.unit).comp ((iA.onVertex PUnit.unit).comp c0)) := by
      ext m
      exact DFunLike.congr_fun (hcomm PUnit.unit) (c0 m)
    rw [hemb, hac] at h1
    exact (hreal _ _ _ (f2.onVertex PUnit.unit) c Hy.mem top.mem hiyc hstr2).mpr h1
  -- Proposition 10.2: the two nonalgebraic realizations over `Y` are identified
  have hfc : K.Strong ((iA.onVertex PUnit.unit).comp c0) :=
    K.strong_trans _ _ hc0 (iA.onVertex_strong PUnit.unit)
  obtain ⟨N, h1, h2, hN, hh1, hh2, hcb, hYY⟩ :=
    D.unique_ext Y.model ((iA.onVertex PUnit.unit).comp c0) Hy.model Hq.model
      (iy.onVertex PUnit.unit) (j.onVertex PUnit.unit) c bN Y.mem hfc Y.card Hy.mem Hq.mem
      Hy.card Hq.card (iy.onVertex_strong PUnit.unit) (j.onVertex_strong PUnit.unit)
      hcreal hb' hcout hnb'
  obtain ⟨S, s, g1, g2, hSm, hs, hg1, hg2, hSc, hsg1, hsg2⟩ :=
    exists_section_two K D.lam0 hls h0.le hN h1 h2 hh1 hh2 Hy.card Hq.card
  let So : SMObject K D.lam0 := SMObject.ofModel S hSm hSc
  let eS := SMObject.ofModelEquiv S hSm hSc
  have heS : K.Strong eS.toEmbedding := strong_of_equiv K eS hSm
  let F1 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Hy) (P.scheme.asSystem hμ So) :=
    oneVertexArrow (eS.toEmbedding.comp g1) (K.strong_trans _ _ hg1 heS)
  let F2 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Hq) (P.scheme.asSystem hμ So) :=
    oneVertexArrow (eS.toEmbedding.comp g2) (K.strong_trans _ _ hg2 heS)
  have hR : SameGaloisType y (pointOver K D hD0 j bN) (Equiv.refl idx) ey := by
    refine ⟨D.lam0, hμ, So, F1, F2, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext w
      change eS (g1 (iy.onVertex PUnit.unit w)) = eS (g2 (j.onVertex PUnit.unit w))
      congr 1
      apply s.injective
      exact (hsg1 _).trans ((hYY w).trans (hsg2 _).symm)
    · intro i
      change (⟨(val i).1, F1.onVertex (val i).1 (val i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hμ So)) =
        ⟨PUnit.unit, F2.onVertex PUnit.unit bN⟩
      rw [hval i]
      refine Sigma.ext rfl (heq_of_eq ?_)
      change eS (g1 c) = eS (g2 bN)
      congr 1
      apply s.injective
      exact (hsg1 _).trans (hcb.trans (hsg2 _).symm)
  have hidxlt : #idx < D.lam0 := by
    rw [← Cardinal.mk_congr ey]
    exact lt_of_le_of_lt hpidx h0
  have hmix : IsTiedFreeMixed iA p y ey :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  have hcopy := infra_612_tiedFreeMixed_copy iA p y (pointOver K D hD0 j bN) ey ey hR le_rfl
    hidxlt hmix
  have he : ey.trans ey.symm = Equiv.refl p.idx := Equiv.self_trans_symm ey
  have hcopy' : IsTiedFreeMixed iA p (pointOver K D hD0 j bN) (Equiv.refl p.idx) := by
    rw [← he]
    exact hcopy
  exact hcopy'


end
end AEC
