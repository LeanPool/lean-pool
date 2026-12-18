/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7PrimeAvoid
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedFreeLift
public import LeanPool.AbstractElementaryCategoricity.Section6.ProductTied

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:35-36
- step: a nonalgebraic realization of p₀ over a λ₀-model realizes the free lift of p₀.
- excerpt: over every $M_{0} \leq_{K} A \in K$ of size \(λ_{0}\), there is exactly one nonalgebraic
  extension of $p_{0}$
- note: the bridge from the model-level data of Definition 10.3 to the tied free lift of
  Theorem 6.10, at the level λ₀ of the single-model scheme. Let `X → Y` be λ₀-objects containing
  the copy of `M₀`, `a` a realization of `p₀` outside `X` and `b` a realization of `p₀` outside
  `Y`. The tied free lift of `tp(a/X)` to `Y` exists (Theorem 6.10); its restriction to `X` is
  `tp(a/X)`, so it realizes `p₀` (strong maps preserve and reflect realizing `p₀`), and it is
  outside `Y` (Lemma 10.1). Proposition 10.2 (`MinimalData.unique_ext`) identifies it with `b`
  over `Y`. No hypothesis is added: this is the paper's identification of "the unique
  nonalgebraic extension" with the free extension.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- `λ₀` is closed for the `ℵ₀`-recursion of the single-model data. -/
theorem lamClosed_rec0 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) :
    D.lam0 ∈ recursionClosedLevels (singleModelDataOfCategorical K) ℵ₀ :=
  (hD0.2.2.1 ℵ₀ le_rfl hD0.1).1

/-- `λ₀` is closed for the recursion at every infinite size below it. -/
theorem lamClosed_rec (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) {σ : Cardinal.{u}} (hσ : ℵ₀ ≤ σ)
    (hσl : σ < D.lam0) :
    D.lam0 ∈ recursionClosedLevels (singleModelDataOfCategorical K) σ :=
  (hD0.2.2.1 σ hσ hσl).1

/-- The singleton tuple of a point of `H`, over `X` along `incl`. -/
noncomputable def pointOver (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) {X H : SMObject K D.lam0}
    (incl : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 H))
    (a : H.model.carrier) :
    TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hD0.2.1 X :=
  ⟨D.lam0, hD0.2.1, H, incl, trivial, PUnit.{u + 1}, fun _ => H.occ a⟩

/-- **A nonalgebraic realization of `p₀` is the free lift (Proposition 10.2 with Theorem 6.10
and Lemma 10.1).** -/
theorem infra_10_7_free_point (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (X Y : SMObject K D.lam0)
    (f : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 Y))
    (c0 : Language.Embedding K.τ D.M0.carrier X.model.carrier) (hc0 : K.Strong c0)
    (Hp : SMObject K D.lam0)
    (ip : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 X)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 Hp))
    (a : Hp.model.carrier)
    (ha : D.realizes Hp.model ((ip.onVertex PUnit.unit).comp c0) a)
    (hna : ∀ x, ip.onVertex PUnit.unit x ≠ a)
    (Hq : SMObject K D.lam0)
    (iq : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 Y)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 Hq))
    (b : Hq.model.carrier)
    (hb : D.realizes Hq.model
      ((iq.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0)) b)
    (hnb : ∀ y, iq.onVertex PUnit.unit y ≠ b) :
    IsTiedFree f (pointOver K D hD0 ip a) (pointOver K D hD0 iq b) (Equiv.refl _) := by
  classical
  let P := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hrec : D.lam0 ∈ recursionClosedLevels P ℵ₀ := lamClosed_rec0 K D hD0
  have hls : ls K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
  let p : TupleOver K oneVertexShape P.scheme hμ X := pointOver K D hD0 ip a
  have hpidx : #p.idx ≤ ℵ₀ := by
    change #(PUnit.{u + 1}) ≤ ℵ₀
    exact Cardinal.mk_le_aleph0
  obtain ⟨y, ey, hyν, hS, hT⟩ :=
    infra_610_tied_free_lift P ℵ₀ le_rfl hμ hrec (Order.succ_le_of_lt h0) f trivial p rfl hpidx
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
  have hfreeM : General.IsTiedFreeMixed f p y ey :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  have hpn : ∀ (i : p.idx) (x : ((P.scheme.asSystem hμ X).obj (p.val i).1).carrier),
      p.incl.onVertex (p.val i).1 x ≠ (p.val i).2 := fun i x hx => hna x hx
  obtain ⟨seq, ht, -, hlong⟩ := infra_78_exists_seq_ge P ℵ₀ le_rfl hμ hrec
    (Order.succ_le_of_lt h0) p rfl hpidx (t := 1) (lt_of_lt_of_le one_lt_aleph0 h0.le)
  have hcout : ∀ w : Y.model.carrier, iy.onVertex PUnit.unit w ≠ c := by
    intro w hw
    exact infra_10_1_remaining P.scheme P.isWorkingPackage f trivial le_rfl p y ey
      ⟨Equiv.refl _⟩ hpn seq hlong ht hfreeM (ey PUnit.unit) w hw
  -- the free lift realizes `p₀`: its restriction to `X` is `tp(a/X)`
  have hcreal : D.realizes Hy.model
      ((iy.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0)) c := by
    obtain ⟨ρ, hρ, top, f1, f2, -, -, hcomm, hv⟩ := hS
    have hv1 := hv (ey PUnit.unit)
    have hac : f1.onVertex PUnit.unit a = f2.onVertex PUnit.unit c := by
      have := congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hρ top) => o.2)
        (show (⟨PUnit.unit, f1.onVertex PUnit.unit a⟩ :
            Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
          ⟨PUnit.unit, f2.onVertex PUnit.unit c⟩ from hv1)
      exact this
    have hstr1 : K.Strong (f1.onVertex PUnit.unit) := f1.onVertex_strong PUnit.unit
    have hstr2 : K.Strong (f2.onVertex PUnit.unit) := f2.onVertex_strong PUnit.unit
    have hipc : K.Strong ((ip.onVertex PUnit.unit).comp c0) :=
      K.strong_trans _ _ hc0 (ip.onVertex_strong PUnit.unit)
    have hiyc : K.Strong ((iy.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0)) :=
      K.strong_trans _ _ (K.strong_trans _ _ hc0 (f.onVertex_strong PUnit.unit))
        (iy.onVertex_strong PUnit.unit)
    have h1 : D.realizes top.model
        ((f1.onVertex PUnit.unit).comp ((ip.onVertex PUnit.unit).comp c0))
        (f1.onVertex PUnit.unit a) :=
      (D.realizes_strong hD _ (f1.onVertex PUnit.unit) Hp.mem top.mem hipc hstr1 a).mpr ha
    have hemb : (f1.onVertex PUnit.unit).comp ((ip.onVertex PUnit.unit).comp c0) =
        (f2.onVertex PUnit.unit).comp
          ((iy.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0)) := by
      ext m
      exact DFunLike.congr_fun (hcomm PUnit.unit) (c0 m)
    rw [hemb, hac] at h1
    exact (D.realizes_strong hD _ (f2.onVertex PUnit.unit) Hy.mem top.mem hiyc hstr2 c).mp h1
  -- Proposition 10.2: the two nonalgebraic realizations over `Y` are identified
  have hfc : K.Strong ((f.onVertex PUnit.unit).comp c0) :=
    K.strong_trans _ _ hc0 (f.onVertex_strong PUnit.unit)
  obtain ⟨N, h1, h2, hN, hh1, hh2, hcb, hYY⟩ :=
    D.unique_ext Y.model ((f.onVertex PUnit.unit).comp c0) Hy.model Hq.model
      (iy.onVertex PUnit.unit) (iq.onVertex PUnit.unit) c b Y.mem hfc Y.card Hy.mem Hq.mem
      Hy.card Hq.card (iy.onVertex_strong PUnit.unit) (iq.onVertex_strong PUnit.unit)
      hcreal hb hcout hnb
  obtain ⟨S, s, g1, g2, hSm, hs, hg1, hg2, hSc, hsg1, hsg2⟩ :=
    exists_section_two K D.lam0 hls h0.le hN h1 h2 hh1 hh2 Hy.card Hq.card
  let So : SMObject K D.lam0 := SMObject.ofModel S hSm hSc
  let eS := SMObject.ofModelEquiv S hSm hSc
  have heS : K.Strong eS.toEmbedding := strong_of_equiv K eS hSm
  let F1 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Hy) (P.scheme.asSystem hμ So) :=
    oneVertexArrow (eS.toEmbedding.comp g1) (K.strong_trans _ _ hg1 heS)
  let F2 : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Hq) (P.scheme.asSystem hμ So) :=
    oneVertexArrow (eS.toEmbedding.comp g2) (K.strong_trans _ _ hg2 heS)
  have hR : SameGaloisType y (pointOver K D hD0 iq b) (Equiv.refl idx) ey := by
    refine ⟨D.lam0, hμ, So, F1, F2, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext w
      change eS (g1 (iy.onVertex PUnit.unit w)) = eS (g2 (iq.onVertex PUnit.unit w))
      congr 1
      apply s.injective
      exact (hsg1 _).trans ((hYY w).trans (hsg2 _).symm)
    · intro i
      change (⟨(val i).1, F1.onVertex (val i).1 (val i).2⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hμ So)) =
        ⟨PUnit.unit, F2.onVertex PUnit.unit b⟩
      rw [hval i]
      refine Sigma.ext rfl (heq_of_eq ?_)
      change eS (g1 c) = eS (g2 b)
      congr 1
      apply s.injective
      exact (hsg1 _).trans (hcb.trans (hsg2 _).symm)
  have hidxlt : #idx < D.lam0 := by
    rw [← Cardinal.mk_congr ey]
    exact lt_of_le_of_lt hpidx h0
  have hmix : IsTiedFreeMixed f p y ey :=
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hT seq Z Z0 h1 h2 h3 h4
  have hcopy := infra_612_tiedFreeMixed_copy f p y (pointOver K D hD0 iq b) ey ey hR le_rfl
    hidxlt hmix
  have he : ey.trans ey.symm = Equiv.refl p.idx := Equiv.self_trans_symm ey
  have hcopy' : IsTiedFreeMixed f p (pointOver K D hD0 iq b) (Equiv.refl p.idx) := by
    rw [← he]
    exact hcopy
  exact fun seq {ι} Z Z0 h1 h2 h3 h4 => hcopy' seq Z Z0 h1 h2 h3 h4

end
end AEC
