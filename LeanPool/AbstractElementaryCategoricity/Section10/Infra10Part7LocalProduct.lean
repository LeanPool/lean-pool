/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreePoint
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7TiedTools
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqFresh

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:352-356
- step: Z and x_j have product over A_j; by the identities of Proposition 6.12, x_j has product
  with Z.
- excerpt: For a later j \textless{} θ, its restriction to $ A_{j+1}$ is free over $ A_{j},$ so Z
  and $ x_{j}$ have product over $ A_{j}.$ The type of $ x_{j}$ over $ A_{j}$ is free from $
  M_{0}.$ The base-change identity in Proposition 6.12 therefore says that $ x_{j}$ has product
  with Z over $ M_{0}.$
- note: the scheme-level core of the step, at the level λ₀. Over a λ₀-object `S0 ⊇ M₀` inside
  `T`: points `pt 0, …, pt (n-1)` of `T` realizing `p₀`, each outside a λ₀-object containing
  `S0` and the earlier points (so each is free over it, `infra_10_7_free_point`), and a bounded
  test `Z ⊆ T` whose type over an object `U ⊇ S0` containing all the points is tied free from
  `S0`. Then `tp(pt, Z / S0)` is the left-bracketed product `pt 0 ⊗ ⋯ ⊗ pt (n-1) ⊗ Z`; by
  symmetry and associativity of the binary product (`infra_10_7_product_exchange`) it is also
  `Z ⊗ pt 0 ⊗ ⋯ ⊗ pt (n-1)`, which is realized by `Z` followed by a fresh product `w` of copies
  of `p₀` over `T` (`infra_10_7_st_uniq_fresh`). Independence of the product from the choices
  (`infra_10_7_product_unique`) identifies the two realizations in one amalgam `W` over `S0`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Appending one coordinate to `k` coordinates. -/
def stE1 (k : ℕ) : ULift.{u} (Fin k) ⊕ PUnit.{u + 1} ≃ ULift.{u} (Fin (k + 1)) where
  toFun := Sum.elim (fun i => ⟨i.down.castSucc⟩) (fun _ => ⟨Fin.last k⟩)
  invFun := fun i => if h : i.down.val < k then Sum.inl ⟨⟨i.down.val, h⟩⟩ else Sum.inr PUnit.unit
  left_inv := by
    rintro (i | i)
    · simp
    · simp
  right_inv := by
    intro i
    by_cases h : i.down.val < k
    · simp [h]
    · simp only [h, dite_false, Sum.elim_inr]
      apply ULift.ext
      apply Fin.ext
      change k = i.down.val
      have := i.down.2
      omega

/-- Appending one coordinate to `k` coordinates followed by a test. -/
def stE4 (k : ℕ) (β : Type u) :
    (ULift.{u} (Fin k) ⊕ β) ⊕ PUnit.{u + 1} ≃ ULift.{u} (Fin (k + 1)) ⊕ β :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm β PUnit)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (stE1 k) (Equiv.refl β))))

private theorem fresh_prefix_product {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    {S0 T : SMObject K D.lam0}
    (inclT : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 S0)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 T))
    (c0 : Language.Embedding K.τ D.M0.carrier S0.model.carrier) (hc0 : K.Strong c0)
    {Q : Model K.τ} (hQ : K.Mem Q) (hQc : Model.card Q = D.lam0)
    (e : Language.Embedding K.τ T.model.carrier Q.carrier) (he : K.Strong e)
    (w : List Q.carrier) {n : ℕ} (hwlen : w.length = n)
    (pt : ℕ → T.model.carrier)
    (hw : IsProductOverModel D ((inclT.onVertex PUnit.unit).comp c0) e w)
    {β : Type u} (zt : β → T.model.carrier) (k : ℕ) (hk : k < n)
    (hreal : D.realizes T.model ((inclT.onVertex PUnit.unit).comp c0) (pt k))
    (hptout : ∀ v, inclT.onVertex PUnit.unit v ≠ pt k) :
    let P := singleModelDataOfCategorical K
    let hμ : D.lam0 ∈ P.eligible := hD0.2.1
    let Qo := SMObject.ofModel Q hQ hQc
    let eQ := SMObject.ofModelEquiv Q hQ hQc
    let heQ := strong_of_equiv K eQ hQ
    let aTQ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ T) (P.scheme.asSystem hμ Qo) :=
      oneVertexArrow (eQ.toEmbedding.comp e) (K.strong_trans _ _ he heQ)
    let inclQ := SystemArrow.comp inclT aTQ
    let wk : ℕ → Q.carrier := fun j => w.getD j (e (pt 0))
    let zwK : ℕ → TupleOver K oneVertexShape P.scheme hμ S0 := fun j =>
      ⟨D.lam0, hμ, Qo, inclQ, trivial, ULift.{u} (Fin j) ⊕ β,
        Sum.elim (fun i => Qo.occ (eQ (wk i.down.val))) (fun t => Qo.occ (eQ (e (zt t))))⟩
    IsProductTied (zwK k) (pointOver K D hD0 inclT (pt k)) (zwK (k + 1)) (stE4 k β) := by
  classical
  intro P hμ Qo eQ heQ aTQ inclQ wk zwK
  let cT : Language.Embedding K.τ D.M0.carrier T.model.carrier :=
    (inclT.onVertex PUnit.unit).comp c0
  have hcT : K.Strong cT := K.strong_trans _ _ hc0 (inclT.onVertex_strong PUnit.unit)
  have hwk : ∀ i (hi : i < w.length), wk i = w[i] := fun i hi =>
    (List.getElem_eq_getD (h := hi) _).symm
  have hkw : k < w.length := hwlen ▸ hk
  obtain ⟨M', kk, b, hM', hkk, hb, hM'c, hkb, hprev, hout⟩ := hw.2 ⟨k, hkw⟩
  let Mo : SMObject K D.lam0 := SMObject.ofModel M' hM' hM'c
  let eM := SMObject.ofModelEquiv M' hM' hM'c
  have heM : K.Strong eM.toEmbedding := strong_of_equiv K eM hM'
  have heM' : K.Strong eM.symm.toEmbedding := strong_of_equiv K eM.symm Mo.mem
  let aSM : SystemArrow K oneVertexShape (P.scheme.asSystem hμ S0) (P.scheme.asSystem hμ Mo) :=
    oneVertexArrow ((eM.toEmbedding.comp b).comp (inclT.onVertex PUnit.unit))
      (K.strong_trans _ _ (inclT.onVertex_strong PUnit.unit) (K.strong_trans _ _ hb heM))
  let aMQ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Mo) (P.scheme.asSystem hμ Qo) :=
    oneVertexArrow ((eQ.toEmbedding.comp kk).comp eM.symm.toEmbedding)
      (K.strong_trans _ _ heM' (K.strong_trans _ _ hkk heQ))
  have haMQ : ∀ y : M'.carrier, aMQ.onVertex PUnit.unit (eM y) = eQ (kk y) := by
    intro y
    change eQ (kk (eM.symm (eM y))) = eQ (kk y)
    rw [FirstOrder.Language.Equiv.symm_apply_apply]
  have hsel : ∀ i : ℕ, i < k → ∃ y, kk y = wk i := by
    intro i hi
    obtain ⟨y, hy⟩ := hprev ⟨i, hi.trans hkw⟩ (Fin.mk_lt_mk.mpr hi)
    exact ⟨y, hy.trans (hwk i (hi.trans hkw)).symm⟩
  choose ysel hysel using hsel
  let x : TupleOver K oneVertexShape P.scheme hμ S0 :=
    ⟨D.lam0, hμ, Mo, aSM, trivial, ULift.{u} (Fin k) ⊕ β,
      Sum.elim (fun i => Mo.occ (eM (ysel i.down.val i.down.2)))
        (fun t => Mo.occ (eM (b (zt t))))⟩
  let y : TupleOver K oneVertexShape P.scheme hμ Mo := pointOver K D hD0 aMQ (eQ (wk k))
  have hcomm : ∀ u : S0.model.carrier, inclQ.onVertex PUnit.unit u =
      aMQ.onVertex PUnit.unit (aSM.onVertex PUnit.unit u) := by
    intro u
    change eQ (e (inclT.onVertex PUnit.unit u)) =
      aMQ.onVertex PUnit.unit (eM (b (inclT.onVertex PUnit.unit u)))
    exact ((haMQ _).trans (congrArg eQ (hkb _))).symm
  have hSx : SameGaloisType (zwK k) x (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨D.lam0, hμ, Qo, SystemArrow.refl _, aMQ, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext u
      exact hcomm u
    · intro i
      rcases i with i | t
      · refine Sigma.ext rfl (heq_of_eq ?_)
        change eQ (wk i.down.val) = aMQ.onVertex PUnit.unit (eM (ysel i.down.val i.down.2))
        rw [haMQ, hysel]
      · refine Sigma.ext rfl (heq_of_eq ?_)
        change eQ (e (zt t)) = aMQ.onVertex PUnit.unit (eM (b (zt t)))
        rw [haMQ]
        exact congrArg eQ (hkb (zt t)).symm
  have hfree : IsTiedFree aSM (pointOver K D hD0 inclT (pt k)) y (Equiv.refl _) := by
    refine infra_10_7_free_point K D hD hD0 S0 Mo aSM c0 hc0 T inclT (pt k) hreal
      hptout Qo aMQ (eQ (wk k)) ?_ ?_
    · have hemb : (aMQ.onVertex PUnit.unit).comp ((aSM.onVertex PUnit.unit).comp c0) =
          eQ.toEmbedding.comp (e.comp cT) := by
        ext m
        exact (hcomm (c0 m)).symm
      have h1 : D.realizes Q (e.comp cT) (wk k) := by
        rw [hwk k hkw]
        exact hw.1 _ (List.getElem_mem hkw)
      exact (congrArg (fun em => D.realizes Qo.model em (eQ (wk k))) hemb).mpr
        ((D.realizes_strong hD (e.comp cT) eQ.toEmbedding hQ Qo.mem
          (K.strong_trans _ _ hcT he) heQ (wk k)).mpr h1)
    · intro u hu
      obtain ⟨u', rfl⟩ := eM.surjective u
      have h1 : eQ (kk u') = eQ (wk k) := (haMQ u').symm.trans hu
      exact hout u' ((eQ.injective h1).trans (hwk k hkw))
  refine ⟨x, Equiv.refl _, hSx, y, Equiv.refl _,
    fun seq {ι} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4, ?_⟩
  refine ⟨D.lam0, hμ, Qo, SystemArrow.refl _, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
  · intro v
    cases v
    ext u
    exact hcomm u
  · intro i
    rcases i with (i | t) | i
    · refine Sigma.ext rfl (heq_of_eq ?_)
      change eQ (wk i.down.val) = aMQ.onVertex PUnit.unit (eM (ysel i.down.val i.down.2))
      rw [haMQ, hysel]
    · refine Sigma.ext rfl (heq_of_eq ?_)
      change eQ (e (zt t)) = aMQ.onVertex PUnit.unit (eM (b (zt t)))
      rw [haMQ]
      exact congrArg eQ (hkb (zt t)).symm
    · rfl

/-- **The test passes a product of free points (Proposition 6.12).** -/
theorem infra_10_7_local_product (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (S0 T : SMObject K D.lam0)
    (inclT : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 S0)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 T))
    (c0 : Language.Embedding K.τ D.M0.carrier S0.model.carrier) (hc0 : K.Strong c0)
    (n : ℕ) (pt : ℕ → T.model.carrier)
    (hreal : ∀ k, k < n → D.realizes T.model ((inclT.onVertex PUnit.unit).comp c0) (pt k))
    (hstage : ∀ k, k < n → ∃ (Sk : SMObject K D.lam0)
      (f : SystemArrow K oneVertexShape
        ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 S0)
        ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 Sk))
      (g : SystemArrow K oneVertexShape
        ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 Sk)
        ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 T)),
      (∀ x, g.onVertex PUnit.unit (f.onVertex PUnit.unit x) = inclT.onVertex PUnit.unit x) ∧
      (∀ i, i < k → ∃ w, g.onVertex PUnit.unit w = pt i) ∧
      ∀ w, g.onVertex PUnit.unit w ≠ pt k)
    (β : Type u) (hβ : #β < D.lam0) (zt : β → T.model.carrier)
    (U : SMObject K D.lam0)
    (fU : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 S0)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 U))
    (gU : SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 U)
      ((singleModelDataOfCategorical K).scheme.asSystem hD0.2.1 T))
    (hU : ∀ x, gU.onVertex PUnit.unit (fU.onVertex PUnit.unit x) = inclT.onVertex PUnit.unit x)
    (hUpt : ∀ k, k < n → ∃ w, gU.onVertex PUnit.unit w = pt k)
    (hZfree : IsTiedFree fU
      (⟨D.lam0, hD0.2.1, T, inclT, trivial, β, fun t => T.occ (zt t)⟩ :
        TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hD0.2.1 S0)
      (⟨D.lam0, hD0.2.1, T, gU, trivial, β, fun t => T.occ (zt t)⟩ :
        TupleOver K oneVertexShape (singleModelDataOfCategorical K).scheme hD0.2.1 U)
      (Equiv.refl _)) :
    ∃ (Q : Model K.τ) (e : Language.Embedding K.τ T.model.carrier Q.carrier)
      (w : List Q.carrier) (W : Model K.τ)
      (φ1 : Language.Embedding K.τ T.model.carrier W.carrier)
      (φ2 : Language.Embedding K.τ Q.carrier W.carrier),
      K.Mem Q ∧ K.Mem W ∧ K.Strong e ∧ K.Strong φ1 ∧ K.Strong φ2 ∧ Model.card Q = D.lam0 ∧
      w.length = n ∧ IsProductOverModel D ((inclT.onVertex PUnit.unit).comp c0) e w ∧
      (∀ x, φ1 (inclT.onVertex PUnit.unit x) = φ2 (e (inclT.onVertex PUnit.unit x))) ∧
      (∀ t, φ1 (zt t) = φ2 (e (zt t))) ∧
      ∀ (k : ℕ) (hk : k < w.length), φ1 (pt k) = φ2 (w[k]) := by
  classical
  let P := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  let σ : Cardinal.{u} := max ℵ₀ #β
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hσl : σ < D.lam0 := max_lt h0 hβ
  have hrec : D.lam0 ∈ recursionClosedLevels P σ := lamClosed_rec K D hD0 hσ hσl
  have hσμ : Order.succ σ ≤ D.lam0 := Order.succ_le_of_lt hσl
  have h0rec : D.lam0 ∈ recursionClosedLevels P ℵ₀ := lamClosed_rec0 K D hD0
  have hfinσ : ∀ k : ℕ, #(ULift.{u} (Fin k)) ≤ σ := fun k =>
    (Cardinal.lt_aleph0_of_finite _).le.trans hσ
  have hunitσ : #(PUnit.{u + 1}) ≤ σ := (Cardinal.lt_aleph0_of_finite _).le.trans hσ
  have hβσ : #β ≤ σ := le_max_right _ _
  have hsumσ : ∀ k : ℕ, #(ULift.{u} (Fin k) ⊕ β) ≤ σ := fun k => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hσ (hfinσ k) hβσ
  let cT : Language.Embedding K.τ D.M0.carrier T.model.carrier :=
    (inclT.onVertex PUnit.unit).comp c0
  have hcT : K.Strong cT := K.strong_trans _ _ hc0 (inclT.onVertex_strong PUnit.unit)
  have hptout : ∀ k, k < n → ∀ w, inclT.onVertex PUnit.unit w ≠ pt k := by
    intro k hk w hw
    obtain ⟨Sk, f, g, hgf, -, hout⟩ := hstage k hk
    exact hout (f.onVertex PUnit.unit w) ((hgf w).trans hw)
  -- the tuples over `S0`
  let aK : ℕ → TupleOver K oneVertexShape P.scheme hμ S0 := fun k =>
    ⟨D.lam0, hμ, T, inclT, trivial, ULift.{u} (Fin k), fun i => T.occ (pt i.down.val)⟩
  let pK : ℕ → TupleOver K oneVertexShape P.scheme hμ S0 := fun k =>
    pointOver K D hD0 inclT (pt k)
  let zS : TupleOver K oneVertexShape P.scheme hμ S0 :=
    ⟨D.lam0, hμ, T, inclT, trivial, β, fun t => T.occ (zt t)⟩
  let zU : TupleOver K oneVertexShape P.scheme hμ U :=
    ⟨D.lam0, hμ, T, gU, trivial, β, fun t => T.occ (zt t)⟩
  let azK : ℕ → TupleOver K oneVertexShape P.scheme hμ S0 := fun k =>
    ⟨D.lam0, hμ, T, inclT, trivial, ULift.{u} (Fin k) ⊕ β,
      Sum.elim (fun i => T.occ (pt i.down.val)) (fun t => T.occ (zt t))⟩
  -- the chain-side products
  have P1 : ∀ k, k < n → IsProductTied (aK k) (pK k) (aK (k + 1)) (stE1 k) := by
    intro k hk
    obtain ⟨Sk, f, g, hgf, hin, hout⟩ := hstage k hk
    choose sel hsel using hin
    let x : TupleOver K oneVertexShape P.scheme hμ S0 :=
      ⟨D.lam0, hμ, Sk, f, trivial, ULift.{u} (Fin k),
        fun i => Sk.occ (sel i.down.val i.down.2)⟩
    let y : TupleOver K oneVertexShape P.scheme hμ Sk := pointOver K D hD0 g (pt k)
    have hSx : SameGaloisType (aK k) x (Equiv.refl _) (Equiv.refl _) := by
      refine ⟨D.lam0, hμ, T, SystemArrow.refl _, g, trivial, trivial, ?_, ?_⟩
      · intro v
        cases v
        ext w
        exact (hgf w).symm
      · intro i
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact (hsel i.down.val i.down.2).symm
    have hfree : IsTiedFree f (pK k) y (Equiv.refl _) := by
      refine infra_10_7_free_point K D hD hD0 S0 Sk f c0 hc0 T inclT (pt k) (hreal k hk)
        (hptout k hk) T g (pt k) ?_ hout
      have he : (g.onVertex PUnit.unit).comp ((f.onVertex PUnit.unit).comp c0) = cT := by
        ext m
        exact hgf (c0 m)
      exact (congrArg (fun e => D.realizes T.model e (pt k)) he).mpr (hreal k hk)
    refine ⟨x, Equiv.refl _, hSx, y, Equiv.refl _,
      fun seq {ι} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4, ?_⟩
    refine ⟨D.lam0, hμ, T, SystemArrow.refl _, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext w
      exact (hgf w).symm
    · intro i
      rcases i with i | i
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact (hsel i.down.val i.down.2).symm
      · rfl
  have P2 : ∀ k, k ≤ n → IsProductTied (aK k) zS (azK k) (Equiv.refl _) := by
    intro k hk
    choose selU hselU using hUpt
    let x : TupleOver K oneVertexShape P.scheme hμ S0 :=
      ⟨D.lam0, hμ, U, fU, trivial, ULift.{u} (Fin k),
        fun i => U.occ (selU i.down.val (lt_of_lt_of_le i.down.2 hk))⟩
    have hSx : SameGaloisType (aK k) x (Equiv.refl _) (Equiv.refl _) := by
      refine ⟨D.lam0, hμ, T, SystemArrow.refl _, gU, trivial, trivial, ?_, ?_⟩
      · intro v
        cases v
        ext w
        exact (hU w).symm
      · intro i
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact (hselU i.down.val _).symm
    refine ⟨x, Equiv.refl _, hSx, zU, Equiv.refl _,
      fun seq {ι} Z Z0 h1 h2 h3 h4 => hZfree seq Z Z0 h1 h2 h3 h4, ?_⟩
    refine ⟨D.lam0, hμ, T, SystemArrow.refl _, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
    · intro v
      cases v
      ext w
      exact (hU w).symm
    · intro i
      rcases i with i | i
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact (hselU i.down.val _).symm
      · rfl
  have Qk : ∀ k, k < n → IsProductTied (azK k) (pK k) (azK (k + 1)) (stE4 k β) := fun k hk =>
    infra_10_7_product_exchange P σ hσ hμ hrec hσμ h0rec (aK k) (pK k) zS (aK (k + 1)) (azK k)
      (azK (k + 1)) (stE1 k) (Equiv.refl _) (Equiv.refl _) (stE4 k β) rfl rfl rfl rfl rfl rfl
      (hfinσ k) hunitσ hβσ (fun i => rfl) (fun t => rfl) (fun s => rfl) (P1 k hk)
      (P2 (k + 1) hk) (P2 k hk.le)
  -- the fresh product over `T`
  obtain ⟨Q, e, w, hQ, he, hQc, hwlen, hw⟩ :=
    infra_10_7_st_uniq_fresh K D hD hD0 hls0 T.model cT T.mem hcT T.card n
  let Qo : SMObject K D.lam0 := SMObject.ofModel Q hQ hQc
  let eQ := SMObject.ofModelEquiv Q hQ hQc
  have heQ : K.Strong eQ.toEmbedding := strong_of_equiv K eQ hQ
  let aTQ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ T) (P.scheme.asSystem hμ Qo) :=
    oneVertexArrow (eQ.toEmbedding.comp e) (K.strong_trans _ _ he heQ)
  let inclQ : SystemArrow K oneVertexShape (P.scheme.asSystem hμ S0) (P.scheme.asSystem hμ Qo) :=
    SystemArrow.comp inclT aTQ
  let wk : ℕ → Q.carrier := fun k => w.getD k (e (pt 0))
  have hwk : ∀ k (hk : k < w.length), wk k = w[k] := fun k hk => (List.getElem_eq_getD (h :=
    hk) _).symm
  let zwK : ℕ → TupleOver K oneVertexShape P.scheme hμ S0 := fun k =>
    ⟨D.lam0, hμ, Qo, inclQ, trivial, ULift.{u} (Fin k) ⊕ β,
      Sum.elim (fun i => Qo.occ (eQ (wk i.down.val))) (fun t => Qo.occ (eQ (e (zt t))))⟩
  have Tk : ∀ k, k < n → IsProductTied (zwK k) (pK k) (zwK (k + 1)) (stE4 k β) := fun k hk =>
    fresh_prefix_product D hD hD0 inclT c0 hc0 hQ hQc e he w hwlen pt hw zt k hk
      (hreal k hk) (hptout k hk)
  -- the two realizations have one type over `S0`
  have G : ∀ k, k ≤ n → SameGaloisType (azK k) (zwK k) (Equiv.refl _) (Equiv.refl _) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨D.lam0, hμ, Qo, aTQ, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
      · intro v
        cases v
        rfl
      · intro i
        rcases i with i | t
        · exact i.down.elim0
        · rfl
    | succ k ih =>
      intro hk
      have hU := infra_10_7_product_unique P σ hσ hμ hrec hσμ (azK k) (zwK k) (pK k)
        (azK (k + 1)) (zwK (k + 1)) (Equiv.refl _) (stE4 k β) (stE4 k β) rfl rfl rfl rfl rfl
        (hsumσ k) hunitσ (ih (Nat.le_of_succ_le hk)) (Qk k hk) (Tk k hk)
      have h2 := infra_612_sameGalois_trans_equiv hU (stE4 k β)
      refine infra_712u_sg_congr_right (infra_712_sg_congr_left h2
        (fun t => (stE4 k β).apply_symm_apply t)) (fun t => ?_)
      change (stE4 k β) ((Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).symm
        ((stE4 k β).symm t)) = t
      rcases h : (stE4 k β).symm t with a | b
      · exact (congrArg (stE4 k β) h.symm).trans ((stE4 k β).apply_symm_apply t)
      · exact (congrArg (stE4 k β) h.symm).trans ((stE4 k β).apply_symm_apply t)
  obtain ⟨ρ, hρ, top, f1, f2, -, -, hcomm, hv⟩ := G n le_rfl
  refine ⟨Q, e, w, top.model, f1.onVertex PUnit.unit,
    (f2.onVertex PUnit.unit).comp eQ.toEmbedding, hQ, top.mem, he,
    f1.onVertex_strong PUnit.unit,
    K.strong_trans _ _ heQ (f2.onVertex_strong PUnit.unit), hQc, hwlen, hw, ?_, ?_, ?_⟩
  · intro u
    exact DFunLike.congr_fun (hcomm PUnit.unit) u
  · intro t
    have h := hv (Sum.inr t)
    exact congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hρ top) => o.2)
      (show (⟨PUnit.unit, f1.onVertex PUnit.unit (zt t)⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
        ⟨PUnit.unit, f2.onVertex PUnit.unit (eQ (e (zt t)))⟩ from h)
  · intro k hk
    have h := hv (Sum.inl ⟨⟨k, hwlen ▸ hk⟩⟩)
    have h' := congrArg (fun o : Occurrence K oneVertexShape (P.scheme.asSystem hρ top) => o.2)
      (show (⟨PUnit.unit, f1.onVertex PUnit.unit (pt k)⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hρ top)) =
        ⟨PUnit.unit, f2.onVertex PUnit.unit (eQ (wk k))⟩ from h)
    rw [← hwk k hk]
    exact h'

end
end AEC
