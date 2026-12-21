/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7FreePoint
public import LeanPool.AbstractElementaryCategoricity.Section7.TiedListChain

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:340-342
- step: Their finite sublists have product type over M₀.
- excerpt: Take a strong section $N \leq_K B $ of size \(λ_{0}\) containing $ M_{0},$ Z, and all
  the copies. Their finite sublists have product type over $ M_{0}.$
- note: a family of points of a λ₀-section `Ns ⊇ M₀` whose finite duplicate-free sublists are
  products of copies of `p₀` (Definition 10.3) is a product-independent list of singletons over
  `M₀` in the sense of Definition 7.10 (`ProductIndependentTied`), in the single-model scheme at
  λ₀. The product of a prefix with the next point is witnessed by the tower clause of
  Definition 10.3 (`ProductAxioms.tower`) and `infra_10_7_free_point`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A realization of `p₀` is not a point of `M₀` (`p₀` is nonalgebraic). -/
theorem MinimalData.realizes_not_base {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) {N : Model K.τ} (f : Language.Embedding K.τ D.M0.carrier N.carrier)
    (hN : K.Mem N) (hf : K.Strong f) {v : N.carrier} (hv : D.realizes N f v) :
    ∀ m, f m ≠ v := by
  intro m hm
  subst hm
  have h := (D.realizes_strong hD (Language.Embedding.refl K.τ D.M0.carrier) f D.inM0 hN
    (K.strong_refl _ D.inM0) hf m).mp (by
      have he : f.comp (Language.Embedding.refl K.τ D.M0.carrier) = f := by
        ext x; rfl
      rw [he]; exact hv)
  exact D.nonalgebraic m h

/-- `M₀` as an object of the single-model scheme at `λ₀`. -/
noncomputable def M0obj (K : AbstractElementaryClass.{u}) (D : MinimalData K) :
    SMObject K D.lam0 :=
  SMObject.ofModel D.M0 D.inM0 D.card_eq

/-- The coding isomorphism of `M₀`. -/
noncomputable def M0equiv (K : AbstractElementaryClass.{u}) (D : MinimalData K) :
    D.M0.carrier ≃[K.τ] (M0obj K D).model.carrier :=
  SMObject.ofModelEquiv D.M0 D.inM0 D.card_eq

theorem M0equiv_strong (K : AbstractElementaryClass.{u}) (D : MinimalData K) :
    K.Strong (M0equiv K D).toEmbedding :=
  strong_of_equiv K (M0equiv K D) D.inM0


/-- A strong map between λ₀-models as an arrow between their coding objects. -/
noncomputable def codedArrow (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam : Cardinal.{u}} (hl : lam ∈ (singleModelDataOfCategorical K).eligible)
    {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N) (hMc : Model.card M = lam)
    (hNc : Model.card N = lam) (g : Language.Embedding K.τ M.carrier N.carrier)
    (hg : K.Strong g) :
    SystemArrow K oneVertexShape
      ((singleModelDataOfCategorical K).scheme.asSystem hl (SMObject.ofModel M hM hMc))
      ((singleModelDataOfCategorical K).scheme.asSystem hl (SMObject.ofModel N hN hNc)) :=
  oneVertexArrow
    (((SMObject.ofModelEquiv N hN hNc).toEmbedding.comp g).comp
      (SMObject.ofModelEquiv M hM hMc).symm.toEmbedding)
    (K.strong_trans _ _
      (strong_of_equiv K (SMObject.ofModelEquiv M hM hMc).symm (SMObject.ofModel M hM hMc).mem)
      (K.strong_trans _ _ hg (strong_of_equiv K (SMObject.ofModelEquiv N hN hNc) hN)))

theorem codedArrow_apply (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {lam : Cardinal.{u}} (hl : lam ∈ (singleModelDataOfCategorical K).eligible)
    {M N : Model K.τ} (hM : K.Mem M) (hN : K.Mem N) (hMc : Model.card M = lam)
    (hNc : Model.card N = lam) (g : Language.Embedding K.τ M.carrier N.carrier)
    (hg : K.Strong g) (x : M.carrier) :
    (codedArrow K hl hM hN hMc hNc g hg).onVertex PUnit.unit
        (SMObject.ofModelEquiv M hM hMc x) = SMObject.ofModelEquiv N hN hNc (g x) := by
  change SMObject.ofModelEquiv N hN hNc
      (g ((SMObject.ofModelEquiv M hM hMc).symm (SMObject.ofModelEquiv M hM hMc x))) = _
  rw [FirstOrder.Language.Equiv.symm_apply_apply]

/-- The list of singletons `(pt i)_{i ∈ δ}` of a λ₀-section `Ns ⊇ M₀`, over `M₀`. -/
noncomputable def ptList (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (Ns : Model K.τ) (hNs : K.Mem Ns)
    (hNsc : Model.card Ns = D.lam0) (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (hfs : K.Strong fs) (δ : Type u) (pt : δ → Ns.carrier) :
    TupleList (singleModelDataOfCategorical K).scheme hD0.2.1 (M0obj K D) where
  δ := δ
  host := SMObject.ofModel Ns hNs hNsc
  incl := codedArrow K hD0.2.1 D.inM0 hNs D.card_eq hNsc fs hfs
  incl_arrow := trivial
  indexAt := fun _ => PUnit.{u + 1}
  val := fun i _ => (SMObject.ofModel Ns hNs hNsc).occ (SMObject.ofModelEquiv Ns hNs hNsc (pt i))

instance ptList_finiteEach (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (Ns : Model K.τ) (hNs : K.Mem Ns)
    (hNsc : Model.card Ns = D.lam0) (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (hfs : K.Strong fs) (δ : Type u) (pt : δ → Ns.carrier) :
    (ptList K D hD0 Ns hNs hNsc fs hfs δ pt).FiniteEach :=
  ⟨fun _ => inferInstanceAs (Finite PUnit.{u + 1})⟩

/-- **Finite sublists have product type over `M₀`** (Definition 10.3 read in Definition 7.10). -/
theorem infra_10_7_list_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (Ns : Model K.τ)
    (hNs : K.Mem Ns) (hNsc : Model.card Ns = D.lam0)
    (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier) (hfs : K.Strong fs) (δ : Type u)
    (pt : δ → Ns.carrier)
    (hprod : ∀ l : List δ, l.Nodup → D.productCopies Ns fs (l.map pt)) :
    ProductIndependentTied (ptList K D hD0 Ns hNs hNsc fs hfs δ pt) := by
  classical
  let P := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  let L := ptList K D hD0 Ns hNs hNsc fs hfs δ pt
  let No : SMObject K D.lam0 := SMObject.ofModel Ns hNs hNsc
  let eN := SMObject.ofModelEquiv Ns hNs hNsc
  have heN : K.Strong eN.toEmbedding := strong_of_equiv K eN hNs
  have hreal : ∀ i, D.realizes Ns fs (pt i) := fun i =>
    (D.singleton Ns fs (pt i)).mp (by simpa using hprod [i] (List.nodup_singleton i))
  have key : ∀ (n : ℕ) (ix : Fin n → δ), Function.Injective ix →
      IsFiniteProductTied n (fun i => L.one (ix i)) (L.subConcat n ix) (Equiv.refl _) := by
    intro n
    induction n with
    | zero =>
      intro ix _
      change IsEmpty (Σ i : Fin 0, PUnit.{u + 1})
      infer_instance
    | succ n ih =>
      intro ix hinj
      refine ⟨L.subConcat n (fun i => ix i.castSucc), Equiv.refl _,
        ih _ (hinj.comp (Fin.castSucc_injective n)),
        (infra612SigmaLast (fun i : Fin (n + 1) => L.indexAt (ix i))).symm, ?_,
        fun i k => rfl, fun k => rfl⟩
      -- the model-level product and its tower
      let v : Ns.carrier := pt (ix (Fin.last n))
      let xs : List Ns.carrier := (List.ofFn fun i : Fin n => ix i.castSucc).map pt
      have hpc : D.productCopies Ns fs (xs ++ [v]) := by
        have h := hprod (List.ofFn ix) (List.nodup_ofFn.mpr hinj)
        rw [List.ofFn_succ', List.concat_eq_append, List.map_append] at h
        exact h
      obtain ⟨W, h, B', d0, dW, hW, hB', hh, hd0, hdW, hWc, hB'c, hcomp, hin, hout⟩ :=
        hD.tower Ns fs xs v hNs hfs hNsc hpc
      have hsel : ∀ s : Fin n, ∃ d, dW d = h (pt (ix s.castSucc)) := by
        intro s
        apply hin
        exact List.mem_map.mpr ⟨ix s.castSucc, (List.mem_ofFn' _ _).mpr ⟨s, rfl⟩, rfl⟩
      choose dsel hdsel using hsel
      let Wo : SMObject K D.lam0 := SMObject.ofModel W hW hWc
      let eW := SMObject.ofModelEquiv W hW hWc
      let Bo : SMObject K D.lam0 := SMObject.ofModel B' hB' hB'c
      let eB := SMObject.ofModelEquiv B' hB' hB'c
      have heW : K.Strong eW.toEmbedding := strong_of_equiv K eW hW
      let aXB := codedArrow K hμ D.inM0 hB' D.card_eq hB'c d0 hd0
      let aBW := codedArrow K hμ hB' hW hB'c hWc dW hdW
      let aNW := codedArrow K hμ hNs hW hNsc hWc h hh
      have hcompx : ∀ m, h (fs m) = dW (d0 m) := fun m => DFunLike.congr_fun hcomp m
      have hcomm : ∀ w : (M0obj K D).model.carrier,
          aNW.onVertex PUnit.unit (L.incl.onVertex PUnit.unit w) =
            aBW.onVertex PUnit.unit (aXB.onVertex PUnit.unit w) := by
        intro w
        obtain ⟨m, rfl⟩ := (M0equiv K D).surjective w
        have e1 : L.incl.onVertex PUnit.unit (M0equiv K D m) = eN (fs m) :=
          codedArrow_apply K hμ D.inM0 hNs D.card_eq hNsc fs hfs m
        have e2 : aXB.onVertex PUnit.unit (M0equiv K D m) = eB (d0 m) :=
          codedArrow_apply K hμ D.inM0 hB' D.card_eq hB'c d0 hd0 m
        rw [e1, e2]
        have e3 : aNW.onVertex PUnit.unit (eN (fs m)) = eW (h (fs m)) :=
          codedArrow_apply K hμ hNs hW hNsc hWc h hh (fs m)
        have e4 : aBW.onVertex PUnit.unit (eB (d0 m)) = eW (dW (d0 m)) :=
          codedArrow_apply K hμ hB' hW hB'c hWc dW hdW (d0 m)
        rw [e3, e4, hcompx]
      let x : TupleOver K oneVertexShape P.scheme hμ (M0obj K D) :=
        ⟨D.lam0, hμ, Bo, aXB, trivial, Σ _s : Fin n, PUnit.{u + 1},
          fun t => Bo.occ (eB (dsel t.1))⟩
      let y : TupleOver K oneVertexShape P.scheme hμ Bo := pointOver K D hD0 aBW (eW (h v))
      have hSx : SameGaloisType (L.subConcat n (fun i => ix i.castSucc)) x (Equiv.refl _)
          (Equiv.refl _) := by
        refine ⟨D.lam0, hμ, Wo, aNW, aBW, trivial, trivial, ?_, ?_⟩
        · intro u
          cases u
          ext w
          exact hcomm w
        · intro i
          refine Sigma.ext rfl (heq_of_eq ?_)
          change aNW.onVertex PUnit.unit (eN (pt (ix i.1.castSucc))) =
            aBW.onVertex PUnit.unit (eB (dsel i.1))
          rw [codedArrow_apply K hμ hNs hW hNsc hWc h hh,
            codedArrow_apply K hμ hB' hW hB'c hWc dW hdW, hdsel]
      have hvreal : D.realizes Ns fs v := hreal _
      have hfree : IsTiedFree aXB (L.one (ix (Fin.last n))) y (Equiv.refl _) := by
        refine infra_10_7_free_point K D hD hD0 (M0obj K D) Bo aXB (M0equiv K D).toEmbedding
          (M0equiv_strong K D) No L.incl (eN v) ?_ ?_ Wo aBW (eW (h v)) ?_ ?_
        · have he : (L.incl.onVertex PUnit.unit).comp (M0equiv K D).toEmbedding =
              eN.toEmbedding.comp fs := by
            ext m
            exact codedArrow_apply K hμ D.inM0 hNs D.card_eq hNsc fs hfs m
          exact (congrArg (fun e => D.realizes No.model e (eN v)) he).mpr
            ((D.realizes_strong hD fs eN.toEmbedding hNs No.mem hfs heN v).mpr hvreal)
        · intro w hw
          obtain ⟨m, rfl⟩ := (M0equiv K D).surjective w
          have e1 : L.incl.onVertex PUnit.unit (M0equiv K D m) = eN (fs m) :=
            codedArrow_apply K hμ D.inM0 hNs D.card_eq hNsc fs hfs m
          exact D.realizes_not_base hD fs hNs hfs hvreal m (eN.injective (e1.symm.trans hw))
        · have he : (aBW.onVertex PUnit.unit).comp
              ((aXB.onVertex PUnit.unit).comp (M0equiv K D).toEmbedding) =
              eW.toEmbedding.comp (h.comp fs) := by
            ext m
            change aBW.onVertex PUnit.unit (aXB.onVertex PUnit.unit (M0equiv K D m)) =
              eW (h (fs m))
            exact ((congrArg (aBW.onVertex PUnit.unit)
              (codedArrow_apply K hμ D.inM0 hB' D.card_eq hB'c d0 hd0 m)).trans
              (codedArrow_apply K hμ hB' hW hB'c hWc dW hdW (d0 m))).trans
              (congrArg eW (hcompx m).symm)
          have h1 : D.realizes W (h.comp fs) (h v) :=
            (D.realizes_strong hD fs h hNs hW hfs hh v).mpr hvreal
          exact (congrArg (fun e => D.realizes Wo.model e (eW (h v))) he).mpr
            ((D.realizes_strong hD (h.comp fs) eW.toEmbedding hW Wo.mem
              (K.strong_trans _ _ hfs hh) heW (h v)).mpr h1)
        · intro w hw
          obtain ⟨d, rfl⟩ := eB.surjective w
          have e1 : aBW.onVertex PUnit.unit (eB d) = eW (dW d) :=
            codedArrow_apply K hμ hB' hW hB'c hWc dW hdW d
          exact hout d (eW.injective (e1.symm.trans hw))
      refine ⟨x, Equiv.refl _, hSx, y, Equiv.refl _,
        fun seq {ι} Z Z0 h1 h2 h3 h4 => hfree seq Z Z0 h1 h2 h3 h4, ?_⟩
      refine ⟨D.lam0, hμ, Wo, aNW, SystemArrow.refl _, trivial, trivial, ?_, ?_⟩
      · intro u
        cases u
        ext w
        exact hcomm w
      · intro i
        rcases i with t | t
        · refine Sigma.ext rfl (heq_of_eq ?_)
          change aNW.onVertex PUnit.unit (eN (pt (ix t.1.castSucc))) =
            aBW.onVertex PUnit.unit (eB (dsel t.1))
          rw [codedArrow_apply K hμ hNs hW hNsc hWc h hh,
            codedArrow_apply K hμ hB' hW hB'c hWc dW hdW, hdsel]
        · refine Sigma.ext rfl (heq_of_eq ?_)
          change aNW.onVertex PUnit.unit (eN (pt (ix (Fin.last n)))) = eW (h v)
          rw [codedArrow_apply K hμ hNs hW hNsc hWc h hh]
  intro n ix hinj
  exact ⟨L.subConcat n ix, Equiv.refl _, key n ix hinj, SameGaloisType.refl _⟩

end
end AEC
