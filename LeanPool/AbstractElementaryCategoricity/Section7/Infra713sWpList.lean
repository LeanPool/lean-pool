/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfDefs
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWpTransfer
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sSymm
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sPerm

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: products in the list: each entry has the tied product with every finite selection of
  earlier entries
- excerpt: aec.tex 3053 "A list (b_i)_{i < δ} of finite tuples is product-independent over A if
  each finite sublist has the product of its marginal types over A."; 3062 "its products with
  finite selections of previous marks are still the original ones"
- note: piece of `infra_713s_wf_products`; general-scheme counterpart of `infra_712_products_L`
  (Definition 7.10 regrouped as `bᵢ ⊗ (selection)`: level copies `infra_712_finiteProduct_toLevel`,
  Proposition 6.12 symmetry/permutation). Proved (Dec 8): verbatim port, with the general level
  copies `infra_713s_level_copy` / `infra_713s_finite_to_level`, Proposition 6.12
  `infra_612s_exist` / `infra_612s_symm` / `infra_612s_perm`, the cross-level transitivity of the
  single-model proof replaced by same-level `infra_79s_galois_trans` (every middle and end is a
  level copy at the level of `A`), and the transfer `infra_713s_wp_transfer`. Not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The joint `bᵢ ⌢ (b_{ix 0}, …)` of a list entry and a selection, in the list's ambient (any
scheme; the single-model `TupleList.consJoint` is its `oneVertexShape` instance). -/
def General.consJoint {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} (L : TupleList W hμ A) (i : L.δ) (n : ℕ) (ix : Fin n → L.δ) :
    TupleOver K S W hμ A where
  ν := μ
  hν := hμ
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  idx := L.indexAt i ⊕ Σ s : Fin n, L.indexAt (ix s)
  val := fun
    | Sum.inl k => L.val i k
    | Sum.inr p => L.val (ix p.1) p.2

theorem infra_713s_sg_congr_left {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {t1 t2 : TupleOver K S W hμ A} {ι : Type u}
    {f f' : t1.idx ≃ ι} {g : t2.idx ≃ ι} (h : SameGaloisType t1 t2 f g)
    (hf : ∀ x, f x = f' x) : SameGaloisType t1 t2 f' g := Equiv.ext hf ▸ h

/-- Two Galois identifications through a level-`μ` middle compose (same-level transitivity
`infra_79s_galois_trans`; general form of `infra_712_gtrans`). -/
theorem infra_713s_gtrans {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}
    (Htr : ∀ (X : W.Object μ hμ) (p r1 r2 : TupleOver K S W hμ X) {I : Type u}
        (e0 : p.idx ≃ I) (e1 : r1.idx ≃ I) (e2 : r2.idx ≃ I),
        r1.ν = μ → p.ν ≤ μ → r2.ν ≤ μ → #I < μ →
        SameGaloisType p r1 e0 e1 → SameGaloisType r1 r2 e1 e2 → SameGaloisType p r2 e0 e2)
    {t1 t2 t3 : TupleOver K S W hμ A} {ι ι' : Type u}
    (a : t1.idx ≃ ι) (b : t2.idx ≃ ι) (c : t2.idx ≃ ι') (d : t3.idx ≃ ι')
    (h2 : t2.ν = μ) (h1 : t1.ν ≤ μ) (h3 : t3.ν ≤ μ) (hf : Finite t1.idx)
    (h12 : SameGaloisType t1 t2 a b) (h23 : SameGaloisType t2 t3 c d) :
    SameGaloisType t1 t3 ((a.trans b.symm).trans (c.trans d.symm)) (Equiv.refl _) := by
  have h12' := infra_612s_sameGalois_trans_equiv h12 b.symm
  rw [Equiv.self_trans_symm] at h12'
  have h23' := infra_612s_sameGalois_trans_equiv h23 c.symm
  rw [Equiv.self_trans_symm] at h23'
  have hfi : Finite t2.idx := Finite.of_equiv _ (a.trans b.symm)
  have R := Htr A t1 t2 t3 (a.trans b.symm) (Equiv.refl _) (d.trans c.symm) h2 h1 h3
    ((Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)) h12' h23'
  have R' := infra_612s_sameGalois_trans_equiv R (c.trans d.symm)
  have hE : (d.trans c.symm).trans (c.trans d.symm) = Equiv.refl _ := by ext; simp
  rwa [hE] at R'

/-- **7.12(1) products in the list (scheme).** -/
theorem infra_713s_wp_list (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ],
        General.ProductIndependentTied L →
        ∀ (i : L.δ) (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix → (∀ s, ix s < i) →
          General.IsProductTied (L.one i) (L.subConcat n ix) (General.consJoint L i n ix)
            (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hex⟩ := infra_612s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hsym⟩ := infra_612s_symm W hW T5 hT5
  obtain ⟨T3, h3, Hperm⟩ := infra_612s_perm W hW T5 hT5
  obtain ⟨T4, h4, Htr⟩ := infra_79s_galois_trans W hW T5 hT5
  obtain ⟨T6, h6, Hwt⟩ := infra_713s_wp_transfer W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4 ∩ T6, (((h1.inter h2).inter h3).inter h4).inter h6, ?_⟩
  rintro μ ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m6⟩ hμ A L _ _ _ hind i n ix hinj hlt
  have HtrA := Htr μ μ m4 m4 hμ hμ le_rfl
  have hfe := L.finite_each
  have hfin : ∀ (α : Type u), Finite α → #α < μ := fun α _ =>
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  have hcard : ∀ (α : Type u), Finite α → #α ≤ μ := fun α h => (hfin α h).le
  have hfS : ∀ m (jx : Fin m → L.δ), Finite (Σ s, (L.one (jx s)).idx) := fun m jx =>
    inferInstanceAs (Finite (Σ s, L.indexAt (jx s)))
  -- the last entry of an injective selection (port of `infra_712_products_L_snoc`)
  have snoc : ∀ (n : ℕ) (ixs : Fin (n + 1) → L.δ), Function.Injective ixs →
      General.IsProductTied (L.one (ixs (Fin.last n))) (L.subConcat n (fun s => ixs s.castSucc))
        (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc)) (Equiv.refl _) := by
    intro n ixs hinj
    obtain ⟨joint, E, hF, hS⟩ := hind (n + 1) ixs hinj
    obtain ⟨left, El, hleft, e, hP, hc1, hc2⟩ := hF
    have hfJ : Finite joint.idx := Finite.of_equiv _ E
    have hfL : Finite left.idx := Finite.of_equiv _ El
    obtain ⟨joint', eJ, rJ, hJν, hrJ, hRJ⟩ := infra_713s_level_copy hW joint (hcard _ hfJ)
    obtain ⟨left', eL, rL, hLν, hrL, hRL⟩ := infra_713s_level_copy hW left (hcard _ hfL)
    have hfL' : Finite left'.idx := Finite.of_equiv _ eL.symm
    have hfJ' : Finite joint'.idx := Finite.of_equiv _ eJ.symm
    have hfb : Finite (L.one (ixs (Fin.last n))).idx := hfe _
    have hP1 := infra_713s_productTied_pull_left hrL hRL
      (infra_713s_productTied_pull_joint hrJ hRJ hP)
    obtain ⟨J2, e2, hP2⟩ := Hex μ m1 hμ A (L.one (ixs (Fin.last n))) left' rfl hLν
      (hfin _ hfb) (hfin _ hfL')
    have hfJ2 : Finite J2.idx := Finite.of_equiv _ e2
    obtain ⟨J2', eJ2, rJ2, hJ2ν, hrJ2, hRJ2⟩ := infra_713s_level_copy hW J2 (hcard _ hfJ2)
    have hfJ2' : Finite J2'.idx := Finite.of_equiv _ eJ2.symm
    have hP2' := infra_713s_productTied_pull_joint hrJ2 hRJ2 hP2
    have hsym := Hsym μ m2 hμ A left' (L.one (ixs (Fin.last n))) hLν rfl (hfin _ hfL')
      (hfin _ hfb) joint' J2' _ _ hP1 hP2' joint' J2' (Equiv.refl _) (Equiv.refl _)
      (SameGaloisType.refl _) (SameGaloisType.refl _) hJν hJ2ν
    rw [Equiv.refl_trans, Equiv.refl_trans] at hsym
    -- the joint side
    let c : (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc)).idx ≃
        (L.subConcat (n + 1) ixs).idx :=
      (Equiv.sumComm _ _).trans ((Equiv.sumCongr El (Equiv.refl _)).trans (e.trans E.symm))
    have hcv : ∀ k, (L.subConcat (n + 1) ixs).val (c k) =
        (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc)).val k := by
      rintro (a | ⟨s, a⟩)
      · have hc : c (Sum.inl a) = ⟨Fin.last n, a⟩ := by
          change E.symm (e (Sum.inr a)) = _
          exact E.symm_apply_eq.2 (hc2 a).symm
        rw [hc]; rfl
      · have hc : c (Sum.inr ⟨s, a⟩) = ⟨s.castSucc, a⟩ := by
          change E.symm (e (Sum.inl (El ⟨s, a⟩))) = _
          exact E.symm_apply_eq.2 (hc1 s a).symm
        rw [hc]; rfl
    have hJ0 : SameGaloisType (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc))
        joint (c.trans E) (Equiv.refl _) := by
      obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hS
      refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun i => ?_⟩
      rw [← hcv, show c ((c.trans E).symm i) = E.symm i from c.apply_symm_apply (E.symm i)]
      exact hval i
    have hJ1 := infra_73s_sgt_symm (infra_713s_sameGalois_pull hrJ hRJ (infra_73s_sgt_symm hJ0))
    have hJ := infra_713s_gtrans HtrA _ _ _ _ hJν le_rfl hJ2ν.le
      (inferInstanceAs
        (Finite (L.indexAt (ixs (Fin.last n)) ⊕ Σ s : Fin n, L.indexAt (ixs s.castSucc))))
      hJ1 hsym
    -- the selection side
    obtain ⟨joint0, E0, hF0, hS0⟩ := hind n (fun s => ixs s.castSucc)
      (hinj.comp (Fin.castSucc_injective _))
    have hfJ0 : Finite joint0.idx := Finite.of_equiv _ E0
    obtain ⟨joint0', eJ0, r0, hJ0ν, hr0, hR0⟩ := infra_713s_level_copy hW joint0 (hcard _ hfJ0)
    have hQ1 := infra_73s_sgt_symm (infra_713s_sameGalois_pull hr0 hR0 (infra_73s_sgt_symm hS0))
    have hlev0 := infra_713s_finite_to_level hW n (fun s => L.one (ixs s.castSucc))
      (fun s => hfe _) joint0 E0 hF0 joint0' eJ0 r0 hr0 hR0
    have hlevL := infra_713s_finite_to_level hW n (fun s => L.one (ixs s.castSucc))
      (fun s => hfe _) left El hleft left' eL rL hrL hRL
    have hperm := Hperm μ m3 hμ A left' left' hLν hLν (hfin _ hfL') (hfin _ hfL') n
      (fun s => L.one (ixs s.castSucc))
      (fun s => ⟨rfl, hfin _ (hfe (ixs s.castSucc))⟩) 1
      joint0' left' _ _ hlev0 hlevL joint0' left' (Equiv.refl _) (Equiv.refl _)
      (SameGaloisType.refl _) (SameGaloisType.refl _) hJ0ν hLν
    rw [Equiv.refl_trans, Equiv.refl_trans] at hperm
    have hQ := infra_713s_gtrans HtrA _ _ _ _ hJ0ν le_rfl hLν.le
      (hfS n (fun s => ixs s.castSucc)) hQ1 hperm
    have hQ' : SameGaloisType (L.subConcat n (fun s => ixs s.castSucc)) left' (El.trans eL.symm)
        (Equiv.refl _) := by
      refine infra_713s_sg_congr_left hQ (fun x => ?_)
      have h : E0.symm (eJ0 ((E0.trans (eJ0.trans (Equiv.refl _)).symm) x)) = x := by
        change E0.symm (eJ0 (eJ0.symm (E0 x))) = x
        rw [eJ0.apply_symm_apply]; exact E0.symm_apply_apply x
      exact congrArg (El.trans eL.symm) h
    have hJ' : SameGaloisType (General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc))
        J2' ((Equiv.sumCongr (Equiv.refl _) (El.trans eL.symm)).trans (e2.trans eJ2.symm))
        (Equiv.refl _) := by
      refine infra_713s_sg_congr_left hJ (fun k => ?_)
      rcases k with a | y
      · have hE : E (c (Sum.inl a)) = e (Sum.inr a) := E.apply_symm_apply _
        have h1 : ((eL.sumCongr (Equiv.refl (L.one (ixs (Fin.last n))).idx)).trans
            (e.trans eJ.symm)).symm (eJ.symm (e (Sum.inr a))) = Sum.inr a :=
          Equiv.symm_apply_apply _ (Sum.inr a)
        change (e2.trans eJ2.symm) ((Equiv.sumComm _ _).symm
          (((eL.sumCongr (Equiv.refl (L.one (ixs (Fin.last n))).idx)).trans
            (e.trans eJ.symm)).symm (eJ.symm (E (c (Sum.inl a)))))) =
              (e2.trans eJ2.symm) (Sum.inl a)
        rw [hE, h1]
        rfl
      · have hE : E (c (Sum.inr y)) = e (Sum.inl (El y)) := E.apply_symm_apply _
        have h1 : ((eL.sumCongr (Equiv.refl (L.one (ixs (Fin.last n))).idx)).trans
            (e.trans eJ.symm)).symm (eJ.symm (e (Sum.inl (El y)))) =
              Sum.inl (eL.symm (El y)) := by
          rw [Equiv.symm_apply_eq]
          change _ = eJ.symm (e (Sum.inl (eL (eL.symm (El y)))))
          rw [eL.apply_symm_apply]
        change (e2.trans eJ2.symm) ((Equiv.sumComm _ _).symm
          (((eL.sumCongr (Equiv.refl (L.one (ixs (Fin.last n))).idx)).trans
            (e.trans eJ.symm)).symm (eJ.symm (E (c (Sum.inr y)))))) = (e2.trans eJ2.symm) _
        rw [hE, h1]
        rfl
    exact Hwt μ m6 hμ (p := L.one (ixs (Fin.last n))) (q := left')
      (J := J2') (e := e2.trans eJ2.symm) (p' := L.one (ixs (Fin.last n)))
      (q' := L.subConcat n (fun s => ixs s.castSucc))
      (J' := General.consJoint L (ixs (Fin.last n)) n (fun s => ixs s.castSucc))
      (Equiv.refl _) (Equiv.refl _) (El.trans eL.symm)
      ((Equiv.sumCongr (Equiv.refl _) (El.trans eL.symm)).trans (e2.trans eJ2.symm))
      (fun s => rfl) (SameGaloisType.refl _) hQ' hJ' rfl rfl hLν rfl hJ2ν rfl hfb hfL'
      (inferInstanceAs
        (Finite (L.indexAt (ixs (Fin.last n)) ⊕ Σ s : Fin n, L.indexAt (ixs s.castSucc))))
      hP2'
  -- apply it to the injective selection `snoc ix i` (port of `infra_712_products_L`)
  let ixs : Fin (n + 1) → L.δ := Fin.snoc (α := fun _ => L.δ) ix i
  have hinj' : Function.Injective ixs := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast t =>
        simp only [ixs, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (hlt t).ne
    | cast s =>
      induction b using Fin.lastCases with
      | last =>
        simp only [ixs, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (hlt s).ne
      | cast t =>
        simp only [ixs, Fin.snoc_castSucc] at hab
        rw [hinj hab]
  have key := snoc n ixs hinj'
  have e1 : ixs (Fin.last n) = i := Fin.snoc_last (α := fun _ => L.δ) _ _
  have e2 : (fun s : Fin n => ixs s.castSucc) = ix :=
    funext fun s => Fin.snoc_castSucc (α := fun _ => L.δ) _ _ _
  rw [e1, e2] at key
  exact key

end
end AEC
