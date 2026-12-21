/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfDefs
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWpTransfer
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sTargetPush
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma711Successor
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sExist
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sSymm
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sAssoc

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: Lemma 7.11, successor: the finite product rules for the tuple (x, b_i)
- excerpt: aec.tex 3060 "At a successor i + 1, the finite tuple (x, b_i) has product with every
  finite selection of earlier marks, by the finite product rules."
- note: piece of `infra_713s_wf_sc_prod`; general-scheme counterpart of `infra_711_succ_pair`
  (level-joint Proposition 6.12 symmetry/associativity: `infra_612s_symm`, `infra_612s_assoc`).
  Proved (Dec 8): verbatim port; the freeness of `b_{i₀}` is the pre-chain hypothesis `C.FreeAt
  i0`; cross-level transitivity and `infra_711_product_joint_transfer` are replaced by same-level
  `infra_79s_galois_trans` (`infra_713s_trans_base`) and `infra_713s_wp_transfer` (every joint is
  at the level of `A`); the model-independent index equivalences `infra711ConsEquiv`,
  `infra_711_equiv_aux(2)` are reused unchanged. Not a repair.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

/-- The pair `(x, bᵢ)` as a tuple over `M_δ` hosted with `x` (counterpart of `infra711PairUp`). -/
def infra713sPairUp {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {L : TupleList W hμ A} [LinearOrder L.δ]
    (C : General.TiedListPreChain L) (x : TupleOver K S W hμ (C.stage ⊤)) (i0 : L.δ) :
    TupleOver K S W hμ (C.stage ⊤) where
  ν := x.ν
  hν := x.hν
  host := x.host
  incl := x.incl
  incl_arrow := x.incl_arrow
  idx := (C.jointWith x 1 (fun _ => i0)).idx
  val := (C.jointWith x 1 (fun _ => i0)).val

/-- A tied product with a level-`μ` joint exists for a level first factor (any scheme; port of
`infra_711_product_exists_level`, via Theorem 6.10 `infra_610s_exist`). -/
theorem infra_713s_product_exists_level {W : WorkingScheme K S} {μ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (Hex : ∀ (hμ' : μ ∈ W.eligible), μ ≤ μ → ∀ {A' : W.Object μ hμ} {B : W.Object μ hμ'}
        (f : SystemArrow K S (W.asSystem hμ A') (W.asSystem hμ' B))
        (hf : W.permitted (X := A') (Y := B) f) (p : TupleOver K S W hμ A'),
        p.ν = μ → #p.idx < μ →
        ∃ (qB : TupleOver K S W hμ' B) (eB : p.idx ≃ qB.idx), qB.ν = μ ∧
          (∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ A')), #β < μ →
            W.DiagramEq (X := p.host) (Y := qB.host) (typeJoint (p := p) Z)
              (alignJoint eB.symm (typeJoint (p := qB.restrict f hf) Z))) ∧
          General.IsTiedFreeMixed f p qB eB)
    (p q : TupleOver K S W hμ A) (hp : p.ν = μ) (hq : q.ν = μ) (hqμ : #q.idx < μ) :
    ∃ (jt : TupleOver K S W hμ A) (e : p.idx ⊕ q.idx ≃ jt.idx),
      jt.ν = μ ∧ General.IsProductTied p q jt e := by
  rcases p with ⟨ν, hν, H, incl, hi, idx, val⟩
  simp only at hp
  subst hp
  obtain ⟨y, ey, hyν, -, hyT⟩ := Hex hν le_rfl (B := H) incl hi q hq hqμ
  let p : TupleOver K S W hμ A := ⟨ν, hν, H, incl, hi, idx, val⟩
  refine ⟨p.join y, Equiv.sumCongr (Equiv.refl _) ey, hyν, p, Equiv.refl _,
    SameGaloisType.refl p, y, ey, hyT, ?_⟩
  have hh : (Equiv.sumCongr (Equiv.refl p.idx) ey).symm.trans
      (Equiv.sumCongr (Equiv.refl p.idx) ey) = Equiv.refl (p.idx ⊕ y.idx) :=
    Equiv.symm_trans_self _
  exact hh ▸ SameGaloisType.refl (p.join y)

/-- Normalize a Galois identification so that the first side carries the identity. -/
theorem infra_713s_normalize {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ} {t1 t2 : TupleOver K S W hμ A} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι} (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType t2 t1 (Equiv.refl _) (e1.trans e2.symm) := by
  have h' := infra_612s_sameGalois_trans_equiv (infra_73s_sgt_symm h) e2.symm
  rw [Equiv.self_trans_symm] at h'
  exact h'

/-- Same-level transitivity in the shape of `infra_612_galois_trans_cross_level_of_base_end`. -/
theorem infra_713s_trans_base {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A : W.Object μ hμ}
    (Htr : ∀ (X : W.Object μ hμ) (p r1 r2 : TupleOver K S W hμ X) {I : Type u}
        (e0 : p.idx ≃ I) (e1 : r1.idx ≃ I) (e2 : r2.idx ≃ I),
        r1.ν = μ → p.ν ≤ μ → r2.ν ≤ μ → #I < μ →
        SameGaloisType p r1 e0 e1 → SameGaloisType r1 r2 e1 e2 → SameGaloisType p r2 e0 e2)
    {t1 t2 t3 : TupleOver K S W hμ A} (e12 : t1.idx ≃ t2.idx) (e32 : t3.idx ≃ t2.idx)
    (hf : Finite t2.idx) (h2 : t2.ν = μ) (h1 : t1.ν ≤ μ) (h3 : t3.ν ≤ μ)
    (h12 : SameGaloisType t1 t2 e12 (Equiv.refl t2.idx))
    (h32 : SameGaloisType t2 t3 (Equiv.refl t2.idx) e32) :
    SameGaloisType t1 t3 (e12.trans e32.symm) (Equiv.refl t3.idx) := by
  have R := Htr A t1 t2 t3 e12 (Equiv.refl _) e32 h2 h1 h3
    ((Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)) h12 h32
  have R' := infra_612s_sameGalois_trans_equiv R e32.symm
  rwa [Equiv.self_trans_symm] at R'

/-- **Lemma 7.11, successor: finite product rules (scheme).** -/
theorem infra_713s_wf_sc_pair (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X : W.Object μ hμ)
        (L : TupleList W hμ X) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ]
          (C : General.TiedListPreChain L),
        C.AllDominatedIncrement →
        ∀ (i0 : L.δ) (j : WithTop L.δ), (i0 : WithTop L.δ) ⋖ j → C.FreeAt i0 →
          ∀ x : TupleOver K S W hμ (C.stage ⊤), Finite x.idx → x.ν = μ → C.prodBelow x j →
            C.prodBelow (infra713sPairUp C x i0) (i0 : WithTop L.δ) := by
  classical
  obtain ⟨T1, h1, Hex0⟩ := infra_610s_exist W hW T5 hT5
  obtain ⟨T2, h2, Hsym⟩ := infra_612s_symm W hW T5 hT5
  obtain ⟨T3, h3, Has⟩ := infra_612s_assoc W hW T5 hT5
  obtain ⟨T4, h4, Htr⟩ := infra_79s_galois_trans W hW T5 hT5
  obtain ⟨T6, h6, Hwt⟩ := infra_713s_wp_transfer W hW T5 hT5
  refine ⟨T1 ∩ T2 ∩ T3 ∩ T4 ∩ T6, (((h1.inter h2).inter h3).inter h4).inter h6, ?_⟩
  rintro μ ⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m6⟩ hμ A L _ _ _ C _ i0 j h hF x hfin hxν hprod n ix hinj hlt
  have HtrA := Htr μ μ m4 m4 hμ hμ le_rfl
  have HexA := Hex0 μ μ m1 m1 hμ
  have HsymA := Hsym μ m2 hμ
  have HasA := Has μ m3 hμ
  have hfinI : ∀ i, Finite (L.indexAt i) := L.finite_each
  rcases x with ⟨ν, hν, H, xi, hxi, idx, val⟩
  simp only at hxν
  subst hxν
  have hfinx : Finite idx := hfin
  set x : TupleOver K S W hμ (C.stage ⊤) := ⟨ν, hν, H, xi, hxi, idx, val⟩ with hxdef
  have hlt' : ∀ (α : Type u), Finite α → #α < ν := fun α _ =>
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  let ix1 : Fin 1 → L.δ := fun _ => i0
  let ixc : Fin (n + 1) → L.δ := Fin.cons i0 ix
  have hlt0 : ∀ s, ix s < i0 := fun s => WithTop.coe_lt_coe.mp (hlt s)
  have hinjc : Function.Injective ixc :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨s, hs⟩ => (hlt0 s).ne hs, hinj⟩
  have hltj : ∀ s, ((ixc s : L.δ) : WithTop L.δ) < j := by
    intro s
    induction s using Fin.cases with
    | zero => exact h.lt
    | succ s => exact (hlt s).trans h.lt
  have hPQ := hprod 1 ix1 (fun a b _ => Subsingleton.elim a b) (fun _ => h.lt)
  have h₂ := hprod (n + 1) ixc hinjc hltj
  let s0 := C.step (le_top : (i0 : WithTop L.δ) ≤ ⊤)
  have hcnt : ∀ {m : ℕ} (ix' : Fin m → L.δ), #(Σ s : Fin m, L.indexAt (ix' s)) < ν :=
    fun ix' => hlt' _ inferInstance
  have hxc : #idx < ν := hlt' _ hfinx
  have hperm := W.structural_iso H H (SystemArrow.refl _) (W.isStructIso_refl H)
  have hcomm0 : ∀ v a, xi.onVertex v ((C.into ⊤).onVertex v a) =
      xi.onVertex v (s0.onVertex v ((C.into i0).onVertex v a)) := by
    intro v a
    rw [← C.into_step (le_top : (i0 : WithTop L.δ) ≤ ⊤) v]
    rfl
  -- `tp(b_{i₀}/M_{i₀})` free from `A`, pushed into `x`'s host
  let bT := asTuple s0 (C.step_arrow _) (C.mark i0 ⊤ (WithTop.coe_lt_top i0))
  have hfree : General.IsTiedFree (C.into (i0 : WithTop L.δ))
      (bT.restrict (C.into i0) (C.into_arrow _)) bT (Equiv.refl _) := hF
  have hIμ : #(L.indexAt i0) < ν := hlt' _ inferInstance
  have hpush := infra_75s_target_push (C.into (i0 : WithTop L.δ))
    (bT.restrict (C.into i0) (C.into_arrow _)) hIμ bT (Equiv.refl _) rfl xi hxi hfree
  let qB0 : TupleOver K S W hμ (C.stage (i0 : WithTop L.δ)) :=
    ⟨ν, hμ, H, SystemArrow.comp s0 xi, W.comp s0 xi (C.step_arrow _) hxi,
      L.indexAt i0, fun k => xi.mapOcc (C.mark i0 ⊤ (WithTop.coe_lt_top i0) k)⟩
  have hpush' : General.IsTiedFreeMixed (C.into (i0 : WithTop L.δ))
      (bT.restrict (C.into i0) (C.into_arrow _)) qB0 (Equiv.refl _) := hpush
  let B0 := C.selectionOver x 1 ix1
  let Bb := C.selectionOver x n ix
  let S2 := C.selectionOver x (n + 1) ixc
  let φ : B0.idx ≃ L.indexAt i0 :=
    { toFun := fun p => p.2
      invFun := fun k => ⟨0, k⟩
      left_inv := by
        rintro ⟨a, k⟩
        obtain rfl : a = 0 := Subsingleton.elim a 0
        rfl
      right_inv := fun _ => rfl }
  have hQ : General.IsTiedFreeMixed (C.into (i0 : WithTop L.δ)) B0 qB0
      (φ.trans (Equiv.refl _)) := by
    refine infra_79s_tiedFreeMixed_left_congr (C.into (i0 : WithTop L.δ))
      (q := bT.restrict (C.into i0) (C.into_arrow _)) (q' := B0) (qB :=
        qB0) (Equiv.refl _) φ hpush' ?_
    intro ι Z hι
    have hα : #(B0.idx ⊕ ι) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite _ hμ) (hcnt ix1) hι
    have d := W.diagram_preserved (C.stage ⊤) H xi hxi
      (fun t => typeJoint (p := bT.restrict (C.into i0) (C.into_arrow _)) Z (Sum.map φ id t))
      hα hα
    refine W.diagram_symm _ _ _ _ (infra_613s_diagramEq_of_eq d (fun t => rfl) ?_)
    rintro (k | z)
    · rfl
    · change (⟨(Z z).1, xi.onVertex (Z z).1 (s0.onVertex (Z z).1
          ((C.into i0).onVertex (Z z).1 (Z z).2))⟩ :
          Occurrence K S (W.asSystem hμ H)) =
        ⟨(Z z).1, xi.onVertex (Z z).1 ((C.into ⊤).onVertex (Z z).1 (Z z).2)⟩
      rw [hcomm0]
  -- `bBar` realized in `M_{i₀}`: `bBar ⊗ b_{i₀}`
  let xb : TupleOver K S W hμ A :=
    ⟨ν, hμ, C.stage (i0 : WithTop L.δ), C.into i0, C.into_arrow _, Bb.idx,
      fun p => C.mark (ix p.1) i0 (hlt p.1) p.2⟩
  have hSxb : SameGaloisType Bb xb (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨ν, hμ, H, SystemArrow.refl _, SystemArrow.comp s0 xi, hperm,
      W.comp s0 xi (C.step_arrow _) hxi, ?_, ?_⟩
    · intro v; ext a; exact hcomm0 v a
    · intro p
      change xi.mapOcc (C.mark (ix p.1) ⊤ _ p.2) =
        xi.mapOcc (s0.mapOcc (C.mark (ix p.1) i0 (hlt p.1) p.2))
      exact congrArg xi.mapOcc (C.mark_step (ix p.1) (hlt p.1) le_top p.2).symm
  let e₁ : Bb.idx ⊕ B0.idx ≃ (xb.join qB0).idx :=
    Equiv.sumCongr (Equiv.refl _) (φ.trans (Equiv.refl _))
  have hprodBB0 : General.IsProductTied Bb B0 (xb.join qB0) e₁ := by
    refine ⟨xb, Equiv.refl _, hSxb, qB0, φ.trans (Equiv.refl _), hQ, ?_⟩
    have hh : e₁.symm.trans e₁ = Equiv.refl _ := Equiv.symm_trans_self _
    exact hh ▸ SameGaloisType.refl (xb.join qB0)
  obtain ⟨J', e', hJ'ν, hJ'⟩ := infra_713s_product_exists_level HexA B0 Bb rfl rfl (hcnt ix)
  have Sy := HsymA A Bb B0 rfl rfl (hcnt ix) (hcnt ix1) (xb.join qB0) J' e₁ e' hprodBB0 hJ'
    (xb.join qB0) J' (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _)
    (SameGaloisType.refl _) rfl hJ'ν
  rw [Equiv.refl_trans, Equiv.refl_trans] at Sy
  have Sy' := infra_612s_sameGalois_trans_equiv Sy e₁
  rw [Equiv.symm_trans_self] at Sy'
  -- the selection `S2` is `xb.join qB0` reindexed
  let consE : B0.idx ⊕ Bb.idx ≃ S2.idx := infra711ConsEquiv L.indexAt i0 ix
  let κ : S2.idx ≃ (xb.join qB0).idx :=
    consE.symm.trans ((Equiv.sumCongr φ (Equiv.refl _)).trans (Equiv.sumComm _ _))
  have D1 : SameGaloisType S2 (xb.join qB0) κ (Equiv.refl _) := by
    refine ⟨ν, hμ, H, SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, ?_, ?_⟩
    · intro v; ext a; exact hcomm0 v a
    · rintro (p | a)
      · change xi.mapOcc (C.mark (ix p.1) ⊤ _ p.2) =
          xi.mapOcc (s0.mapOcc (C.mark (ix p.1) i0 (hlt p.1) p.2))
        exact congrArg xi.mapOcc (C.mark_step (ix p.1) (hlt p.1) le_top p.2).symm
      · rfl
  have hfS2 : Finite S2.idx := inferInstanceAs (Finite (Σ s : Fin (n + 1), L.indexAt (ixc s)))
  have hfB0 : Finite B0.idx := inferInstanceAs (Finite (Σ s : Fin 1, L.indexAt (ix1 s)))
  have hfBb : Finite Bb.idx := inferInstanceAs (Finite (Σ s : Fin n, L.indexAt (ix s)))
  have hfxq : Finite (xb.join qB0).idx := by
    have := hfBb; exact inferInstanceAs (Finite (Bb.idx ⊕ L.indexAt i0))
  have T := infra_713s_trans_base HtrA κ _ hfxq rfl le_rfl hJ'ν.le D1 Sy'
  have hQR : General.IsProductTied B0 Bb S2 consE :=
    Hwt _ m6 hμ (p := B0) (q := Bb) (J := J') (e := e') (p' := B0) (q' := Bb) (J' := S2) consE
      (Equiv.refl _) (Equiv.refl _) _
      (by
        have key : ∀ s, (κ.trans ((e'.symm.trans (Equiv.sumComm _ _)).trans e₁).symm) (consE s)
            = e' s := fun s =>
          (congrArg (fun t => ((e'.symm.trans (Equiv.sumComm _ _)).trans e₁).symm
            (((Equiv.sumCongr φ (Equiv.refl _)).trans (Equiv.sumComm _ _)) t))
            (Equiv.symm_apply_apply consE s)).trans (infra_711_equiv_aux e' φ s)
        rintro (s | s)
        · exact key (Sum.inl s)
        · exact key (Sum.inr s))
      (SameGaloisType.refl _) (SameGaloisType.refl _) T rfl rfl rfl rfl hJ'ν rfl hfB0 hfBb hfS2
      hJ'
  -- `(x, b_{i₀}) ⊗ bBar` by associativity
  let PQ := C.jointWith x 1 ix1
  let J2 := C.jointWith x (n + 1) ixc
  obtain ⟨J1, e1, hJ1ν, hJ1⟩ := infra_713s_product_exists_level HexA PQ Bb rfl rfl (hcnt ix)
  have As := HasA A (x.restrict (C.into ⊤) (C.into_arrow ⊤)) B0 rfl rfl hxc (hcnt ix1) Bb rfl
    (hcnt ix) PQ S2 J1 J2 (Equiv.refl _) consE e1 (Equiv.refl _) hPQ hJ1 hQR h₂ rfl rfl
    J1 J2 (Equiv.refl _) (Equiv.refl _) (SameGaloisType.refl _) (SameGaloisType.refl _) hJ1ν rfl
  rw [Equiv.refl_trans, Equiv.refl_trans] at As
  have As' := infra_713s_normalize As
  let Jg := C.jointWith (infra713sPairUp C x i0) n ix
  let m : Jg.idx ≃ J2.idx :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) consE)
  have D2 : SameGaloisType Jg J2 m (Equiv.refl _) := by
    refine ⟨ν, hμ, H, SystemArrow.refl _, SystemArrow.refl _, hperm, hperm, fun v => rfl, ?_⟩
    rintro (k | ⟨s, a⟩)
    · rfl
    · induction s using Fin.cases with
      | zero => rfl
      | succ s => rfl
  have hfJ2 : Finite J2.idx := inferInstanceAs (Finite (idx ⊕ Σ s : Fin (n + 1), L.indexAt (ixc s)))
  have T2 := infra_713s_trans_base HtrA m _ hfJ2 rfl le_rfl hJ1ν.le D2 As'
  have hfPQ : Finite PQ.idx := inferInstanceAs (Finite (idx ⊕ Σ s : Fin 1, L.indexAt (ix1 s)))
  have hfJg : Finite Jg.idx := inferInstanceAs
    (Finite ((idx ⊕ Σ s : Fin 1, L.indexAt (ix1 s)) ⊕ Σ s : Fin n, L.indexAt (ix s)))
  exact Hwt _ m6 hμ (p := PQ) (q := Bb) (J := J1) (e := e1) (p' := PQ) (q' := Bb) (J' := Jg)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) _
    (by rintro ((s | s) | s) <;> exact infra_711_equiv_aux2 e1 consE _)
    (SameGaloisType.refl _) (SameGaloisType.refl _) T2 rfl rfl rfl rfl hJ1ν rfl hfPQ hfBb hfJg hJ1

end
end AEC
