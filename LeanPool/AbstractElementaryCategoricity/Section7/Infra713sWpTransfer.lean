/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sWfDefs
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra713sToLevel
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra73sAlt2OfBlock
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sM76Restrict
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra612sBaseChange

/-!
- result: Theorem 7.13 (product-independent lists), arbitrary working scheme
- step: tied products are invariant under Galois-type changes of the factors and the joint at the
  level of A
- excerpt: aec.tex 3062 "its products with finite selections of previous marks are still the
  original ones, since arrows preserve types."
- note: piece of `infra_713s_wf_products`; general-scheme counterpart of
  `infra_712_productTied_transfer` (Galois transitivity through middles at the level,
  `infra_79s_tiedFreeMixed_left_congr`). Proved (Dec 8). The single-model proof uses cross-level
  transitivity (`infra_612_galois_trans_cross_level_of_base_end`, recursion-closed levels), which
  has no general counterpart; instead the product witness is first moved to the level of `A`
  (`infra_713s_productTied_level`: level copies of the realization and of the lift, Definition
  5.2(2), Galois identifications pulled back inside one amalgam as in `infra_713s_to_level`), after
  which only same-level transitivity `infra_79s_galois_trans` is used (Section 7 preamble 2802 "All
  objects and extensions in a displayed type are at one eligible level"). Label: interpretation.
-/

@[expose] public section

namespace AEC
noncomputable section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}


/-- Bounded lists compare across an arrow, read from a list in the target. -/
theorem infra_713s_lt_of_arrow' {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {X : W.Object μ hμ} {Y : W.Object ν hν}
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν Y))
    {α : Type u} (ys : α → Occurrence K S (W.asSystem hν Y)) (hα : #α < μ) : #α < ν := by
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have a := W.vertex_card hμ X v
    have b := W.vertex_card hν Y v
    have : μ ≤ ν := by
      rw [← a, ← b]
      exact Cardinal.mk_le_of_injective (f.onVertex v).injective
    exact hα.trans_le this
  · have hα0 : IsEmpty α := ⟨fun a => hv ⟨(ys a).1⟩⟩
    rw [Cardinal.mk_eq_zero]
    exact lt_of_lt_of_le Cardinal.aleph0_pos (W.eligible_infinite ν hν)

/-- **Restriction of mixed tied freeness (any scheme).** Mixed-level form of
`infra_713s_wu_tiedFree_restrict`: a move along `g` pushes along `f` to a move along `g ≫ f`
(`diagram_preserved`). -/
theorem infra_713s_tiedFreeMixed_restrict {W : WorkingScheme K S} {μ ν ρ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible} {hρ : ρ ∈ W.eligible}
    {X : W.Object μ hμ} {A : W.Object ν hν} {B : W.Object ρ hρ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hν A))
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hρ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ X) (hidx : #p.idx < μ)
    (q : TupleOver K S W hρ B) (eB : p.idx ≃ q.idx)
    (h : General.IsTiedFreeMixed (SystemArrow.comp g f) p q eB) :
    General.IsTiedFreeMixed g p (q.restrict f hf) eB := by
  intro seq ι Z Z0 hκ hι hιμ hmove
  have hsum : #(p.idx ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιμ
  let fZ : ι → Occurrence K S (W.asSystem hρ B) := fun b => f.mapOcc (Z b)
  have hmove' : General.infra78IsMoveMixed (SystemArrow.comp g f) seq fZ Z0 := by
    intro i
    have h1 := hmove i
    let ys := seqJoint
      (fun j => (⟨(seq.family i j).1, g.onVertex (seq.family i j).1 (seq.family i j).2⟩ :
        Occurrence K S (W.asSystem hν A))) Z
    have hsν : #(p.idx ⊕ ι) < ν := infra_713s_lt_of_arrow' g ys hsum
    have hsρ : #(p.idx ⊕ ι) < ρ := infra_713s_lt_of_arrow' f (fun t => f.mapOcc (ys t)) hsν
    have h2 := W.diagram_preserved A B f hf ys hsν hsρ
    have hpush : (fun t => (⟨(ys t).1, f.onVertex (ys t).1 (ys t).2⟩ :
        Occurrence K S (W.asSystem hρ B))) =
        seqJoint (fun j => (⟨(seq.family i j).1,
          (SystemArrow.comp g f).onVertex (seq.family i j).1 (seq.family i j).2⟩ :
            Occurrence K S (W.asSystem hρ B))) fZ := by
      funext t
      cases t <;> rfl
    rw [hpush] at h2
    exact W.diagram_trans _ _ _ _ _ _ h1 h2
  exact h seq fZ Z0 hκ hι hιμ hmove'

/-- **A tied product has a witness at the level of `A` (any scheme).** Level copies of the
realization and of the lift (Definition 5.2(2)); the Galois identifications pull back inside one
amalgam (`infra_713s_sameGalois_pull`), tied freeness restricts along the copy arrow of the
realization and transfers to the copy of the lift by `diagram_preserved`. -/
theorem infra_713s_productTied_level {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {p q J : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ J.idx}
    (hfp : Finite p.idx) (hfq : Finite q.idx) (h : General.IsProductTied p q J e) :
    ∃ (x : TupleOver K S W hμ A) (ex : p.idx ≃ x.idx), x.ν = μ ∧
      SameGaloisType p x ex (Equiv.refl x.idx) ∧
      ∃ (y : TupleOver K S W x.hν x.host) (ey : q.idx ≃ y.idx), y.ν = μ ∧
        General.IsTiedFreeMixed x.incl q y ey ∧
        SameGaloisType J (x.join y) (e.symm.trans (Equiv.sumCongr ex ey))
          (Equiv.refl (x.idx ⊕ y.idx)) := by
  classical
  obtain ⟨x, ex, hS, y, ey, hT, hJ⟩ := h
  have hfx : Finite x.idx := Finite.of_equiv _ ex
  have hfy : Finite y.idx := Finite.of_equiv _ ey
  obtain ⟨x0, e0, rx, hx0, hrx, hR⟩ := infra_713s_level_copy hW x
    ((Cardinal.lt_aleph0_of_finite _).le.trans (W.eligible_infinite _ hμ))
  rcases x0 with ⟨ν0, hν0, H0, i0, hi0, idx0, v0⟩
  dsimp only at hx0 e0 rx hrx hR
  subst ν0
  let x0 : TupleOver K S W hμ A := ⟨μ, hν0, H0, i0, hi0, idx0, v0⟩
  -- the realization at the level
  have hS0 : SameGaloisType p x0 (ex.trans e0.symm) (Equiv.refl _) := by
    have h1 := infra_713s_sameGalois_pull (t' := x0) hrx hR (infra_73s_sgt_symm hS)
    exact infra_79s_sameGalois_reindex (infra_73s_sgt_symm h1) e0.symm _ _ (fun j => by simp)
      (fun j => by
        simp only [Equiv.refl_symm, Equiv.trans_refl, Equiv.symm_symm, Equiv.symm_apply_apply]
        rfl)
  -- the lift, restricted to the copy of the realization's host
  have hinc : SystemArrow.comp x0.incl rx = x.incl :=
    SystemArrow.ext (fun v => by ext a; exact hR.1 v a)
  have hidx : #q.idx < μ := (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  have hT0 : General.IsTiedFreeMixed x0.incl q (y.restrict rx hrx) ey := by
    rw [← hinc] at hT
    exact infra_713s_tiedFreeMixed_restrict x0.incl rx hrx q hidx y ey hT
  let y0 : TupleOver K S W hν0 H0 := y.restrict rx hrx
  have : Finite y0.idx := hfy
  obtain ⟨y1, e1, ry, hy1, hry, hR1⟩ := infra_713s_level_copy hW y0
    ((Cardinal.lt_aleph0_of_finite _).le.trans (W.eligible_infinite _ hν0))
  -- tied freeness of the level copy of the lift
  have hT1 : General.IsTiedFreeMixed x0.incl q y1 (ey.trans e1.symm) := by
    intro seq ι Z Z0 hlen hιτ hιν hmove
    have d := hT0 seq Z Z0 hlen hιτ hιν hmove
    have hsz : #(q.idx ⊕ ι) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidx hιν
    let xs1 := General.infra612Anchored (ey.trans e1.symm) y1.incl y1.val Z
    have hs1 : #(q.idx ⊕ ι) < y1.ν := by rw [hy1]; exact hsz
    have D := W.diagram_preserved y1.host y0.host ry hry xs1 hs1
      (infra_79s_lt_of_arrow ry xs1 hs1)
    have hpush : (fun t => (⟨(xs1 t).1, ry.onVertex (xs1 t).1 (xs1 t).2⟩ :
        Occurrence K S (W.asSystem y0.hν y0.host))) =
        General.infra612Anchored ey y0.incl y0.val Z := by
      funext t
      rcases t with k | j
      · have := hR1.2 (e1.symm (ey k))
        exact this.symm.trans (congrArg y0.val (e1.apply_symm_apply _))
      · change (⟨(Z j).1, ry.onVertex (Z j).1 (y1.incl.onVertex (Z j).1 (Z j).2)⟩ :
          Occurrence K S _) = ⟨(Z j).1, y0.incl.onVertex (Z j).1 (Z j).2⟩
        rw [hR1.1]
    rw [hpush] at D
    exact W.diagram_trans _ _ _ _ _ _ d (W.diagram_symm _ _ _ _ D)
  -- the joint at the level
  have hRJ : General.HostRel713 (x0.join y1) (x.join y) ry (Equiv.sumCongr e0 e1) := by
    refine ⟨fun v a => ?_, fun k => ?_⟩
    · change ry.onVertex v (y1.incl.onVertex v (x0.incl.onVertex v a)) =
        y.incl.onVertex v (x.incl.onVertex v a)
      rw [hR1.1 v, ← hR.1 v a]; rfl
    · rcases k with a | b
      · have hx := hR.2 a
        change (⟨(x.val (e0 a)).1, y.incl.onVertex _ (x.val (e0 a)).2⟩ : Occurrence K S _) =
          ⟨(x0.val a).1, ry.onVertex _ (y1.incl.onVertex _ (x0.val a).2)⟩
        rw [hx]
        change (⟨(x0.val a).1, y.incl.onVertex _ (rx.onVertex _ (x0.val a).2)⟩ :
          Occurrence K S _) = _
        rw [hR1.1]; rfl
      · exact hR1.2 b
  have hJ1 := infra_713s_sameGalois_pull (t' := x0.join y1) (t := x.join y) (r :=
    ry) hry hRJ (infra_73s_sgt_symm hJ)
  refine ⟨x0, ex.trans e0.symm, rfl, hS0, y1, ey.trans e1.symm, hy1, hT1, ?_⟩
  refine infra_79s_sameGalois_reindex (infra_73s_sgt_symm hJ1) (Equiv.sumCongr e0 e1).symm _ _
    ?_ ?_
  · intro j; rcases j with a | b <;> exact rfl
  · intro j
    rcases j with a | b
    · change Sum.inl a = Sum.inl (e0.symm (e0 a)); rw [e0.symm_apply_apply]
    · change Sum.inr b = Sum.inr (e1.symm (e1 b)); rw [e1.symm_apply_apply]

/-- **Transfer of tied products along Galois identifications (scheme).** -/
theorem infra_713s_wp_transfer (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) {A : W.Object μ hμ}
        {p q J p' q' J' : TupleOver K S W hμ A} {e : p.idx ⊕ q.idx ≃ J.idx}
        (e' : p'.idx ⊕ q'.idx ≃ J'.idx) (ep : p'.idx ≃ p.idx) (eq : q'.idx ≃ q.idx)
        (g : J'.idx ≃ J.idx),
        (∀ s, g (e' s) = e (Sum.map ep eq s)) →
        SameGaloisType p' p ep (Equiv.refl _) → SameGaloisType q' q eq (Equiv.refl _) →
        SameGaloisType J' J g (Equiv.refl _) →
        p.ν = μ → p'.ν = μ → q.ν = μ → q'.ν = μ → J.ν = μ → J'.ν = μ →
        Finite p'.idx → Finite q.idx → Finite J'.idx →
        General.IsProductTied p q J e → General.IsProductTied p' q' J' e' := by
  classical
  obtain ⟨T, hT, Htr⟩ := infra_79s_galois_trans W hW T5 hT5
  refine ⟨T, hT, ?_⟩
  intro μ hμT hμ A p q J p' q' J' e e' ep eq g hg hP hQ hJ hp hp' hq hq' hj hj' hfp hfq hfj h
  have hfp0 : Finite p.idx := Finite.of_equiv _ ep
  have hfq' : Finite q'.idx := Finite.of_equiv _ eq.symm
  have hfJ : Finite J.idx := Finite.of_equiv _ g
  have hfin : ∀ (α : Type u), Finite α → #α < μ := fun α _ =>
    (Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite _ hμ)
  obtain ⟨x, ex, hx, hSx, y, ey, hy, hT1, hJx⟩ := infra_713s_productTied_level hW hfp0 hfq h
  -- the realization: `p' ~ p ~ x`, middle at the level
  have hX : SameGaloisType p' x (ep.trans ex) (Equiv.refl _) := by
    have h2 : SameGaloisType p x (Equiv.refl _) ex.symm :=
      infra_79s_sameGalois_reindex hSx ex.symm _ _ (fun j => by simp) (fun j => by simp)
    have R := Htr μ μ hμT hμT hμ hμ le_rfl A p' p x ep (Equiv.refl _) ex.symm hp hp'.le hx.le
      (hfin _ hfp0) hP h2
    exact infra_79s_sameGalois_reindex R ex _ _ (fun j => by simp) (fun j => by simp)
  refine ⟨x, ep.trans ex, hX, y, eq.trans ey, ?_, ?_⟩
  · refine infra_79s_tiedFreeMixed_left_congr (q := q) (q' := q') x.incl ey eq hT1
      (fun {β} Z hβ => ?_)
    have hs : #(q.idx ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) (hfin _ hfq) hβ
    have D := infra_79s_diagramEq_of_sameGalois hQ Z (hq'.symm ▸ hs) (hq.symm ▸ hs)
    refine infra_612s_dEq_comp D (Sum.map eq id)
      (Sum.map_injective.2 ⟨eq.injective, Function.injective_id⟩) ?_ ?_
    · rintro (k | j)
      · change _ = typeJoint (p := q') Z (Sum.inl (eq.symm (eq k)))
        rw [Equiv.symm_apply_apply]
      · rfl
    · rintro (k | j) <;> rfl
  · let EJ : J.idx ≃ x.idx ⊕ y.idx := e.symm.trans (Equiv.sumCongr ex ey)
    have h2 : SameGaloisType J (x.join y) (Equiv.refl _) EJ.symm :=
      infra_79s_sameGalois_reindex hJx EJ.symm _ _ (fun j => by
        change j = e (Sum.map ex.symm ey.symm (Sum.map ex ey (e.symm j)))
        rcases hk : e.symm j with a | b <;>
          simp only [Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply] <;>
          rw [← hk, Equiv.apply_symm_apply])
        (fun j => rfl)
    have R := Htr μ μ hμT hμT hμ hμ le_rfl A J' J (x.join y) g (Equiv.refl _) EJ.symm hj
      hj'.le (by simpa [TupleOver.join] using hy.le) (hfin _ hfJ) hJ h2
    have hE : g.trans EJ = e'.symm.trans (Equiv.sumCongr (ep.trans ex) (eq.trans ey)) := by
      ext t
      obtain ⟨s, rfl⟩ := e'.surjective t
      rcases s with a | b <;> simp [EJ, hg]
    refine infra_79s_sameGalois_reindex R EJ _ _ (fun j => ?_)
      (fun j => (EJ.apply_symm_apply j).symm)
    rw [← hE]; simp

end
end AEC
