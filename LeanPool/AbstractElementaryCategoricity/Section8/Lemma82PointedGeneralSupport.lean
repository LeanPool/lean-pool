/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso
public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75IsoArbitrary
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation
public import LeanPool.AbstractElementaryCategoricity.Section6.Results

/-!
# Lemma 8.2 pointed clause, general-scheme partials

English: "Necessity of the displayed type condition follows from invariance."
The → direction of the pointed iff is scheme-general and needs no Prop 7.5.
The ← direction applies Prop 7.5 after extending all-domination to `X+(t,b)` and
transporting the other side along the base isomorphism.

Prop 7.5(2) is `infra_75_iso_arbitrary`: the union bijection over the common base
respects its names by `ComponentwiseIso.overBase`. Section 8 packaging
(`Section8Arrows`, prescriptions) stays on Lemma 8.2 tips that call the leaf.
Path A remains `infra_82_prop75_iso_general` / `infra_75_iso`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A vertexwise bijective system arrow has a two-sided inverse arrow (any shape). -/
theorem infra_82_inverse_arrow_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S}
    (e : SystemArrow K S X Y) (hbij : ∀ v, Function.Bijective (e.onVertex v)) :
    ∃ g : SystemArrow K S Y X,
      (∀ v x, e.onVertex v (g.onVertex v x) = x) ∧
      (∀ v x, g.onVertex v (e.onVertex v x) = x) := by
  classical
  let E : ∀ v, (X.obj v).carrier ≃[K.τ] (Y.obj v).carrier := fun v =>
    { toEquiv := Equiv.ofBijective _ (hbij v)
      map_fun' := fun φ x => (e.onVertex v).map_fun φ x
      map_rel' := fun r x => (e.onVertex v).map_rel r x }
  have hEg : ∀ v, (e.onVertex v).comp (E v).symm.toEmbedding =
      Language.Embedding.refl K.τ (Y.obj v).carrier := fun v => by
    ext y
    exact (E v).apply_symm_apply y
  refine ⟨⟨fun v => (E v).symm.toEmbedding, fun v => K.coherence _ _ (e.onVertex v)
      (K.strong_refl _ (Y.inK v)) (e.onVertex_strong v) (hEg v), ?_⟩,
    fun v x => (E v).apply_symm_apply x, fun v x => (E v).symm_apply_apply x⟩
  intro i j h
  ext y
  apply (e.onVertex j).injective
  simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
  have hL : e.onVertex j ((E j).symm (Y.edge h y)) = Y.edge h y :=
    (E j).apply_symm_apply _
  have hR : e.onVertex j (X.edge h ((E i).symm y)) =
      Y.edge h (e.onVertex i ((E i).symm y)) := by
    simpa [Language.Embedding.comp_apply] using
      DFunLike.congr_fun (e.comm h) ((E i).symm y)
  have hy : e.onVertex i ((E i).symm y) = y := (E i).apply_symm_apply y
  rw [hL, hR, hy]

/-- Relative isolation of `b` over `(t, c)` gives relative isolation of `(t, b)` over `c`. -/
theorem infra_82_isolated_absorb_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    {ι β γ : Type u} (t : ι → Occurrence K S (W.asSystem hμ Y))
    (b : β → Occurrence K S (W.asSystem hμ Y))
    (c : γ → Occurrence K S (W.asSystem hμ Y))
    (h : IsRelativelyIsolated (uIdx := β) (cIdx := ι ⊕ γ)
      (asTuple incl hincl (seqJoint b (seqJoint t c))) (Equiv.refl (β ⊕ (ι ⊕ γ)))) :
    IsRelativelyIsolated (uIdx := ι ⊕ β) (cIdx := γ)
      (asTuple incl hincl (seqJoint (Sum.elim t b) c)) (Equiv.refl ((ι ⊕ β) ⊕ γ)) := by
  obtain ⟨ι0, Z, hι, H⟩ := h
  refine ⟨ι0, Z, hι, fun q' e' hν hm hd => ?_⟩
  let A : (ι ⊕ β) ⊕ γ ≃ β ⊕ (ι ⊕ γ) :=
    (Equiv.sumCongr (Equiv.sumComm ι β) (Equiv.refl γ)).trans (Equiv.sumAssoc β ι γ)
  have hm' : SameGaloisType
      ((asTuple incl hincl (seqJoint b (seqJoint t c))).marginal (Equiv.refl _))
      (q'.marginal (e'.trans A)) (Equiv.refl β) (Equiv.refl β) := by
    rcases hm with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun j => hv (Sum.inr j)⟩
  have hd' : W.DiagramEq (X := Y) (Y := q'.host)
      (alignJoint (Equiv.refl _)
        (typeJoint (p := asTuple incl hincl (seqJoint b (seqJoint t c))) Z))
      (alignJoint (e'.trans A) (typeJoint (p := q') Z)) := by
    have hX := (W.diagram_reindex _ _ (Equiv.sumCongr A (Equiv.refl ι0)) _ _).1 hd
    have e1 : (fun x => alignJoint (Equiv.refl ((ι ⊕ β) ⊕ γ))
        (typeJoint (p := asTuple incl hincl (seqJoint (Sum.elim t b) c)) Z)
        ((Equiv.sumCongr A (Equiv.refl ι0)).symm x)) =
        alignJoint (Equiv.refl _)
          (typeJoint (p := asTuple incl hincl (seqJoint b (seqJoint t c))) Z) := by
      funext x
      rcases x with (j | (k | k)) | i <;> rfl
    have e2 : (fun x => alignJoint e' (typeJoint (p := q') Z)
        ((Equiv.sumCongr A (Equiv.refl ι0)).symm x)) =
        alignJoint (e'.trans A) (typeJoint (p := q') Z) := by
      funext x
      rcases x with (j | (k | k)) | i <;> rfl
    have key : ∀ {α : Type u} (xs xs' : α → Occurrence K S (W.asSystem hμ Y))
        (ys ys' : α → Occurrence K S (W.asSystem q'.hν q'.host)),
        xs = xs' → ys = ys' →
        W.DiagramEq (X := Y) (Y := q'.host) xs ys →
        W.DiagramEq (X := Y) (Y := q'.host) xs' ys' := by
      intro _ _ _ _ _ h1 h2 h; subst h1 h2; exact h
    exact key _ _ _ _ e1 e2 hX
  have H2 := H q' (e'.trans A) hν hm' hd'
  rcases H2 with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun j => ?_⟩
  have hs2 : ∀ j, (e'.trans A).symm (A j) = e'.symm j := fun j => by
    rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  have h1 := hv (A j)
  erw [hs2] at h1
  rcases j with (k | k) | k <;> exact h1

/-- All-domination over `X + b` gives all-domination over `X + (t, b)` for a bounded `t`. -/
theorem infra_82_allDominated_absorb_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    {ι β : Type u} (t : ι → Occurrence K S (W.asSystem hμ Y))
    (b : β → Occurrence K S (W.asSystem hμ Y))
    (hdom : AllDominated incl hincl β b) (hι : #ι < μ) :
    AllDominated incl hincl (ι ⊕ β) (Sum.elim t b) := fun γ c hc =>
  infra_82_isolated_absorb_general incl hincl t b c
    (hdom (ι ⊕ γ) (seqJoint t c)
      (WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite μ hμ) hι hc))

/-- Restricting both sides of a Galois equality along a base arrow (any scheme). -/
theorem infra_82_sameGalois_restrict_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ ν : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {A : W.Object μ hμ} {B : W.Object ν hν}
    (e : SystemArrow K S (W.asSystem hμ A) (W.asSystem hν B))
    (he : W.permitted (X := A) (Y := B) e)
    {t1 t2 : TupleOver K S W hν B} {ι : Type u}
    {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι} (h : SameGaloisType t1 t2 e1 e2) :
    SameGaloisType (t1.restrict e he) (t2.restrict e he) e1 e2 := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hval⟩
  exact congrArg (fun φ => φ.comp (e.onVertex v)) (hcomm v)

/-- Relative isolation transfers along a base isomorphism (two-sided inverse `g`). -/
theorem infra_82_isolated_base_iso_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (e : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (he : W.permitted (X := A) (Y := B) e)
    (g : SystemArrow K S (W.asSystem hμ B) (W.asSystem hμ A))
    (hg : W.permitted (X := B) (Y := A) g)
    (heg : ∀ v x, e.onVertex v (g.onVertex v x) = x)
    (hge : ∀ v x, g.onVertex v (e.onVertex v x) = x)
    (q₀ : TupleOver K S W hμ B) {uIdx cIdx : Type u}
    (eq : q₀.idx ≃ uIdx ⊕ cIdx) (h : IsRelativelyIsolated q₀ eq) :
    IsRelativelyIsolated (q₀.restrict e he) eq := by
  obtain ⟨ι, Z, hι, H⟩ := h
  refine ⟨ι, fun i => g.mapOcc (Z i), hι, fun q' e' hν hmarg hdiag => ?_⟩
  have h1 : SameGaloisType (q₀.marginal eq) ((q'.restrict g hg).marginal e')
      (Equiv.refl uIdx) (Equiv.refl uIdx) := by
    rcases infra_82_sameGalois_restrict_general g hg hmarg with
      ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hv⟩
    apply Language.Embedding.ext
    intro y
    have := congrArg (fun φ => φ y) (hc v)
    simp only [Language.Embedding.comp_apply] at this ⊢
    refine Eq.trans ?_ this
    change f1.onVertex v (q₀.incl.onVertex v y) =
      f1.onVertex v (q₀.incl.onVertex v (e.onVertex v (g.onVertex v y)))
    rw [heg]
  have hJ : typeJoint (p := q₀.restrict e he) (fun i => g.mapOcc (Z i)) =
      typeJoint (p := q₀) Z := by
    funext k
    rcases k with i | j
    · rfl
    · change (⟨(Z j).1, q₀.incl.onVertex (Z j).1
          (e.onVertex (Z j).1 (g.onVertex (Z j).1 (Z j).2))⟩ :
          Occurrence K S (W.asSystem q₀.hν q₀.host)) = _
      rw [heg]
      rfl
  have h2 : W.DiagramEq (X := q₀.host) (Y := (q'.restrict g hg).host)
      (alignJoint eq (typeJoint (p := q₀) Z))
      (alignJoint e' (typeJoint (p := q'.restrict g hg) Z)) := by
    rw [← hJ]
    exact hdiag
  have h3 := infra_82_sameGalois_restrict_general e he
    (H (q'.restrict g hg) e' hν h1 h2)
  rcases h3 with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, fun v => ?_, hv⟩
  apply Language.Embedding.ext
  intro y
  have := congrArg (fun φ => φ y) (hc v)
  simp only [Language.Embedding.comp_apply] at this ⊢
  refine this.trans ?_
  change f2.onVertex v (q'.incl.onVertex v (g.onVertex v (e.onVertex v y))) =
    f2.onVertex v (q'.incl.onVertex v y)
  rw [hge]

/-- Relative isolation of `(b, c)` transfers to the reindexed mark `(b ∘ τ, c)`. -/
theorem infra_82_isolated_reindex_mark_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {X Y : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hincl : W.permitted (X := X) (Y := Y) incl)
    {α β γ : Type u} (τ : α ≃ β) (b : β → Occurrence K S (W.asSystem hμ Y))
    (c : γ → Occurrence K S (W.asSystem hμ Y))
    (h : IsRelativelyIsolated (uIdx := β) (cIdx := γ) (asTuple incl hincl (seqJoint b c))
      (Equiv.refl (β ⊕ γ))) :
    IsRelativelyIsolated (uIdx := α) (cIdx := γ)
      (asTuple incl hincl (seqJoint (fun a => b (τ a)) c)) (Equiv.refl (α ⊕ γ)) := by
  obtain ⟨ι, Z, hι, H⟩ := h
  refine ⟨ι, Z, hι, fun q' e' hν hm hd => ?_⟩
  have hm' : SameGaloisType ((asTuple incl hincl (seqJoint b c)).marginal (Equiv.refl _))
      (q'.marginal (e'.trans (Equiv.sumCongr τ (Equiv.refl γ)))) (Equiv.refl β) (Equiv.refl β) := by
    rcases hm with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun j => ?_⟩
    obtain ⟨a, rfl⟩ := τ.surjective j
    have h1 := hv a
    have hs : (Equiv.sumCongr τ (Equiv.refl γ)).symm (Sum.inl (τ a)) = Sum.inl a := by
      simp [Equiv.sumCongr_symm]
    change (⟨(b (τ a)).1, f1.onVertex _ (b (τ a)).2⟩ : Occurrence K S _) =
      ⟨(q'.val (e'.symm ((Equiv.sumCongr τ (Equiv.refl γ)).symm (Sum.inl (τ a))))).1,
        f2.onVertex _ (q'.val (e'.symm ((Equiv.sumCongr τ (Equiv.refl γ)).symm (Sum.inl (τ a))))).2⟩
    rw [hs]
    exact h1
  have hd' : W.DiagramEq (X := Y) (Y := q'.host)
      (alignJoint (Equiv.refl _) (typeJoint (p := asTuple incl hincl (seqJoint b c)) Z))
      (alignJoint (e'.trans (Equiv.sumCongr τ (Equiv.refl γ))) (typeJoint (p := q') Z)) := by
    have hX := (W.diagram_reindex _ _
      (Equiv.sumCongr (Equiv.sumCongr τ (Equiv.refl γ)) (Equiv.refl ι)) _ _).1 hd
    have e1 : (fun x => alignJoint (Equiv.refl (α ⊕ γ))
        (typeJoint (p := asTuple incl hincl (seqJoint (fun a => b (τ a)) c)) Z)
        ((Equiv.sumCongr (Equiv.sumCongr τ (Equiv.refl γ)) (Equiv.refl ι)).symm x)) =
        alignJoint (Equiv.refl _) (typeJoint (p := asTuple incl hincl (seqJoint b c)) Z) := by
      funext x
      rcases x with (j | k) | i
      · simp [alignJoint, typeJoint, asTuple, seqJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
          Sum.map_inl]; rfl
      · simp [alignJoint, typeJoint, asTuple, seqJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
          Sum.map_inl]; rfl
      · simp [alignJoint, typeJoint, asTuple, Equiv.sumCongr_symm, Equiv.sumCongr_apply]; rfl
    have e2 : (fun x => alignJoint e' (typeJoint (p := q') Z)
        ((Equiv.sumCongr (Equiv.sumCongr τ (Equiv.refl γ)) (Equiv.refl ι)).symm x)) =
        alignJoint (e'.trans (Equiv.sumCongr τ (Equiv.refl γ))) (typeJoint (p := q') Z) := by
      funext x
      rcases x with (j | k) | i
      · simp [alignJoint, typeJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
      · simp [alignJoint, typeJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
      · simp [alignJoint, typeJoint, Equiv.sumCongr_symm, Equiv.sumCongr_apply]
    have key : ∀ {α : Type u} (xs xs' : α → Occurrence K S (W.asSystem hμ Y))
        (ys ys' : α → Occurrence K S (W.asSystem q'.hν q'.host)),
        xs = xs' → ys = ys' →
        W.DiagramEq (X := Y) (Y := q'.host) xs ys →
        W.DiagramEq (X := Y) (Y := q'.host) xs' ys' := by
      intro _ _ _ _ _ h1 h2 h; subst h1 h2; exact h
    exact key _ _ _ _ e1 e2 hX
  have H2 := H q' (e'.trans (Equiv.sumCongr τ (Equiv.refl γ))) hν hm' hd'
  rcases H2 with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun j => ?_⟩
  have hs2 : ∀ j, (e'.trans (Equiv.sumCongr τ (Equiv.refl γ))).symm
      ((Equiv.sumCongr τ (Equiv.refl γ)) j) = e'.symm j := fun j => by
    rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  have h1 := hv ((Equiv.sumCongr τ (Equiv.refl γ)) j)
  rcases j with a | k
  · change (⟨(b (τ a)).1, f1.onVertex _ (b (τ a)).2⟩ : Occurrence K S _) =
      ⟨(q'.val (e'.symm (Sum.inl a))).1, f2.onVertex _ (q'.val (e'.symm (Sum.inl a))).2⟩
    have h2 := h1
    erw [hs2] at h2
    exact h2
  · change (⟨(c k).1, f1.onVertex _ (c k).2⟩ : Occurrence K S _) =
      ⟨(q'.val (e'.symm (Sum.inr k))).1, f2.onVertex _ (q'.val (e'.symm (Sum.inr k))).2⟩
    have h2 := h1
    erw [hs2] at h2
    exact h2

/-- Necessity half of the pointed pair-isomorphism test (invariance). General `W`. -/
theorem infra_82_pointed_necessity {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (M N : MarkedPair K S W P)
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
    {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y))
    (arr : MarkedArrow K S W P M N)
    (hX : arr.onX = e) (hσ : arr.markMap = σ)
    (hmap : ∀ i, arr.onY.mapOcc (t i) = t' i) :
    (∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
        t i = M.incl.mapOcc x → t' i = N.incl.mapOcc (e.mapOcc x)) ∧
      SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
        (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _) := by
  subst hX hσ
  have hcomm : ∀ v x, arr.onY.onVertex v (M.incl.onVertex v x) =
      N.incl.onVertex v (arr.onX.onVertex v x) := fun v x =>
    congrArg (fun f => SystemArrow.onVertex f v x) arr.comm
  refine ⟨fun i x hx => ?_, ?_⟩
  · rw [← hmap i, hx]
    exact congrArg (Sigma.mk x.1) (hcomm x.1 x.2)
  · refine ⟨N.μ, N.hμ, N.Y, arr.onY, SystemArrow.refl _, arr.onY_arrow,
      W.structural_iso _ _ _ (W.isStructIso_refl _), fun v => ?_, fun i => ?_⟩
    · apply FirstOrder.Language.Embedding.ext
      intro x
      exact hcomm v x
    · rcases i with i | j
      · exact hmap i
      · exact arr.preserves_mark j


/-- Sufficiency half of the pointed pair-isomorphism test (← direction).
Takes the mark-retention half of Prop 7.5(2) at the pair level (`h75`, from the
first conjunct of `infra_75_iso_arbitrary` on a closed tail). Section 8 packaging
(`Section8Arrows`) stays here, not on the Prop 7.5 leaf. -/
theorem infra_82_pointed_sufficiency_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (M N : MarkedPair K S W P)
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (hbij : ∀ v, Function.Bijective (e.onVertex v))
    (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
    {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
    (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y))
    (hι : #ι < M.μ)
    (h : (∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)),
            t i = M.incl.mapOcc x → t' i = N.incl.mapOcc (e.mapOcc x)) ∧
          SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
            (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _))
    (h75 : ∀ {X Y Y₂ : W.Object M.μ M.hμ}
        (incl : SystemArrow K S (W.asSystem M.hμ X) (W.asSystem M.hμ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl)
        (incl₂ : SystemArrow K S (W.asSystem M.hμ X) (W.asSystem M.hμ Y₂))
        (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
        {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem M.hμ Y))
        (b₂ : bIdx → Occurrence K S (W.asSystem M.hμ Y₂)),
        #bIdx < M.μ →
        AllDominated incl hincl bIdx b →
        AllDominated incl₂ hincl₂ bIdx b₂ →
        SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
          (Equiv.refl bIdx) (Equiv.refl bIdx) →
        ∃ φ : SystemArrow K S (W.asSystem M.hμ Y) (W.asSystem M.hμ Y₂),
          W.IsStructIso (X := Y) (Y := Y₂) φ ∧
          SystemArrow.comp incl φ = incl₂ ∧
          ∀ i, φ.mapOcc (b i) = b₂ i) :
    ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧ arr.markMap = σ ∧
      (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
      ∀ i, arr.onY.mapOcc (t i) = t' i := by
  classical
  obtain ⟨-, hGal⟩ := h
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v0⟩ := hv
    have hlev : M.μ = N.μ := by
      have h1 : #((W.asSystem M.hμ M.X).obj v0).carrier = M.μ := W.vertex_card M.hμ M.X v0
      have h2 : #((W.asSystem N.hμ N.X).obj v0).carrier = N.μ := W.vertex_card N.hμ N.X v0
      rw [← h1, ← h2]
      exact Cardinal.mk_congr (Equiv.ofBijective _ (hbij v0))
    obtain ⟨μ, hμ, X, Y, incl, hincl, bIdx, b, eR, hreal, hdom⟩ := M
    obtain ⟨μ', hμ', X', Y', incl', hincl', bIdx', b', eR', hreal', hdom'⟩ := N
    simp only at hlev e he hbij σ t t' hι hGal harr h75 ⊢
    subst hlev
    have hg : W.permitted (X := X) (Y := Y') (SystemArrow.comp e incl') :=
      W.comp e incl' he hincl'
    obtain ⟨g, heg, hge⟩ := infra_82_inverse_arrow_general e hbij
    have hgPerm : W.permitted (X := X') (Y := X) g :=
      (harr (X := X') (Y := X) g).mpr ⟨fun v => g.onVertex_strong v,
        DD.preserves_inverse e g hge ((harr (X := X) (Y := X') e).mp he).2⟩
    have hAll : AllDominated incl hincl (ι ⊕ bIdx) (Sum.elim t b) :=
      infra_82_allDominated_absorb_general incl hincl t b hdom hι
    have hAll₂ : AllDominated (SystemArrow.comp e incl') hg (ι ⊕ bIdx)
        (Sum.elim t' (fun j => b' (σ j))) := by
      have d1 := infra_82_allDominated_absorb_general incl' hincl' t' b' hdom' hι
      intro γ c hc
      have h1 := infra_82_isolated_reindex_mark_general incl' hincl'
        (Equiv.sumCongr (Equiv.refl ι) σ) (Sum.elim t' b') c (d1 γ c hc)
      have hf : (fun a => Sum.elim t' b' (Equiv.sumCongr (Equiv.refl ι) σ a)) =
          Sum.elim t' (fun j => b' (σ j)) := by
        funext a; rcases a with a | a <;> rfl
      rw [hf] at h1
      exact infra_82_isolated_base_iso_general e he g hgPerm heg hge _ _ h1
    have hBlt : #(ι ⊕ bIdx) < μ := by
      have hfinB : Finite bIdx := Finite.of_equiv _ (eR.trans (P.arity hμ X)).symm
      exact WorkingScheme.sum_mk_lt_of_lt (W.eligible_infinite μ hμ) hι
        ((Cardinal.lt_aleph0_of_finite _).trans_le (W.eligible_infinite μ hμ))
    obtain ⟨φ, hφ, hcomp, hv⟩ :=
      h75 incl hincl (SystemArrow.comp e incl') hg (Sum.elim t b)
        (Sum.elim t' (fun j => b' (σ j))) hBlt hAll hAll₂ hGal
    refine ⟨⟨e, φ, he, W.structural_iso _ _ φ hφ, hcomp, σ, fun j => hv (Sum.inr j)⟩,
      rfl, rfl, W.isStructIso_bijective _ _ φ hφ, fun i => hv (Sum.inl i)⟩
  · -- Empty shape: arrows are vacuous; Section 8 arrows are componentwise strong.
    let φ : SystemArrow K S (W.asSystem M.hμ M.Y) (W.asSystem N.hμ N.Y) :=
      ⟨fun v => (hv ⟨v⟩).elim, fun v => (hv ⟨v⟩).elim, fun {i} _ _ => (hv ⟨i⟩).elim⟩
    have hφPerm : W.permitted (X := M.Y) (Y := N.Y) φ :=
      (harr (X := M.Y) (Y := N.Y) φ).mpr ⟨fun v => (hv ⟨v⟩).elim, DD.preserves_of_isEmpty hv φ⟩
    have hcomm : SystemArrow.comp M.incl φ = SystemArrow.comp e N.incl :=
      SystemArrow.ext fun v => (hv ⟨v⟩).elim
    have hmark : ∀ j, φ.mapOcc (M.b j) = N.b (σ j) := fun j => (hv ⟨(M.b j).1⟩).elim
    have hmap : ∀ i, φ.mapOcc (t i) = t' i := fun i => (hv ⟨(t i).1⟩).elim
    refine ⟨⟨e, φ, he, hφPerm, hcomm, σ, hmark⟩, rfl, rfl,
      fun v => (hv ⟨v⟩).elim, hmap⟩


/-- Glue `SameGaloisType t p` through an `exists_level_copy`-style witness of `p`, whose left
host-map is `refl` on `p.host` and whose right host-map `hj : Y → p.host` satisfies
`hj ∘ f = p.incl` and `hj (b i) = p.val i`. No amalgamation required. -/
theorem infra_82_sgt_trans_level_copy {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t : TupleOver K S W hμ A} {p : TupleOver K S W hμ A} {ι : Type u}
    {e1 : t.idx ≃ ι} {e2 : p.idx ≃ ι}
    (h : SameGaloisType t p e1 e2)
    (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ Y))
    (hf : W.permitted (X := A) (Y := Y) f)
    (b : p.idx → Occurrence K S (W.asSystem hμ Y))
    (hj : SystemArrow K S (W.asSystem hμ Y) (W.asSystem p.hν p.host))
    (hhj : W.permitted (X := Y) (Y := p.host) hj)
    (hcomm_copy : ∀ v, (hj.onVertex v).comp (f.onVertex v) = p.incl.onVertex v)
    (hval_copy : ∀ i, hj.mapOcc (b i) = p.val i) :
    SameGaloisType t (asTuple f hf b) e1 e2 := by
  rcases h with ⟨ρ, hρ, top, ft, fp, hft, hfp, hc, hv⟩
  refine ⟨ρ, hρ, top, ft, SystemArrow.comp hj fp, hft, W.comp hj fp hhj hfp, ?_, ?_⟩
  · intro v
    calc (ft.onVertex v).comp (t.incl.onVertex v)
        = (fp.onVertex v).comp (p.incl.onVertex v) := hc v
      _ = (fp.onVertex v).comp ((hj.onVertex v).comp (f.onVertex v)) := by rw [hcomm_copy]
      _ = ((SystemArrow.comp hj fp).onVertex v).comp (f.onVertex v) := by
            ext x; rfl
  · intro i
    have h1 := hv i
    change ft.mapOcc (t.val (e1.symm i)) =
      (SystemArrow.comp hj fp).mapOcc (b (e2.symm i))
    rw [SystemArrow.mapOcc_comp, hval_copy]
    exact h1

/-- Same-level copy of `p`, with the explicit `refl`/`hj` witness data of `exists_level_copy`. -/
theorem infra_82_level_copy_witness {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hdown : HasMixedDownward W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    (p : TupleOver K S W hμ A) (hp : #p.idx ≤ μ) :
    ∃ (Y : W.Object μ hμ) (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ Y))
      (_hf : W.permitted (X := A) (Y := Y) f)
      (b : p.idx → Occurrence K S (W.asSystem hμ Y))
      (hj : SystemArrow K S (W.asSystem hμ Y) (W.asSystem p.hν p.host))
      (_hhj : W.permitted (X := Y) (Y := p.host) hj),
      (∀ v, (hj.onVertex v).comp (f.onVertex v) = p.incl.onVertex v) ∧
      (∀ i, hj.mapOcc (b i) = p.val i) := by
  classical
  by_cases hv : Nonempty S.Vertex
  · obtain ⟨v⟩ := hv
    have hle : μ ≤ p.ν := by
      have a := W.vertex_card hμ A v
      have b := W.vertex_card p.hν p.host v
      exact a.symm.le.trans
        ((Cardinal.mk_le_of_injective (p.incl.onVertex v).injective).trans b.le)
    have hb : #(Occurrence K S (W.asSystem hμ A) ⊕ p.idx) ≤ μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact (add_le_add (General.cardOcc A) hp).trans
        (add_eq_self (W.eligible_infinite _ hμ)).le
    obtain ⟨Y, j, hj, hjr⟩ :=
      hdown.downward p.hν hμ p.host _ (Sum.elim p.incl.mapOcc p.val) hle hb
    obtain ⟨f, hf, hfj⟩ := General.factorImage p.incl j p.incl_arrow hj (fun a => hjr (.inl a))
    choose b hb using fun i => hjr (.inr i)
    refine ⟨Y, f, hf, b, j, hj, fun w => congrArg (fun φ => φ.onVertex w) hfj, fun i => (hb i).symm⟩
  · let f := SystemArrow.refl (W.asSystem hμ A)
    have hf : W.permitted A A f := W.structural_iso A A f (W.isStructIso_refl A)
    let b (i : p.idx) : Occurrence K S (W.asSystem hμ A) := (hv ⟨(p.val i).1⟩).elim
    refine ⟨A, f, hf, b, p.incl, p.incl_arrow, fun w => (hv ⟨w⟩).elim,
      fun i => (hv ⟨(p.val i).1⟩).elim⟩


/-- Finite index of a stationary prescription (via `arity`). -/
theorem infra_82_assign_idx_le {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (P : StationaryPrescription K S W)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (X : W.Object μ hμ) :
    #(P.assign hμ X).idx ≤ μ := by
  have hfin : Finite (P.assign hμ X).idx := Finite.of_equiv _ (P.arity hμ X).symm
  exact (Cardinal.lt_aleph0_of_finite _).le.trans (W.eligible_infinite μ hμ)

/-- The mark of `N`, read over `M.X` along the base iso `e` and reindexed by `σ`. -/
def infra82MarkOverIso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (M N : MarkedPair K S W P)
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx) :
    TupleOver K S W M.hμ M.X :=
  ⟨N.μ, N.hμ, N.Y, SystemArrow.comp e N.incl, W.comp e N.incl he N.incl_arrow, M.bIdx,
    fun j => N.b (σ j)⟩

/-- Mark-only Galois type along a base iso when both marks are empty. -/
theorem infra_82_mark_galois_along_empty {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P}
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e)
    (hlev : M.μ = N.μ)
    (hap : General.AmalgamationAt W M.hμ)
    (hE : IsEmpty M.bIdx) :
    ∃ σ : M.bIdx ≃ N.bIdx,
      SameGaloisType (asTuple M.incl M.incl_arrow M.b)
        (infra82MarkOverIso M N e he σ) (Equiv.refl _) (Equiv.refl _) := by
  classical
  obtain ⟨μ, hμ, X, Y, incl, hincl, bIdx, b, eM, hRealM, hdom⟩ := M
  obtain ⟨μ', hμ', X', Y', incl', hincl', bIdx', b', eN, hRealN, hdom'⟩ := N
  simp only at hlev e he hE ⊢
  revert hap
  subst hlev
  intro hap
  have := hE
  have : IsEmpty bIdx' :=
    (Equiv.isEmpty_congr
      (eM.trans (((P.arity hμ X).trans (P.arity hμ X').symm).trans eN.symm))).1 hE
  let σ : bIdx ≃ bIdx' := Equiv.equivOfIsEmpty bIdx bIdx'
  refine ⟨σ, ?_⟩
  obtain ⟨H, i, j, hi, hj, hmn⟩ :=
    hap X Y Y' incl (SystemArrow.comp e incl') hincl (W.comp e incl' he hincl')
  refine ⟨μ, hμ, H, i, j, hi, hj, fun v => congrArg (fun φ => φ.onVertex v) hmn, ?_⟩
  intro idx
  exact IsEmpty.elim hE idx

/-- Lift mark-only Galois equality to the empty-extra (`PEmpty ⊕ _`) form. -/
theorem infra_82_sgt_pempty_of_marks {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P}
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
    (h : SameGaloisType (asTuple M.incl M.incl_arrow M.b)
      (infra82MarkOverIso M N e he σ) (Equiv.refl _) (Equiv.refl _)) :
    SameGaloisType
      (asTuple M.incl M.incl_arrow (Sum.elim (fun i : PEmpty.{u + 1} => i.elim) M.b))
      (markedJointOver M N e he σ (fun i : PEmpty.{u + 1} => i.elim))
      (Equiv.refl _) (Equiv.refl _) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
  rcases i with i | j
  · exact i.elim
  · exact hv j

/-- Mark Galois along a base isomorphism (Path A `iso_single` bridge). -/
theorem infra_82_mark_galois_along {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    (hpack : IsWorkingPackage W) {M N : MarkedPair K S W P}
    (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X))
    (he : W.permitted (X := M.X) (Y := N.X) e)
    (hlev : M.μ = N.μ)
    (hap : General.AmalgamationAt W M.hμ) :
    ∃ σ : M.bIdx ≃ N.bIdx,
      SameGaloisType (asTuple M.incl M.incl_arrow M.b)
        (infra82MarkOverIso M N e he σ) (Equiv.refl _) (Equiv.refl _) := by
  classical
  by_cases hE : IsEmpty M.bIdx
  · exact infra_82_mark_galois_along_empty e he hlev hap hE
  obtain ⟨μ, hμ, X, Y, incl, hincl, bIdx, b, eM, hRealM, _hdom⟩ := M
  obtain ⟨μ', hμ', X', Y', incl', hincl', bIdx', b', eN, hRealN, _hdom'⟩ := N
  simp only at hlev e he hap hE ⊢
  subst hlev
  obtain ⟨e0, hFLfull⟩ := P.along e he
  obtain ⟨hFL, _hmaj⟩ := hFLfull
  let σ : bIdx ≃ bIdx' := eM.trans (e0.trans eN.symm)
  refine ⟨σ, ?_⟩
  let pM := P.assign hμ X
  let pN := P.assign hμ X'
  let tM : TupleOver K S W hμ X := asTuple incl hincl b
  let tN : TupleOver K S W hμ X' := asTuple incl' hincl' b'
  let tNr := tN.restrict e he
  let pNr := pN.restrict e he
  have hNr : SameGaloisType tNr pNr eN (Equiv.refl _) :=
    infra_82_sameGalois_restrict_general e he hRealN
  have hpM : #pM.idx ≤ μ := infra_82_assign_idx_le P X
  have hpNr : #pNr.idx ≤ μ := by
    change #(pN.idx) ≤ μ
    exact infra_82_assign_idx_le P X'
  obtain ⟨Yr, fr, hfr, br, hjr, hhjr, hcr, hvr⟩ :=
    infra_82_level_copy_witness hpack.2.1 pNr hpNr
  let qNr : TupleOver K S W hμ X := asTuple fr hfr br
  have hFL_q : SameGaloisType pM qNr e0 (Equiv.refl _) :=
    infra_82_sgt_trans_level_copy hFL Yr fr hfr br hjr hhjr hcr hvr
  have hNr_q : SameGaloisType tNr qNr eN (Equiv.refl _) :=
    infra_82_sgt_trans_level_copy hNr Yr fr hfr br hjr hhjr hcr hvr
  obtain ⟨Ym, fm, hfm, bm, hjm, hhjm, hcm, hvm⟩ :=
    infra_82_level_copy_witness hpack.2.1 pM hpM
  let qM : TupleOver K S W hμ X := asTuple fm hfm bm
  have h_qM_qNr : SameGaloisType qM qNr e0 (Equiv.refl _) :=
    SameGaloisType.symm
      (infra_82_sgt_trans_level_copy (SameGaloisType.symm hFL_q) Ym fm hfm bm hjm hhjm hcm hvm)
  have h_tM_qM : SameGaloisType tM qM eM (Equiv.refl _) :=
    infra_82_sgt_trans_level_copy hRealM Ym fm hfm bm hjm hhjm hcm hvm
  -- S1: qM ~ tNr along `(e0, eN)`; Path A then uses `swap_refl` of the
  -- `(e0.trans eN.symm, refl)` form. Keep the common-index form and finish by
  -- evaluating at `eM j`.
  have S1raw : SameGaloisType qM tNr e0 eN :=
    General.isolation_trans hpack hap rfl rfl rfl h_qM_qNr (SameGaloisType.symm hNr_q)
  have S1 : SameGaloisType qM tNr (e0.trans eN.symm) (Equiv.refl tNr.idx) := by
    rcases S1raw with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
    have h' := hv (eN i)
    -- Goal: match at `(e0.trans eN.symm).symm i = e0.symm (eN i)` vs `i`.
    erw [Equiv.symm_apply_apply eN i] at h'
    exact h'
  have S2 : SameGaloisType tM tNr eM (e0.trans eN.symm).symm :=
    General.isolation_trans hpack hap rfl rfl rfl h_tM_qM (SameGaloisType.swap_refl S1)
  rcases S2 with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun j => ?_⟩
  have hj := hval (eM j)
  erw [eM.symm_apply_apply j] at hj
  exact hj

end
end AEC
