/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Theorem713Products

/-!
# Theorem 7.13, clause (1a) for lists of length at most the level (cycle 90)

`infra_713_unique_short`: at the 7.12 levels, a well-ordered product-independent list of finite
tuples with `|δ| ≤ μ` and total length `≤ μ` has its whole type determined by its marginals among
product-independent lists of finite tuples (any index bijection; the order is transported).
Lemma 7.12 (1) supplies witnessing chains for both lists, Lemma 7.12 (2) identifies the wholes.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- **Theorem 7.13 (1a), `|δ| ≤ μ` (proved, cycle 90; level-wise at the 7.12 levels, cycle 91).** -/
theorem infra_713_unique_short (P : SingleModelData K) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hl : μ ∈ infra712Levels P) (X : P.scheme.Object μ hμ)
    (L L' : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
    [WellFoundedLT L.δ] [L'.FiniteEach] (e : L.δ ≃ L'.δ)
    (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i))
    (hδ : #L.δ ≤ μ) (hS1 : #(Σ i, L.indexAt i) ≤ μ)
    (hPI : ProductIndependentTied L) (hPI' : ProductIndependentTied L')
    (hm : ∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) :
    SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _) := by
  obtain ⟨ht, hc, hw⟩ := hl
  have hw0 : ℵ₀ ≤ infra75Wide P ℵ₀ := le_self_add
  have h0lt : ℵ₀ < μ := hw0.trans_lt hw
  have h0 : μ ∈ recursionClosedLevels P ℵ₀ := infra_712_recursionClosed_of_615 hc le_rfl h0lt
  have hex := lemma_7_12_existence P hμ ht hc h0 (Order.succ_le_of_lt h0lt)
    (infra_712_recursionClosed_of_615 hc hw0 hw) (Order.succ_le_of_lt hw) X
  let : LinearOrder L'.δ := LinearOrder.lift' e.symm e.symm.injective
  let eo : L.δ ≃o L'.δ :=
    { e with
      map_rel_iff' := fun {a b} => by
        change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b
        simp }
  have : WellFoundedLT L'.δ := eo.symm.toOrderEmbedding.wellFoundedLT
  have hδ' : #L'.δ ≤ μ := (Cardinal.mk_congr e).symm.le.trans hδ
  have hS2 : #(Σ i, L'.indexAt i) ≤ μ :=
    (Cardinal.mk_congr (Equiv.sigmaCongr e ei)).symm.le.trans hS1
  obtain ⟨C, -⟩ := hex L hδ hPI
  obtain ⟨C', -⟩ := hex L' hδ' hPI'
  have hb : ∀ i, #(L.indexAt i) < μ := fun i => haveI := L.finite_each i
    (Cardinal.lt_aleph0_of_finite _).trans h0lt
  have hM := infra_712u_marks P hμ ⟨ht, hc, hw⟩ X L L' eo ei hb hS1 hS2 C C' hm
  have hA' : SameGaloisType L.whole C.marksWhole (Equiv.sigmaCongr e ei)
      (Equiv.sigmaCongr e ei) :=
    infra_612_sameGalois_trans_equiv C.marksWhole_sameGalois.symm (Equiv.sigmaCongr e ei)
  have h1 := infra_712_trans_level P hμ h0 _ _ _ rfl rfl rfl hA' hM
  exact infra_712_trans_level P hμ h0 _ _ _ rfl rfl rfl h1 C'.marksWhole_sameGalois

section Nonempty
variable {P : SingleModelData K} {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
  {A : P.scheme.Object μ hμ}

/-- The sublist of nonempty entries. -/
def TupleList.nonemptyPart (L : TupleList P.scheme hμ A) : TupleList P.scheme hμ A where
  δ := {i : L.δ // Nonempty (L.indexAt i)}
  host := L.host
  incl := L.incl
  incl_arrow := L.incl_arrow
  indexAt k := L.indexAt k.1
  val k := L.val k.1

instance TupleList.nonemptyPart_finiteEach (L : TupleList P.scheme hμ A) [L.FiniteEach] :
    L.nonemptyPart.FiniteEach := ⟨fun k => L.finite_each k.1⟩

instance TupleList.nonemptyPartLinearOrder (L : TupleList P.scheme hμ A) [LinearOrder L.δ] :
    LinearOrder L.nonemptyPart.δ := inferInstanceAs (LinearOrder {i : L.δ // Nonempty (L.indexAt
      i)})

instance TupleList.nonemptyPart_wellFoundedLT (L : TupleList P.scheme hμ A) [LinearOrder L.δ]
    [WellFoundedLT L.δ] : WellFoundedLT L.nonemptyPart.δ :=
  inferInstanceAs (WellFoundedLT {i : L.δ // Nonempty (L.indexAt i)})

/-- The whole list re-indexed by its nonempty entries. -/
def TupleList.nonemptyEquiv (L : TupleList P.scheme hμ A) :
    (Σ i, L.indexAt i) ≃ (Σ k : L.nonemptyPart.δ, L.nonemptyPart.indexAt k) where
  toFun p := ⟨⟨p.1, ⟨p.2⟩⟩, p.2⟩
  invFun q := ⟨q.1.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem TupleList.nonemptyPart_card_le (L : TupleList P.scheme hμ A) :
    #L.nonemptyPart.δ ≤ #(Σ i, L.indexAt i) := by
  classical
  refine Cardinal.mk_le_of_injective (f := fun k : L.nonemptyPart.δ =>
    (⟨k.1, Classical.choice k.2⟩ : Σ i, L.indexAt i)) ?_
  intro a b h
  exact Subtype.ext (congrArg Sigma.fst h)

theorem TupleList.nonemptyPart_productIndependent (L : TupleList P.scheme hμ A)
    (h : ProductIndependentTied L) : ProductIndependentTied L.nonemptyPart := by
  intro n ix hix
  exact h n (fun s => (ix s).1) (fun a b hab => hix (Subtype.ext hab))

/-- Transport of `SameGaloisType` from the nonempty part to the whole list (left side). -/
theorem TupleList.sameGalois_of_nonemptyPart_left (L : TupleList P.scheme hμ A)
    {t : TupleOver K oneVertexShape P.scheme hμ A} {ι : Type u}
    (e1 : (Σ k : L.nonemptyPart.δ, L.nonemptyPart.indexAt k) ≃ ι) (e2 : t.idx ≃ ι)
    (H : SameGaloisType L.nonemptyPart.whole t e1 e2) :
    SameGaloisType L.whole t (L.nonemptyEquiv.trans e1) e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, h1, h2, hc, hv⟩ := H
  exact ⟨ρ, hρ, top, f1, f2, h1, h2, hc, fun i => hv i⟩

/-- Transport of `SameGaloisType` from the nonempty part to the whole list (right side). -/
theorem TupleList.sameGalois_of_nonemptyPart_right (L : TupleList P.scheme hμ A)
    {t : TupleOver K oneVertexShape P.scheme hμ A} {ι : Type u}
    (e1 : t.idx ≃ ι) (e2 : (Σ k : L.nonemptyPart.δ, L.nonemptyPart.indexAt k) ≃ ι)
    (H : SameGaloisType t L.nonemptyPart.whole e1 e2) :
    SameGaloisType t L.whole e1 (L.nonemptyEquiv.trans e2) := by
  obtain ⟨ρ, hρ, top, f1, f2, h1, h2, hc, hv⟩ := H
  exact ⟨ρ, hρ, top, f1, f2, h1, h2, hc, fun i => hv i⟩

end Nonempty

/-- **Theorem 7.13 (1a), all lengths (proved, cycle 91; was tip `infra_713_unique_long`).** Total
length at most the level, any `|δ|`: the nonempty entries form a sublist of size `≤ μ` with the
same whole type (`nonemptyPart`), to which `infra_713_unique_short` applies. -/
theorem infra_713_unique (P : SingleModelData K) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hl : μ ∈ infra712Levels P) (X : P.scheme.Object μ hμ)
    (L L' : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
    [WellFoundedLT L.δ] [L'.FiniteEach] (e : L.δ ≃ L'.δ)
    (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i))
    (hS1 : #(Σ i, L.indexAt i) ≤ μ)
    (hPI : ProductIndependentTied L) (hPI' : ProductIndependentTied L')
    (hm : ∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) :
    SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _) := by
  have hne : ∀ i, Nonempty (L.indexAt i) ↔ Nonempty (L'.indexAt (e i)) := fun i =>
    ⟨fun ⟨a⟩ => ⟨ei i a⟩, fun ⟨b⟩ => ⟨(ei i).symm b⟩⟩
  let en : L.nonemptyPart.δ ≃ L'.nonemptyPart.δ :=
    { toFun := fun k => ⟨e k.1, (hne k.1).1 k.2⟩
      invFun := fun k => ⟨e.symm k.1, (hne (e.symm k.1)).2 (by rw [e.apply_symm_apply]; exact k.2)⟩
      left_inv := fun k => Subtype.ext (e.symm_apply_apply k.1)
      right_inv := fun k => Subtype.ext (e.apply_symm_apply k.1) }
  let ein : ∀ k, L.nonemptyPart.indexAt k ≃ L'.nonemptyPart.indexAt (en k) := fun k => ei k.1
  have hδ : #L.nonemptyPart.δ ≤ μ := L.nonemptyPart_card_le.trans hS1
  have hS2 : #(Σ k, L.nonemptyPart.indexAt k) ≤ μ :=
    (Cardinal.mk_congr L.nonemptyEquiv).symm.le.trans hS1
  have Hn := infra_713_unique_short P hμ hl X L.nonemptyPart L'.nonemptyPart en ein hδ hS2
    (L.nonemptyPart_productIndependent hPI) (L'.nonemptyPart_productIndependent hPI')
    (fun k => hm k.1)
  have H1 := L.sameGalois_of_nonemptyPart_left _ _ Hn
  have H2 := L'.sameGalois_of_nonemptyPart_right _ _ H1
  have H3 := infra_612_sameGalois_trans_equiv H2 L'.nonemptyEquiv.symm
  exact infra_712u_sg_congr_right (infra_712_sg_congr_left H3 (fun _ => rfl)) (fun _ => rfl)

/-- **Definition 7.7, tied form (cycle 90; widened to the English level quantifier, cycle 91).**
English: "A bounded marginal type `p` satisfies the continuity condition used here if the
following holds at every sufficiently closed eligible level to which `p` is freely lifted.
Suppose `X₀ ≤ X₁ ≤ ⋯ (i < δ)` is a continuous chain at that level, its union is an object at that
level, and a fixed realization `b` in a coupled extension satisfies
`tp(b/Xᵢ) = tp(b/X₀)^fr_{Xᵢ}` (`i < δ`). Then the same equality holds over the union. The type at
`X₀` is required to be the appropriate free lift of `p`."
Formalized: there is a tail `T` of eligible levels ("sufficiently closed") such that at every
`μ' ∈ T` with `μ ≤ μ'` (a level to which `p`, at level `μ`, is freely lifted), for every
continuous same-level chain at `μ'` (`SameLevelChain`, union an object at `μ'`), every base arrow
`A → X₀` (mixed level `μ → μ'`; a class embedding, `permitted`, as the English base inclusion
`A ≤ X₀` is — ruling cycle 93; the chain maps `Xᵢ → Xⱼ` and `Xᵢ → ⋃` are class embeddings by
`SameLevelChain.le_arrow` / `toUnion_arrow`, as in the English), and every realization `b` over the
union at `μ'`: if `tp(b/X₀)` is
the tied free lift of `p` (`IsTiedFreeMixed`; for `μ' = μ` the shape of `IsTiedFree`) and
`tp(b/Xᵢ) = tp(b/X₀)^fr_{Xᵢ}` (tied) for every `i < δ`, then the same holds over the union.
**Ruling (cycle 94, option (a)):** "sufficiently closed" is made explicit: the tail `T` consists of
levels in `infra78ClosedTail P` (the Prop 7.8 closure tail: Lemma 7.6 / Prop 7.3 closure at every
infinite `σ` below the level), matching the English "every sufficiently closed eligible level".
Theorem 7.13 (2) (`infra_713_continuity`) supplies it with `T = infra712Levels P`. -/
def SatisfiesContinuityTied {K : AbstractElementaryClass.{u}} {P : SingleModelData K}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ}
    (p : TupleOver K oneVertexShape P.scheme hμ A) : Prop :=
  ∃ T, ∃ hT : Tail P.eligible T, T ⊆ infra78ClosedTail P ∧ ∀ μ' (hμ' : μ' ∈ T), μ ≤ μ' →
  ∀ (C : SameLevelChain P (Tail.mem hT hμ'))
    (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A)
      (P.scheme.asSystem (Tail.mem hT hμ') (C.obj 0 C.hlim.1)))
    (_hg : P.scheme.permitted (X := A) (Y := C.obj 0 C.hlim.1) g)
    (b : TupleOver K oneVertexShape P.scheme (Tail.mem hT hμ') C.unionObj) (e : p.idx ≃ b.idx),
    b.ν = μ' →
    IsTiedFreeMixed g p (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) e →
    (∀ (i : Ordinal.{u}) (hi : i < C.δ),
      IsTiedFree (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1))
        (b.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (Equiv.refl _)) →
    IsTiedFree (C.toUnion 0 C.hlim.1)
      (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) b (Equiv.refl _)

/-- **Theorem 7.13 (1b), level-wise (statement; open tip `infra_713_lift`).** -/
def infra713LiftStatement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra712Levels P →
    ∀ (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
      [WellFoundedLT L.δ], ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        (∀ (B : P.scheme.Object μ hμ)
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ B))
            (_hf : P.scheme.permitted (X := X) (Y := B) f)
            (q : TupleOver K oneVertexShape P.scheme hμ B)
            (eq : L.whole.idx ≃ q.idx),
          IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K oneVertexShape P.scheme hμ B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))
                joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : TupleOver K oneVertexShape P.scheme hμ B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _))

/-- **Theorem 7.13 (1b), product independence of the tied free lift (statement; open tip
`infra_713_lift_pi`).** English proof: "The finite projections of a free lift are the free lifts of
the finite projections, by Proposition 6.12. They are therefore the required products of the
lifted marginal types." -/
def infra713LiftPiStatement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra712Levels P →
    ∀ (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
      [WellFoundedLT L.δ], ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : P.scheme.Object μ hμ)
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ B))
            (_hf : P.scheme.permitted (X := X) (Y := B) f)
            (q : TupleOver K oneVertexShape P.scheme hμ B)
            (eq : L.whole.idx ≃ q.idx),
          IsTiedFree f L.whole q eq → q.ν = μ →
   ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
             ∃ (joint : TupleOver K oneVertexShape P.scheme hμ B)
               (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                 joint.idx),
               IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))
                 joint E ∧
               SameGaloisType
                 (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                 (Equiv.refl _)

/-- **Theorem 7.13 (1b), the tied free lift is determined by its finite data (statement; open tip
`infra_713_lift_det`).** English proof: "Applying witnessed uniqueness at the receiving base". -/
def infra713LiftDetStatement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra712Levels P →
    ∀ (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
      [WellFoundedLT L.δ], ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        ∀ (B : P.scheme.Object μ hμ)
            (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ B))
            (_hf : P.scheme.permitted (X := X) (Y := B) f)
            (q : TupleOver K oneVertexShape P.scheme hμ B)
            (eq : L.whole.idx ≃ q.idx),
          IsTiedFree f L.whole q eq → q.ν = μ →
          ∀ (q' : TupleOver K oneVertexShape P.scheme hμ B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _)

/-- **Theorem 7.13 (1b) from its two halves (proved glue, cycle 91).** -/
theorem infra_713_lift_of_parts (P : SingleModelData K) (h1 : infra713LiftPiStatement P)
    (h2 : infra713LiftDetStatement P) : infra713LiftStatement P :=
  fun hμ hl X L _ _ _ hPI hS B f hf q eq hq hqν =>
    ⟨h1 hμ hl X L hPI hS B f hf q eq hq hqν, h2 hμ hl X L hPI hS B f hf q eq hq hqν⟩

/-- **Theorem 7.13 (2), level-wise (statement; open tip `infra_713_continuity`).** -/
def infra713ContinuityStatement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra712Levels P →
    ∀ (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
      [WellFoundedLT L.δ], ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        SatisfiesContinuityTied L.whole

/-- **Theorem 7.13 (3), level-wise (statement; open tip `infra_713_realize`).** -/
def infra713RealizeStatement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra712Levels P →
    ∀ (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
      [WellFoundedLT L.δ], ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        (∃ (Y : P.scheme.Object μ hμ)
          (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
          (b : L.whole.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
          AllDominated f trivial L.whole.idx b ∧
          SameGaloisType L.whole (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) ∧
          ∃ (N : P.scheme.Object μ hμ)
            (h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ L.host)
              (P.scheme.asSystem hμ N))
            (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ N)),
            (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
            ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a))

/-- **Finite products from tied free factor and selection lifts (proved, cycle 92).** For a PI
list over `X` and an injective selection `ix`, if `qs s` are tied free lifts of the factors
`L.one (ix s)` and `qJ` one of the selection `L.subConcat n ix` along a permitted `f : X → B`
(all at the level), then `qJ` is the finite tied product of the `qs s`. -/
theorem infra_713_pi_core (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hl : μ ∈ infra712Levels P)
    (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [L.FiniteEach]
    (hPI : ProductIndependentTied L) (hS : #(Σ i, L.indexAt i) < μ)
    (B : P.scheme.Object μ hμ)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := X) (Y := B) f)
    (n : ℕ) (ix : Fin n → L.δ) (hinj : Function.Injective ix)
    (qs : Fin n → TupleOver K oneVertexShape P.scheme hμ B)
    (es : ∀ s, L.indexAt (ix s) ≃ (qs s).idx) (hqs : ∀ s, (qs s).ν = μ)
    (hTs : ∀ s, IsTiedFree f (L.one (ix s)) (qs s) (es s))
    (qJ : TupleOver K oneVertexShape P.scheme hμ B) (eJ : (Σ s, L.indexAt (ix s)) ≃ qJ.idx)
    (hqJ : qJ.ν = μ) (hTJ : IsTiedFree f (L.subConcat n ix) qJ eJ) :
    IsFiniteProductTied n qs qJ ((Equiv.sigmaCongrRight es).symm.trans eJ) := by
  classical
  obtain ⟨ht, hc, hw⟩ := hl
  have hw0 : ℵ₀ ≤ infra75Wide P ℵ₀ := le_self_add
  have h0lt : ℵ₀ < μ := hw0.trans_lt hw
  set σ : Cardinal.{u} := max ℵ₀ #(Σ i, L.indexAt i) with hσdef
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hσlt : σ < μ := max_lt h0lt hS
  have hrec : μ ∈ recursionClosedLevels P σ := infra_712_recursionClosed_of_615 hc hσ hσlt
  have hσμ : Order.succ σ ≤ μ := Order.succ_le_of_lt hσlt
  have hfin : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
  have hb : ∀ s, (L.one (ix s)).ν = μ ∧ #(L.one (ix s)).idx ≤ σ := fun s =>
    ⟨rfl, (Cardinal.lt_aleph0_of_finite (L.indexAt (ix s))).le.trans hσ⟩
  obtain ⟨joint0, E0, hF0, hS0⟩ := hPI n ix hinj
  have hfS : Finite (Σ s : Fin n, L.indexAt (ix s)) := inferInstance
  have hfJ0 : Finite joint0.idx := Finite.of_equiv (Σ s : Fin n, L.indexAt (ix s)) E0
  obtain ⟨joint0', eJ0, r0, hJ0ν, hr0, hR0⟩ :=
    infra_712_level_copy joint0 (infra_712_card_le_fin hμ)
  have hQ1 := (infra_712_sameGalois_pull hr0 hR0 hS0.symm).symm
  have hlev0 := infra_712_finiteProduct_toLevel n (fun s => L.one (ix s)) hfin joint0 E0 hF0
    joint0' eJ0 r0 hr0 hR0
  have hQ2 : SameGaloisType joint0' (L.subConcat n ix) (eJ0.trans E0.symm) (Equiv.refl _) := by
    have h := infra_612_sameGalois_trans_equiv hQ1.symm E0.symm
    exact infra_712u_sg_congr_right (infra_712_sg_congr_left h (fun t => rfl))
      (fun t => E0.symm_apply_apply t)
  have hsub : #(L.subConcat n ix).idx < μ :=
    (Cardinal.lt_aleph0_of_finite (Σ s : Fin n, L.indexAt (ix s))).trans h0lt
  have hTJ' : IsTiedFree f joint0' qJ ((eJ0.trans E0.symm).trans eJ) :=
    infra_712u_tiedFree_base_sameGalois f (L.subConcat n ix) joint0' rfl hJ0ν hsub
      (eJ0.trans E0.symm) hQ2 _ _ hTJ
  have H := infra_713_finite_base_change P σ hσ hμ hrec hσμ f hf n (fun s => L.one (ix s)) hb
    joint0' (E0.trans eJ0.symm) hJ0ν hlev0 qs es hqs hTs qJ _ hqJ hTJ'
  have hE : (Equiv.sigmaCongrRight es).symm.trans
      ((E0.trans eJ0.symm).trans ((eJ0.trans E0.symm).trans eJ)) =
      (Equiv.sigmaCongrRight es).symm.trans eJ := by
    ext t
    change eJ (E0.symm (eJ0 (eJ0.symm (E0 _)))) = eJ _
    exact congrArg eJ ((congrArg E0.symm (eJ0.apply_symm_apply _)).trans (E0.symm_apply_apply _))
  exact hE ▸ H.toPlain n _ _ _

/-- **Theorem 7.13 (1b), product independence, for a permitted base arrow (proved, cycle 92).**
The level copy of the PI product of the selection (`infra_712_finiteProduct_toLevel`) is a level
finite product with the selection's type; the projections of `q` are tied free lifts of the
factors and of the selection (`infra_713_tiedFree_reindex`, transferred along the Galois
identification by `infra_712u_tiedFree_base_sameGalois`), so `infra_713_finite_base_change`
makes the projection of `q` the finite product of the factor projections. -/
theorem infra_713_lift_pi_permitted (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hl : μ ∈ infra712Levels P)
    (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [L.FiniteEach]
    (hPI : ProductIndependentTied L) (hS : #(Σ i, L.indexAt i) < μ)
    (B : P.scheme.Object μ hμ)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := X) (Y := B) f)
    (q : TupleOver K oneVertexShape P.scheme hμ B) (eq : L.whole.idx ≃ q.idx)
    (hq : IsTiedFree f L.whole q eq) (hqν : q.ν = μ)
    (n : ℕ) (ix : Fin n → L.δ) (hinj : Function.Injective ix) :
    ∃ (joint : TupleOver K oneVertexShape P.scheme hμ B)
      (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃ joint.idx),
      IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))
        joint E ∧
      SameGaloisType
        (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
        (Equiv.refl _) := by
  classical
  obtain ⟨ht, hc, hw⟩ := hl
  have hw0 : ℵ₀ ≤ infra75Wide P ℵ₀ := le_self_add
  have h0lt : ℵ₀ < μ := hw0.trans_lt hw
  set σ : Cardinal.{u} := max ℵ₀ #(Σ i, L.indexAt i) with hσdef
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hσlt : σ < μ := max_lt h0lt hS
  have hrec : μ ∈ recursionClosedLevels P σ := infra_712_recursionClosed_of_615 hc hσ hσlt
  have hσμ : Order.succ σ ≤ μ := Order.succ_le_of_lt hσlt
  have hwhole : #L.whole.idx ≤ σ := le_max_right _ _
  have hfin : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
  have hb : ∀ s, (L.one (ix s)).ν = μ ∧ #(L.one (ix s)).idx ≤ σ := fun s =>
    ⟨rfl, (Cardinal.lt_aleph0_of_finite (L.indexAt (ix s))).le.trans hσ⟩
  -- tied free lifts of the factors and of the selection
  have hTs : ∀ s, IsTiedFree f (L.one (ix s))
      (q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (Equiv.refl _) := fun s =>
    infra_713_tiedFree_reindex P σ hσ hμ hrec hσμ f hf L.whole rfl hwhole q eq hqν hq
      (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i)) sigma_mk_injective
  have hinjJ : Function.Injective
      (fun p : Σ s : Fin n, L.indexAt (ix s) => (⟨ix p.1, p.2⟩ : Σ i, L.indexAt i)) := by
    rintro ⟨s, a⟩ ⟨t, b⟩ h
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hinj h1
    simp only [heq_eq_eq] at h2
    subst h2; rfl
  have hTJ : IsTiedFree f (L.subConcat n ix)
      (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) :=
    infra_713_tiedFree_reindex P σ hσ hμ hrec hσμ f hf L.whole rfl hwhole q eq hqν hq _ hinjJ
  -- the level product over `X`
  obtain ⟨joint0, E0, hF0, hS0⟩ := hPI n ix hinj
  have hfS : Finite (Σ s : Fin n, L.indexAt (ix s)) := inferInstance
  have hfJ0 : Finite joint0.idx := Finite.of_equiv (Σ s : Fin n, L.indexAt (ix s)) E0
  obtain ⟨joint0', eJ0, r0, hJ0ν, hr0, hR0⟩ :=
    infra_712_level_copy joint0 (infra_712_card_le_fin hμ)
  have hQ1 := (infra_712_sameGalois_pull hr0 hR0 hS0.symm).symm
  have hlev0 := infra_712_finiteProduct_toLevel n (fun s => L.one (ix s)) hfin joint0 E0 hF0
    joint0' eJ0 r0 hr0 hR0
  have hQ2 : SameGaloisType joint0' (L.subConcat n ix) (eJ0.trans E0.symm) (Equiv.refl _) := by
    have h := infra_612_sameGalois_trans_equiv hQ1.symm E0.symm
    exact infra_712u_sg_congr_right (infra_712_sg_congr_left h (fun t => rfl))
      (fun t => E0.symm_apply_apply t)
  have hsub : #(L.subConcat n ix).idx < μ :=
    (Cardinal.lt_aleph0_of_finite (Σ s : Fin n, L.indexAt (ix s))).trans h0lt
  have hTJ' : IsTiedFree f joint0'
      (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩))
      ((eJ0.trans E0.symm).trans (Equiv.refl _)) :=
    infra_712u_tiedFree_base_sameGalois f (L.subConcat n ix) joint0' rfl hJ0ν hsub
      (eJ0.trans E0.symm) hQ2 _ _ hTJ
  have H := infra_713_finite_base_change P σ hσ hμ hrec hσμ f hf n (fun s => L.one (ix s)) hb
    joint0' (E0.trans eJ0.symm) hJ0ν hlev0
    (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (fun s => Equiv.refl _)
    (fun s => hqν) hTs
    (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) _ hqν hTJ'
  refine ⟨_, _, H.toPlain n _ _ _, ?_⟩
  refine infra_712_sg_congr_left (SameGaloisType.refl _) (fun t => ?_)
  change t = E0.symm (eJ0 (eJ0.symm (E0 t)))
  exact ((congrArg E0.symm (eJ0.apply_symm_apply (E0 t))).trans (E0.symm_apply_apply t)).symm

/-- **Theorem 7.13 (1b), determinacy, for a permitted base arrow (proved, cycle 92).** English:
"Applying witnessed uniqueness at the receiving base". The coordinates of `q` and of `q'` form
lists over `B` indexed like `L`; the first is PI by `infra_713_lift_pi_permitted`, the second by
`infra_713_pi_core` (its finite projections have the types of those of `q`, hence are tied free
lifts too, `infra_79_tiedFreeMixed_right_congr`); 7.13(1a) at `B` (`infra_713_unique`) gives
equal whole types. -/
theorem infra_713_lift_det_permitted (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hl : μ ∈ infra712Levels P)
    (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
    [WellFoundedLT L.δ] (hPI : ProductIndependentTied L) (hS : #(Σ i, L.indexAt i) < μ)
    (B : P.scheme.Object μ hμ)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := X) (Y := B) f)
    (q : TupleOver K oneVertexShape P.scheme hμ B) (eq : L.whole.idx ≃ q.idx)
    (hq : IsTiedFree f L.whole q eq) (hqν : q.ν = μ)
    (q' : TupleOver K oneVertexShape P.scheme hμ B) (eq' : q.idx ≃ q'.idx) (hq'ν : q'.ν = μ)
    (hfin : ∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
      SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
        (Equiv.refl _) (Equiv.refl _)) :
    SameGaloisType q q' eq' (Equiv.refl _) := by
  classical
  have hpi := infra_713_lift_pi_permitted P hμ hl X L hPI hS B f hf q eq hq hqν
  obtain ⟨ht, hc, hw⟩ := hl
  have hw0 : ℵ₀ ≤ infra75Wide P ℵ₀ := le_self_add
  have h0lt : ℵ₀ < μ := hw0.trans_lt hw
  set σ : Cardinal.{u} := max ℵ₀ #(Σ i, L.indexAt i) with hσdef
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hσlt : σ < μ := max_lt h0lt hS
  have hrec : μ ∈ recursionClosedLevels P σ := infra_712_recursionClosed_of_615 hc hσ hσlt
  have hσμ : Order.succ σ ≤ μ := Order.succ_le_of_lt hσlt
  have hwhole : #L.whole.idx ≤ σ := le_max_right _ _
  -- tied free projections of `q'`
  have hT' : ∀ {ι : Type u} [Finite ι] (ρ : ι → L.whole.idx), Function.Injective ρ →
      IsTiedFree f (L.whole.reindex ρ) (q'.reindex (fun j => eq' (eq (ρ j)))) (Equiv.refl ι) := by
    intro ι _ ρ hρ
    have h1 := infra_713_tiedFree_reindex P σ hσ hμ hrec hσμ f hf L.whole rfl hwhole q eq hqν hq
      ρ hρ
    have h2 := hfin ι (fun j => eq (ρ j)) (eq.injective.comp hρ)
    have hlt : #(L.whole.reindex ρ).idx < μ := (Cardinal.lt_aleph0_of_finite ι).trans h0lt
    have hM : IsTiedFreeMixed f (L.whole.reindex ρ) (q.reindex (fun j => eq (ρ j)))
        (Equiv.refl ι) := h1
    have H := infra_79_tiedFreeMixed_right_congr (q := L.whole.reindex ρ)
      (qB := q.reindex (fun j => eq (ρ j))) (qB' := q'.reindex (fun j => eq' (eq (ρ j)))) f
      (Equiv.refl ι) (Equiv.refl ι) hM h2 hlt (le_of_eq hqν.symm) (le_of_eq hq'ν.symm)
    exact H
  have hinjJ : ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix → Function.Injective
      (fun p : Σ s : Fin n, L.indexAt (ix s) => (⟨ix p.1, p.2⟩ : Σ i, L.indexAt i)) := by
    intro n ix hinj
    rintro ⟨s, a⟩ ⟨t, b⟩ h
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hinj h1
    simp only [heq_eq_eq] at h2
    subst h2; rfl
  obtain ⟨ν1, hν1, host1, incl1, hincl1, idx1, val1⟩ := q
  obtain ⟨ν2, hν2, host2, incl2, hincl2, idx2, val2⟩ := q'
  dsimp only at hqν hq'ν
  subst ν1 ν2
  let LB : TupleList P.scheme hμ B :=
    { δ := L.δ, host := host1, incl := incl1, incl_arrow := hincl1, indexAt := L.indexAt,
      val := fun i a => val1 (eq ⟨i, a⟩) }
  let LB' : TupleList P.scheme hμ B :=
    { δ := L.δ, host := host2, incl := incl2, incl_arrow := hincl2, indexAt := L.indexAt,
      val := fun i a => val2 (eq' (eq ⟨i, a⟩)) }
  let : LinearOrder LB.δ := inferInstanceAs (LinearOrder L.δ)
  have : WellFoundedLT LB.δ := inferInstanceAs (WellFoundedLT L.δ)
  have : LB.FiniteEach := ⟨fun i => L.finite_each i⟩
  have : LB'.FiniteEach := ⟨fun i => L.finite_each i⟩
  have hPIB : ProductIndependentTied LB := fun n ix hinj => hpi n ix hinj
  have hPIB' : ProductIndependentTied LB' := by
    intro n ix hinj
    have : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
    exact ⟨LB'.subConcat n ix, _,
      infra_713_pi_core P hμ ⟨ht, hc, hw⟩ X L hPI hS B f hf n ix hinj (fun s => LB'.one (ix s))
        (fun s => Equiv.refl _) (fun s => rfl)
        (fun s => haveI := L.finite_each (ix s)
          hT' (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i)) sigma_mk_injective)
        (LB'.subConcat n ix) (Equiv.refl _) rfl (hT' _ (hinjJ n ix hinj)),
      infra_712_sg_congr_left (SameGaloisType.refl _) (fun t => rfl)⟩
  have hm : ∀ i, SameGaloisType (LB.one i) (LB'.one ((Equiv.refl L.δ) i)) (Equiv.refl _)
      (Equiv.refl _) := fun i => haveI := L.finite_each i
    hfin (L.indexAt i) (fun a => eq ⟨i, a⟩) (eq.injective.comp sigma_mk_injective)
  have H := infra_713_unique P hμ ⟨ht, hc, hw⟩ B LB LB' (Equiv.refl _) (fun i => Equiv.refl _)
    hS.le hPIB hPIB' hm
  have H' := infra_712_sg_congr_left H (f' := Equiv.refl _) (fun t => rfl)
  obtain ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, hv⟩ := H'
  refine ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, fun k => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = eq' (eq i) := ⟨eq.symm (eq'.symm k), by simp⟩
  have hk : eq'.symm (eq' (eq i)) = eq i := eq'.symm_apply_apply _
  rw [hk]
  exact hv i

/-- **Tied freeness of a bounded PI list from its finite subtuples (proved, cycle 92; toward
`infra_713_continuity`).** If every finite subtuple of `b` over `B` is a tied free lift of the
corresponding subtuple of `L.whole`, then `b` is a tied free lift of `L.whole`: compare with a
tied free lift `q` (`infra_610_tied_free_lift`); finite projections agree by
`infra_73_tied_unique`, so `q ≡ b` by 7.13(1b) determinacy, and tied freeness transfers. -/
theorem infra_713_tiedFree_of_finite (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hl : μ ∈ infra712Levels P)
    (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
    [WellFoundedLT L.δ] (hPI : ProductIndependentTied L) (hS : #(Σ i, L.indexAt i) < μ)
    (B : P.scheme.Object μ hμ)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ B))
    (hf : P.scheme.permitted (X := X) (Y := B) f)
    (b : TupleOver K oneVertexShape P.scheme hμ B) (eb : L.whole.idx ≃ b.idx) (hbν : b.ν = μ)
    (hfin : ∀ (ι : Type u) [Finite ι] (ρ : ι → L.whole.idx), Function.Injective ρ →
      IsTiedFree f (L.whole.reindex ρ) (b.reindex (fun j => eb (ρ j))) (Equiv.refl ι)) :
    IsTiedFree f L.whole b eb := by
  classical
  have hl' := hl
  obtain ⟨ht, hc, hw⟩ := hl
  have hw0 : ℵ₀ ≤ infra75Wide P ℵ₀ := le_self_add
  have h0lt : ℵ₀ < μ := hw0.trans_lt hw
  set σ : Cardinal.{u} := max ℵ₀ #(Σ i, L.indexAt i) with hσdef
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hσlt : σ < μ := max_lt h0lt hS
  have hrec : μ ∈ recursionClosedLevels P σ := infra_712_recursionClosed_of_615 hc hσ hσlt
  have hσμ : Order.succ σ ≤ μ := Order.succ_le_of_lt hσlt
  have hwhole : #L.whole.idx ≤ σ := le_max_right _ _
  obtain ⟨q, eq, hqν, -, hq⟩ := infra_610_tied_free_lift P σ hσ hμ hrec hσμ f hf L.whole rfl hwhole
  have hSG := infra_713_lift_det_permitted P hμ hl' X L hPI hS B f hf q eq hq hqν b
    (eq.symm.trans eb) hbν (fun ι _ ix hix => by
      have hρ : Function.Injective (fun j => eq.symm (ix j)) := eq.symm.injective.comp hix
      have h1 := infra_713_tiedFree_reindex P σ hσ hμ hrec hσμ f hf L.whole rfl hwhole q eq hqν hq
        (fun j => eq.symm (ix j)) hρ
      have hfun : (fun j => eq (eq.symm (ix j))) = ix := funext fun j => eq.apply_symm_apply _
      rw [hfun] at h1
      have h2 := hfin ι (fun j => eq.symm (ix j)) hρ
      have hισ : #(L.whole.reindex (fun j => eq.symm (ix j))).idx ≤ σ :=
        (Cardinal.lt_aleph0_of_finite ι).le.trans hσ
      exact infra_73_tied_unique P σ hσ hμ hrec hσμ f hf _ rfl hισ (q.reindex ix)
        (b.reindex (fun s => (eq.symm.trans eb) (ix s))) (Equiv.refl ι) (Equiv.refl ι) hqν hbν
        h1 h2)
  have hM : IsTiedFreeMixed f L.whole q eq := hq
  have hlt : #L.whole.idx < μ := hS
  have H := infra_79_tiedFreeMixed_right_congr (q := L.whole) (qB := q) (qB' := b) f eq
    (eq.symm.trans eb) hM hSG hlt (le_of_eq hqν.symm) (le_of_eq hbν.symm)
  have hE : eq.trans (eq.symm.trans eb) = eb := by
    ext t
    simp
  exact hE ▸ H

/-- Tied freeness from `q ↾ h` transfers to `(q ↾ f) ↾ g` when `g ≫ f = h`. -/
theorem infra_713_tiedFree_restrict_restrict {P : SingleModelData K} {μ : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {X Y Z W : P.scheme.Object μ hμ}
    (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
    (hg : P.scheme.permitted (X := X) (Y := Y) g)
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ Z))
    (hf : P.scheme.permitted (X := Y) (Y := Z) f)
    (h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Z))
    (hh : P.scheme.permitted (X := X) (Y := Z) h) (heq : SystemArrow.comp g f = h)
    (q : TupleOver K oneVertexShape P.scheme hμ Z)
    (a : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ W))
    (r : TupleOver K oneVertexShape P.scheme hμ W) (e : q.idx ≃ r.idx)
    (H : IsTiedFree a (q.restrict h hh) r e) :
    IsTiedFree a ((q.restrict f hf).restrict g hg) r e := by
  subst heq
  exact H

/-- **Finite tied continuity from the bottom stage, level form (proved, cycle 93).** Level-wise
form of `infra_78_finite_continuity` (its tail is the existential `infra_78_tailSet`; here the
level hypotheses are explicit) with base the first stage `X₀` itself: a finite `p` over the
union whose stage restrictions are tied free from `p ↾ X₀` is tied free from `X₀`. -/
theorem infra_713_finite_continuity_level (P : SingleModelData K) (σ : Cardinal.{u})
    (hσ : ℵ₀ ≤ σ) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hrec : μ ∈ recursionClosedLevels P σ) (hσSucc : Order.succ σ ≤ μ)
    (C : SameLevelChain P hμ) (p : TupleOver K oneVertexShape P.scheme hμ C.unionObj)
    (hνμ : p.ν = μ) (hfin : Finite p.idx) (hidx : #p.idx ≤ σ)
    (hAll : ∀ (i : Ordinal.{u}) (hi : i < C.δ),
      IsTiedFree (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (p.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1))
        (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (Equiv.refl _)) :
    IsTiedFree (C.toUnion 0 C.hlim.1)
      (p.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) p (Equiv.refl _) := by
  have hcof : #p.idx < C.δ.cof :=
    (Cardinal.mk_lt_aleph0_iff.2 hfin).trans_le (SameLevelChain.cof_aleph0 C)
  obtain ⟨i, hi, hF⟩ := infra_78_tied_local P σ hσ hμ hrec hσSucc C p hνμ hidx hcof
  have hzero : (0 : Ordinal.{u}) ≤ i := bot_le
  have hA : IsTiedFree (C.le C.hlim.1 hi hzero)
      ((p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)).restrict (C.le C.hlim.1 hi hzero)
        (C.le_arrow C.hlim.1 hi hzero))
      (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (Equiv.refl _) :=
    infra_713_tiedFree_restrict_restrict (C.le C.hlim.1 hi hzero) (C.le_arrow C.hlim.1 hi hzero)
      (C.toUnion i hi) (C.toUnion_arrow i hi) (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)
      (C.toUnion_comp C.hlim.1 hi hzero) p _ _ _ (hAll i hi)
  have htrans := infra_78_tiedFree_trans (C.le C.hlim.1 hi hzero) (C.le_arrow C.hlim.1 hi hzero)
    (C.toUnion i hi) (C.toUnion_arrow i hi) p hA hF
  exact infra_78_tiedFree_congr_arrow _ _ p (C.toUnion_comp C.hlim.1 hi hzero) htrans

/-- **Theorem 7.13 (2), same-level case (proved, cycle 93).** Definition 7.7-tied for `L.whole`
at its own level: a continuous chain at `μ`, a permitted base arrow `g : A → X₀`, and `b` over the
union with `tp(b/X₀)` the tied free lift of `L.whole` and `tp(b/Xᵢ)` tied free from `tp(b/X₀)`
for all `i`; then `tp(b/⋃)` is tied free from `tp(b/X₀)`. Proof: the coordinates of `b ↾ X₀`
form a PI list over `X₀` (`infra_713_lift_pi_permitted`); finite subtuples of `b` are tied free
from `X₀` (`infra_713_finite_continuity_level`, stage hypotheses projected by
`infra_713_tiedFree_reindex`); conclude by `infra_713_tiedFree_of_finite`. -/
theorem infra_713_continuity_same_level (P : SingleModelData K) {μ : Cardinal.{u}}
    (hμ : μ ∈ P.eligible) (hl : μ ∈ infra712Levels P)
    (A : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ A) [LinearOrder L.δ] [L.FiniteEach]
    [WellFoundedLT L.δ] (hPI : ProductIndependentTied L) (hS : #(Σ i, L.indexAt i) < μ)
    (C : SameLevelChain P hμ)
    (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A)
      (P.scheme.asSystem hμ (C.obj 0 C.hlim.1)))
    (hg : P.scheme.permitted (X := A) (Y := C.obj 0 C.hlim.1) g)
    (b : TupleOver K oneVertexShape P.scheme hμ C.unionObj) (e : L.whole.idx ≃ b.idx)
    (hbν : b.ν = μ)
    (hT : IsTiedFree g L.whole (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) e)
    (hst : ∀ (i : Ordinal.{u}) (hi : i < C.δ),
      IsTiedFree (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
        (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1))
        (b.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (Equiv.refl _)) :
    IsTiedFree (C.toUnion 0 C.hlim.1)
      (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) b (Equiv.refl _) := by
  classical
  have hl' := hl
  have hpi := infra_713_lift_pi_permitted P hμ hl A L hPI hS (C.obj 0 C.hlim.1) g hg
    (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) e hT hbν
  obtain ⟨ht, hc, hw⟩ := hl
  have hw0 : ℵ₀ ≤ infra75Wide P ℵ₀ := le_self_add
  have h0lt : ℵ₀ < μ := hw0.trans_lt hw
  set σ : Cardinal.{u} := max ℵ₀ #(Σ i, L.indexAt i) with hσdef
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hσlt : σ < μ := max_lt h0lt hS
  have hrec : μ ∈ recursionClosedLevels P σ := infra_712_recursionClosed_of_615 hc hσ hσlt
  have hσμ : Order.succ σ ≤ μ := Order.succ_le_of_lt hσlt
  have hbσ : #b.idx ≤ σ := (Cardinal.mk_congr e).symm.le.trans (le_max_right _ _)
  obtain ⟨ν, hν, host, incl, hincl, bidx, bval⟩ := b
  dsimp only at hbν
  subst ν
  let L0 : TupleList P.scheme hμ (C.obj 0 C.hlim.1) :=
    { δ := L.δ, host := host, incl := SystemArrow.comp (C.toUnion 0 C.hlim.1) incl,
      incl_arrow := P.scheme.comp _ _ (C.toUnion_arrow 0 C.hlim.1) hincl,
      indexAt := L.indexAt, val := fun i a => bval (e ⟨i, a⟩) }
  let : LinearOrder L0.δ := inferInstanceAs (LinearOrder L.δ)
  have : WellFoundedLT L0.δ := inferInstanceAs (WellFoundedLT L.δ)
  have : L0.FiniteEach := ⟨fun i => L.finite_each i⟩
  have hPI0 : ProductIndependentTied L0 := fun n ix hinj => hpi n ix hinj
  let b' : TupleOver K oneVertexShape P.scheme hμ C.unionObj :=
    ⟨μ, hν, host, incl, hincl, bidx, bval⟩
  have hfin0 : ∀ (ι : Type u) [Finite ι] (ρ : ι → L0.whole.idx), Function.Injective ρ →
      IsTiedFree (C.toUnion 0 C.hlim.1) (L0.whole.reindex ρ)
        ((⟨μ, hν, host, incl, hincl, bidx, bval⟩ : TupleOver K oneVertexShape P.scheme hμ
          C.unionObj).reindex (fun j => e (ρ j))) (Equiv.refl ι) := by
    intro ι _ ρ hρ
    have hρ' : Function.Injective (fun j => e (ρ j)) := e.injective.comp hρ
    have hισ : #ι ≤ σ := (Cardinal.lt_aleph0_of_finite ι).le.trans hσ
    have hst' : ∀ (i : Ordinal.{u}) (hi : i < C.δ),
        IsTiedFree (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
          ((b'.reindex (fun j => e (ρ j))).restrict (C.toUnion 0 C.hlim.1)
            (C.toUnion_arrow 0 C.hlim.1))
          ((b'.reindex (fun j => e (ρ j))).restrict (C.toUnion i hi) (C.toUnion_arrow i hi))
          (Equiv.refl _) := fun i hi =>
      infra_713_tiedFree_reindex P σ hσ hμ hrec hσμ _ (C.le_arrow C.hlim.1 hi bot_le)
        (b'.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) rfl hbσ
        (b'.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (Equiv.refl _) rfl (hst i hi)
        (fun j => e (ρ j)) hρ'
    exact infra_713_finite_continuity_level P σ hσ hμ hrec hσμ C (b'.reindex (fun j => e (ρ j)))
      rfl (inferInstanceAs (Finite ι)) hισ hst'
  have H := infra_713_tiedFree_of_finite P hμ hl' (C.obj 0 C.hlim.1) L0 hPI0 hS C.unionObj
    (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1) _ e rfl hfin0
  have hSG : SameGaloisType
      ((⟨μ, hν, host, incl, hincl, bidx, bval⟩ : TupleOver K oneVertexShape P.scheme hμ
          C.unionObj).restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1))
      L0.whole e.symm (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, hv⟩ := SameGaloisType.refl L0.whole
    exact ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, fun i => hv i⟩
  have hsz : #L0.whole.idx < μ := hS
  have H2 := infra_712u_tiedFree_base_sameGalois (C.toUnion 0 C.hlim.1) L0.whole
    (b'.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) rfl rfl hsz
    e.symm hSG b' e H
  have hE : e.symm.trans e = Equiv.refl _ := Equiv.symm_trans_self e
  exact hE ▸ H2

/-- **Theorem 7.13 (1b), product independence (proved, cycle 92; was tip `infra_713_lift_pi`).** -/
theorem infra_713_lift_pi (P : SingleModelData K) : infra713LiftPiStatement P :=
  fun hμ hl X L _ _ _ hPI hS B f hf q eq hq hqν n ix hinj =>
    infra_713_lift_pi_permitted P hμ hl X L hPI hS B f hf q eq hq hqν n ix hinj

/-- **Theorem 7.13 (1b), determinacy (proved, cycle 92; was tip `infra_713_lift_det`).** -/
theorem infra_713_lift_det (P : SingleModelData K) : infra713LiftDetStatement P :=
  fun hμ hl X L _ _ _ hPI hS B f hf q eq hq hqν q' eq' hq'ν hfin =>
    infra_713_lift_det_permitted P hμ hl X L hPI hS B f hf q eq hq hqν q' eq' hq'ν hfin

/-- **Theorem 7.13 (1b) (proved glue, cycle 91).** -/
theorem infra_713_lift (P : SingleModelData K) : infra713LiftStatement P :=
  infra_713_lift_of_parts P (infra_713_lift_pi P) (infra_713_lift_det P)

/-- **Theorem 7.13 (2), higher levels (statement; open tip `infra_713_continuity_up`).** The
part of Definition 7.7-tied at levels `μ' > μ` of the 7.12 tail: the base arrow `A → X₀` is
mixed-level (`IsTiedFreeMixed`), so this needs cross-level tied machinery. Same body as
`SatisfiesContinuityTied` with `T := infra712Levels P` and `μ < μ'`. -/
def infra713ContinuityUpStatement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra712Levels P →
    ∀ (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
      [WellFoundedLT L.δ], ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
    ∀ μ' (hμ' : μ' ∈ infra712Levels P), μ < μ' →
    ∀ (C : SameLevelChain P (Tail.mem (infra_712_levels_tail P) hμ'))
      (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X)
        (P.scheme.asSystem (Tail.mem (infra_712_levels_tail P) hμ') (C.obj 0 C.hlim.1)))
      (_hg : P.scheme.permitted (X := X) (Y := C.obj 0 C.hlim.1) g)
      (b : TupleOver K oneVertexShape P.scheme (Tail.mem (infra_712_levels_tail P) hμ')
        C.unionObj) (e : L.whole.idx ≃ b.idx),
      b.ν = μ' →
      IsTiedFreeMixed g L.whole (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) e →
      (∀ (i : Ordinal.{u}) (hi : i < C.δ),
        IsTiedFree (C.le C.hlim.1 hi (bot_le : (0 : Ordinal.{u}) ≤ i))
          (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1))
          (b.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) (Equiv.refl _)) →
      IsTiedFree (C.toUnion 0 C.hlim.1)
        (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) b (Equiv.refl _)

/-- **Mixed tied move (proved, cycle 93).** Mixed-level analogue of `infra_73_tied_move`: for
`f : A → B` from level `μ` to `μ' ≥ μ`, a bounded query `Y` over `B` has a copy `Y0` in `A` that
is a mixed move over an approximation sequence of `p` (`infra_78_move_mixed`, saturation at `μ`,
then injective restriction to each row). -/
theorem infra_713_tied_move_mixed
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hrec : μ ∈ recursionClosedLevels P σ) (hσSucc : Order.succ σ ≤ μ)
    {μ' : Cardinal.{u}} (hμ' : μ' ∈ P.eligible) (hμμ' : μ ≤ μ')
    {A : P.scheme.Object μ hμ} {B : P.scheme.Object μ' hμ'}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ' B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (p : TupleOver K oneVertexShape P.scheme hμ A)
    (hpν : p.ν = μ) (hidx : #p.idx ≤ σ)
    {β : Type u} (Y : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ' B))
    (hβ : #β ≤ P.g σ + ls K) :
    ∃ (seq : ApproximationSequence p)
      (Y0 : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ A)),
      seq.τ + ℵ₀ < #(seq.κIndex) ∧ #β ≤ seq.τ ∧ #β < μ ∧ infra78IsMoveMixed f seq Y Y0 := by
  classical
  have hσlt : σ < μ := (Order.lt_succ σ).trans_le hσSucc
  obtain ⟨seq, -, -, hτ, hlong⟩ := infra_73_sequence_rec P σ hσ hμ hrec hσSucc p hpν hidx
  have hβμ : #β < μ := by
    have hg : P.g σ < μ :=
      (hμ.1.closed P.g (Set.mem_insert_of_mem _ rfl)).below σ hσ hσlt
    exact hβ.trans_lt (add_lt_of_lt (P.aleph0_le hμ) hg (P.ls_lt hμ))
  let xs : seq.κIndex × p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ A) :=
    fun ij => seq.family ij.1 ij.2
  obtain ⟨Y0, hD⟩ := infra_78_move_mixed f hf hμμ' xs Y seq.concat_bounded hβμ
  refine ⟨seq, Y0, hlong, hβ.trans hτ, hβμ, fun i => ?_⟩
  have hinj : Function.Injective
      (Sum.map (fun k : p.idx => (i, k)) (id : β → β)) := by
    rintro (a | a) (b | b) h <;> simp_all
  have h := WorkingScheme.diagramEq_precomp A B _ _ _ hinj hD
  exact infra_73_diagramEq_of_eq h (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)

/-- **Finite projections of mixed tied free lifts (proved, cycle 93).** Mixed-level analogue of
`infra_713_tiedFree_reindex`: a projection of a tied free lift from level `μ` to `μ' ≥ μ` is the
tied free lift of the projection. Same proof, with `infra_78_tied_free_lift_mixed`,
`infra_713_tied_move_mixed`, and the differing test at the receiving level `μ'`. -/
theorem infra_713_tiedFree_reindex_mixed
    (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hrec : μ ∈ recursionClosedLevels P σ) (hσμ : Order.succ σ ≤ μ)
    {μ' : Cardinal.{u}} (hμ' : μ' ∈ P.eligible)
    (hrec' : μ' ∈ recursionClosedLevels P σ) (hσμ' : Order.succ σ ≤ μ') (hμμ' : μ ≤ μ')
    {A : P.scheme.Object μ hμ} {B : P.scheme.Object μ' hμ'}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ' B))
    (hf : P.scheme.permitted (X := A) (Y := B) f)
    (p : TupleOver K oneVertexShape P.scheme hμ A) (hpν : p.ν = μ) (hidx : #p.idx ≤ σ)
    (qB : TupleOver K oneVertexShape P.scheme hμ' B) (eB : p.idx ≃ qB.idx) (hqBν : qB.ν = μ')
    (hT : IsTiedFreeMixed f p qB eB)
    {ι : Type u} (ρ : ι → p.idx) (hρ : Function.Injective ρ) :
    IsTiedFreeMixed f (p.reindex ρ) (qB.reindex (fun j => eB (ρ j))) (Equiv.refl ι) := by
  classical
  have hσlt : σ < μ := (Order.lt_succ σ).trans_le hσμ
  have hσlt' : σ < μ' := (Order.lt_succ σ).trans_le hσμ'
  have hισ : #ι ≤ σ := (Cardinal.mk_le_of_injective hρ).trans hidx
  have hιμ : #ι < μ := hισ.trans_lt hσlt
  set q' := qB.reindex (fun j => eB (ρ j)) with hq'
  have hq'ν : q'.ν = μ' := hqBν
  obtain ⟨r, er, hrν, -, hTr⟩ :=
    infra_78_tied_free_lift_mixed P σ hσ hμ hrec hσμ hμ' hrec' hμμ' f hf (p.reindex ρ) hpν hισ
  have hridx : #r.idx ≤ σ := by rw [← Cardinal.mk_congr er]; exact hισ
  have hS : SameGaloisType r q' er.symm (Equiv.refl ι).symm := by
    by_contra hneq
    obtain ⟨β, Y, hβ, hnot⟩ :=
      infra_73_differing_test P σ hσ hμ' hrec' hσμ' r q' er.symm (Equiv.refl ι).symm hrν hq'ν
        hridx (hridx.trans_lt hσlt') hneq
    apply hnot
    obtain ⟨seq, Y0, hlong, hβτ, hβμ, hmv⟩ :=
      infra_713_tied_move_mixed P σ hσ hμ hrec hσμ hμ' hμμ' f hf p hpν hidx Y hβ
    have d1 := hT seq Y Y0 hlong hβτ hβμ hmv
    have d1' : P.scheme.DiagramEq (X := p.host) (Y := qB.host)
        (typeJoint (p := p.reindex ρ) Y0) (infra612Anchored (Equiv.refl ι) q'.incl q'.val Y) :=
      infra_73_diagramEq_of_eq (WorkingScheme.diagramEq_precomp p.host qB.host _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) d1)
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    let seqR := seq.project ρ hρ
    have hmvR : infra78IsMoveMixed f seqR Y Y0 := fun i =>
      infra_73_diagramEq_of_eq (WorkingScheme.diagramEq_precomp A B _ _
        (jointReindex (β := β) ρ) (jointReindex_injective ρ hρ) (hmv i))
        (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
    have d2 := hTr seqR Y Y0 hlong hβτ hβμ hmvR
    have d := P.scheme.diagram_trans r.host p.host qB.host _ _ _
      (P.scheme.diagram_symm p.host r.host _ _ d2) d1'
    exact infra_73_diagramEq_of_eq d (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  intro seq' γ Z Z0 hlong hγ hγμ hmv
  have dL := hTr seq' Z Z0 hlong hγ hγμ hmv
  have dS := infra_72_diagramEq_of_sameGalois (P := P) hS Z hrν hq'ν (hιμ.trans_le hμμ')
    (hγμ.trans_le hμμ')
  have dS' : P.scheme.DiagramEq (X := r.host) (Y := q'.host)
      (infra612Anchored er r.incl r.val Z)
      (infra612Anchored (Equiv.refl ι) q'.incl q'.val Z) :=
    infra_73_diagramEq_of_eq dS (fun t => by cases t <;> rfl) (fun t => by cases t <;> rfl)
  exact P.scheme.diagram_trans _ r.host q'.host _ _ _ dL dS'

/-- **Source transfer of mixed tied freeness along a Galois identification (proved, cycle 93).**
Mixed analogue of `infra_712u_tiedFree_base_sameGalois`. -/
theorem infra_713_tiedFreeMixed_base_sameGalois {P : SingleModelData K} {μ μ' : Cardinal.{u}}
    {hμ : μ ∈ P.eligible} {hμ' : μ' ∈ P.eligible}
    {A : P.scheme.Object μ hμ} {B : P.scheme.Object μ' hμ'}
    (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ' B))
    (p p' : TupleOver K oneVertexShape P.scheme hμ A) (hν : p.ν = μ) (hν' : p'.ν = μ)
    (hlt : #p.idx < μ) (e : p'.idx ≃ p.idx)
    (hS : SameGaloisType p' p e (Equiv.refl _))
    (r : TupleOver K oneVertexShape P.scheme hμ' B) (er : p.idx ≃ r.idx)
    (hT : IsTiedFreeMixed f p r er) : IsTiedFreeMixed f p' r (e.trans er) :=
  infra_711_tiedFree_base_equiv f p p' e r er (fun {β} Z hβ => by
    have D := infra_72_diagramEq_of_sameGalois hS Z hν' hν hlt hβ
    refine infra_612_dEq_comp D (Sum.map e id) ?_ ?_
    · rintro (k | j)
      · change _ = typeJoint (p := p') Z (Sum.inl (e.symm (e k)))
        rw [Equiv.symm_apply_apply]
      · rfl
    · rintro (k | j) <;> rfl) hT

/-- **Theorem 7.13 (1b) across levels (statement; open tip `infra_713_lift_pi_mixed`).** A tied
free lift (`IsTiedFreeMixed`) of a bounded PI list from level `μ` to a higher level `μ'` of the
7.12 tail is product-independent (each finite selection has the tied finite product of the
lifted factors). Same-level form: `infra_713_lift_pi_permitted`. -/
def infra713LiftPiMixedStatement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra712Levels P →
    ∀ (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X) [LinearOrder L.δ] [L.FiniteEach]
      [WellFoundedLT L.δ], ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
    ∀ {μ' : Cardinal.{u}} (hμ' : μ' ∈ P.eligible), μ' ∈ infra712Levels P → μ < μ' →
    ∀ (B : P.scheme.Object μ' hμ')
      (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ' B))
      (_hf : P.scheme.permitted (X := X) (Y := B) f)
      (q : TupleOver K oneVertexShape P.scheme hμ' B) (eq : L.whole.idx ≃ q.idx),
      IsTiedFreeMixed f L.whole q eq → q.ν = μ' →
      ∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
        ∃ (joint : TupleOver K oneVertexShape P.scheme hμ' B)
          (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃ joint.idx),
          IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))
            joint E ∧
          SameGaloisType
            (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
            (Equiv.refl _)

/-- **Theorem 7.13 (1b) across levels (proved, cycle 93; was tip `infra_713_lift_pi_mixed`).**
The proof of `infra_713_lift_pi_permitted` with the mixed projection, source transfer and finite
base change lemmas. -/
theorem infra_713_lift_pi_mixed (P : SingleModelData K) : infra713LiftPiMixedStatement P := by
  intro μ hμ hl X L _ _ _ hPI hS μ' hμ' hl' hlt B f hf q eq hq hqν n ix hinj
  classical
  obtain ⟨ht, hc, hw⟩ := hl
  have hw0 : ℵ₀ ≤ infra75Wide P ℵ₀ := le_self_add
  have h0lt : ℵ₀ < μ := hw0.trans_lt hw
  set σ : Cardinal.{u} := max ℵ₀ #(Σ i, L.indexAt i) with hσdef
  have hσ : ℵ₀ ≤ σ := le_max_left _ _
  have hσlt : σ < μ := max_lt h0lt hS
  have hrec : μ ∈ recursionClosedLevels P σ := infra_712_recursionClosed_of_615 hc hσ hσlt
  have hσμ : Order.succ σ ≤ μ := Order.succ_le_of_lt hσlt
  obtain ⟨-, hc', -⟩ := hl'
  have hrec' : μ' ∈ recursionClosedLevels P σ :=
    infra_712_recursionClosed_of_615 hc' hσ (hσlt.trans hlt)
  have hσμ' : Order.succ σ ≤ μ' := Order.succ_le_of_lt (hσlt.trans hlt)
  have hwhole : #L.whole.idx ≤ σ := le_max_right _ _
  have hfin : ∀ s, Finite (L.indexAt (ix s)) := fun s => L.finite_each _
  have hb : ∀ s, (L.one (ix s)).ν = μ ∧ #(L.one (ix s)).idx ≤ σ := fun s =>
    ⟨rfl, (Cardinal.lt_aleph0_of_finite (L.indexAt (ix s))).le.trans hσ⟩
  -- tied free lifts of the factors and of the selection
  have hTs : ∀ s, IsTiedFreeMixed f (L.one (ix s))
      (q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (Equiv.refl _) := fun s =>
    infra_713_tiedFree_reindex_mixed P σ hσ hμ hrec hσμ hμ' hrec' hσμ' hlt.le f hf L.whole rfl
      hwhole q eq hqν hq
      (fun a : L.indexAt (ix s) => (⟨ix s, a⟩ : Σ i, L.indexAt i)) sigma_mk_injective
  have hinjJ : Function.Injective
      (fun p : Σ s : Fin n, L.indexAt (ix s) => (⟨ix p.1, p.2⟩ : Σ i, L.indexAt i)) := by
    rintro ⟨s, a⟩ ⟨t, b⟩ h
    simp only [Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hinj h1
    simp only [heq_eq_eq] at h2
    subst h2; rfl
  have hTJ : IsTiedFreeMixed f (L.subConcat n ix)
      (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) (Equiv.refl _) :=
    infra_713_tiedFree_reindex_mixed P σ hσ hμ hrec hσμ hμ' hrec' hσμ' hlt.le f hf L.whole rfl
      hwhole q eq hqν hq _ hinjJ
  -- the level product over `X`
  obtain ⟨joint0, E0, hF0, hS0⟩ := hPI n ix hinj
  have hfS : Finite (Σ s : Fin n, L.indexAt (ix s)) := inferInstance
  have hfJ0 : Finite joint0.idx := Finite.of_equiv (Σ s : Fin n, L.indexAt (ix s)) E0
  obtain ⟨joint0', eJ0, r0, hJ0ν, hr0, hR0⟩ :=
    infra_712_level_copy joint0 (infra_712_card_le_fin hμ)
  have hQ1 := (infra_712_sameGalois_pull hr0 hR0 hS0.symm).symm
  have hlev0 := infra_712_finiteProduct_toLevel n (fun s => L.one (ix s)) hfin joint0 E0 hF0
    joint0' eJ0 r0 hr0 hR0
  have hQ2 : SameGaloisType joint0' (L.subConcat n ix) (eJ0.trans E0.symm) (Equiv.refl _) := by
    have h := infra_612_sameGalois_trans_equiv hQ1.symm E0.symm
    exact infra_712u_sg_congr_right (infra_712_sg_congr_left h (fun t => rfl))
      (fun t => E0.symm_apply_apply t)
  have hsub : #(L.subConcat n ix).idx < μ :=
    (Cardinal.lt_aleph0_of_finite (Σ s : Fin n, L.indexAt (ix s))).trans h0lt
  have hTJ' : IsTiedFreeMixed f joint0'
      (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩))
      ((eJ0.trans E0.symm).trans (Equiv.refl _)) :=
    infra_713_tiedFreeMixed_base_sameGalois f (L.subConcat n ix) joint0' rfl hJ0ν hsub
      (eJ0.trans E0.symm) hQ2 _ _ hTJ
  have H := infra_713_finite_base_change_mixed P σ hσ hμ hrec hσμ hμ' hrec' hσμ' hlt.le f hf n
    (fun s => L.one (ix s)) hb
    joint0' (E0.trans eJ0.symm) hJ0ν hlev0
    (fun s => q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩)) (fun s => Equiv.refl _)
    (fun s => hqν) hTs
    (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) _ hqν hTJ'
  refine ⟨_, _, H.toPlain n _ _ _, ?_⟩
  refine infra_712_sg_congr_left (SameGaloisType.refl _) (fun t => ?_)
  change t = E0.symm (eJ0 (eJ0.symm (E0 t)))
  exact ((congrArg E0.symm (eJ0.apply_symm_apply (E0 t))).trans (E0.symm_apply_apply t)).symm

/-- **7.13 (2) at higher levels from (1b) across levels (proved, cycle 93).** At `μ' > μ`, the
coordinates of `b ↾ X₀` form a PI list `L₀` over `X₀` at `μ'` (`infra_713_lift_pi_mixed`), and
`b ↾ X₀` is the tied free lift of `L₀` along the identity of `X₀` (`infra_78_tiedFree_of_id`);
the same-level case at `μ'` (`infra_713_continuity_same_level`) concludes. -/
theorem infra_713_continuity_up_of_pi_mixed (P : SingleModelData K)
    (h : infra713LiftPiMixedStatement P) : infra713ContinuityUpStatement P := by
  classical
  intro μ hμ hl X L _ _ _ hPI hS μ' hμ' hlt C g hg b e hbν hT hst
  have hμ'e : μ' ∈ P.eligible := Tail.mem (infra_712_levels_tail P) hμ'
  have hpi := h hμ hl X L hPI hS hμ'e hμ' hlt (C.obj 0 C.hlim.1) g hg
    (b.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)) e hT hbν
  obtain ⟨ν, hν, host, incl, hincl, bidx, bval⟩ := b
  dsimp only at hbν
  subst ν
  let L0 : TupleList P.scheme hμ'e (C.obj 0 C.hlim.1) :=
    { δ := L.δ, host := host, incl := SystemArrow.comp (C.toUnion 0 C.hlim.1) incl,
      incl_arrow := P.scheme.comp _ _ (C.toUnion_arrow 0 C.hlim.1) hincl,
      indexAt := L.indexAt, val := fun i a => bval (e ⟨i, a⟩) }
  let : LinearOrder L0.δ := inferInstanceAs (LinearOrder L.δ)
  have : WellFoundedLT L0.δ := inferInstanceAs (WellFoundedLT L.δ)
  have : L0.FiniteEach := ⟨fun i => L.finite_each i⟩
  have hPI0 : ProductIndependentTied L0 := fun n ix hinj => hpi n ix hinj
  have hS0 : #(Σ i, L0.indexAt i) < μ' := hS.trans hlt
  let b' : TupleOver K oneVertexShape P.scheme hμ'e C.unionObj :=
    ⟨μ', hν, host, incl, hincl, bidx, bval⟩
  let b0 := b'.restrict (C.toUnion 0 C.hlim.1) (C.toUnion_arrow 0 C.hlim.1)
  have hperm : P.scheme.permitted (X := C.obj 0 C.hlim.1) (Y := C.obj 0 C.hlim.1)
      (SystemArrow.refl (P.scheme.asSystem hμ'e (C.obj 0 C.hlim.1))) :=
    P.scheme.structural_iso _ _ (SystemArrow.refl _) (P.scheme.isStructIso_refl _)
  have hid := infra_78_tiedFree_of_id (SystemArrow.refl (P.scheme.asSystem hμ'e (C.obj 0 C.hlim.1)))
    (fun x => rfl) hperm b0
  have hSG : SameGaloisType L0.whole (b0.restrict _ hperm) e (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, h1, h2, hcomm, hv⟩ := SameGaloisType.refl b0
    refine ⟨ρ, hρ, top, f1, f2, h1, h2, fun v => ?_, fun i => ?_⟩
    · ext x
      exact DFunLike.congr_fun (hcomm v) x
    · obtain ⟨k, rfl⟩ : ∃ k, i = e k := ⟨e.symm i, (e.apply_symm_apply i).symm⟩
      have hk : e.symm (e k) = k := e.symm_apply_apply k
      exact (congrArg (fun j => (⟨(L0.whole.val j).1, f1.onVertex _ (L0.whole.val j).2⟩ :
        Occurrence K oneVertexShape (P.scheme.asSystem hρ top))) hk).trans (hv (e k))
  have hsz : #(b0.restrict _ hperm).idx < μ' := (Cardinal.mk_congr e).symm.trans_lt hS0
  have hT0 := infra_712u_tiedFree_base_sameGalois _ (b0.restrict _ hperm) L0.whole rfl rfl hsz
    e hSG b0 (Equiv.refl _) hid
  exact infra_713_continuity_same_level P hμ'e hμ' (C.obj 0 C.hlim.1) L0 hPI0 hS0 C
    (SystemArrow.refl _) hperm b' e rfl hT0 hst

/-- **Theorem 7.13 (2), higher levels (proved from `infra_713_lift_pi_mixed`, cycle 93).** -/
theorem infra_713_continuity_up (P : SingleModelData K) : infra713ContinuityUpStatement P :=
  infra_713_continuity_up_of_pi_mixed P (infra_713_lift_pi_mixed P)

/-- **Theorem 7.13 (2) (proved glue, cycle 93; was tip `infra_713_continuity`).** Tail
`infra712Levels P`; the level `μ' = μ` is `infra_713_continuity_same_level`, the levels
`μ' > μ` are `infra_713_continuity_up`. -/
theorem infra_713_continuity (P : SingleModelData K) : infra713ContinuityStatement P := by
  intro μ hμ hl X L _ _ _ hPI hS
  refine ⟨infra712Levels P, infra_712_levels_tail P, fun _ h => h.1,
    fun μ' hμ' hle C g hg b e hbν hT hst => ?_⟩
  rcases eq_or_lt_of_le hle with h | h
  · subst h
    exact infra_713_continuity_same_level P hμ hl X L hPI hS C g hg b e hbν hT hst
  · exact infra_713_continuity_up P hμ hl X L hPI hS μ' hμ' h C g hg b e hbν hT hst

/-- **Theorem 7.13 (3) for a finite list (proved, cycle 93).** When the concatenated index of the
list is finite, Theorem 7.9 at the level (`infra_79_existence_at`, `infra_79_primeness_same_level`)
gives the all-dominated realization, and it embeds over `X, b` into `L.host` itself. -/
theorem infra_713_realize_finite (P : SingleModelData K) {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hl : μ ∈ infra712Levels P) (X : P.scheme.Object μ hμ) (L : TupleList P.scheme hμ X)
    (hfin : Finite L.whole.idx) :
    ∃ (Y : P.scheme.Object μ hμ)
      (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
      (b : L.whole.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
      AllDominated f trivial L.whole.idx b ∧
      SameGaloisType L.whole (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) ∧
      ∃ (N : P.scheme.Object μ hμ)
        (h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ L.host)
          (P.scheme.asSystem hμ N))
        (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ N)),
        (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
        ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a) := by
  obtain ⟨Y, f, hf, b, hAll, hS⟩ := infra_79_existence_at P
    ⟨infra_79_tail P, infra_79_retraction_pair P⟩ (μ := μ) ⟨hl.1, hl.2.1⟩ X L.whole hfin
  have hN : SameGaloisType L.whole (asTuple L.incl trivial L.whole.val)
      (Equiv.refl _) (Equiv.refl _) := SameGaloisType.refl L.whole
  obtain ⟨g, -, hcomp, hval⟩ := infra_79_primeness_same_level hμ X L.whole hfin Y f hf b hAll hS
    L.host L.incl trivial L.whole.val hN
  refine ⟨Y, f, b, hAll, hS, L.host, SystemArrow.refl _, g, ?_, ?_⟩
  · intro v
    ext x
    exact congrArg (fun a => a.onVertex v x) hcomp
  · intro a
    have h1 := hval a
    revert h1
    generalize b a = o1
    generalize L.whole.val a = o2
    obtain ⟨⟨⟩, x1⟩ := o1
    obtain ⟨⟨⟩, x2⟩ := o2
    intro h1
    exact congrArg (Sigma.mk PUnit.unit) h1

/-- **General Theorem 7.9 for a bounded marginal satisfying Definition 7.7, level-wise
(statement; open tip `infra_79_general`).** English (Thm 7.9): "More generally this holds for a
bounded marginal satisfying Definition 7.7. An all-dominated realization embeds over X, b into any
actual ambient containing a realization of that type". Stated at the 7.12 levels, same-level
ambient (the form Theorem 7.13 (3) consumes). Its proof needs the general Prop 7.8 (open tip
`infra_78_general`). -/
def infra79GeneralStatement (P : SingleModelData K) : Prop :=
  ∀ {μ : Cardinal.{u}} (hμ : μ ∈ P.eligible), μ ∈ infra712Levels P →
    ∀ (X : P.scheme.Object μ hμ) (p : TupleOver K oneVertexShape P.scheme hμ X),
      p.ν = μ → #p.idx < μ → SatisfiesContinuityTied p →
      (∃ (Y : P.scheme.Object μ hμ)
        (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
        (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
        AllDominated f trivial p.idx b ∧
        SameGaloisType p (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _)) ∧
      ∀ (Y : P.scheme.Object μ hμ)
        (f : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ Y))
        (b : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ Y)),
        AllDominated f trivial p.idx b →
        SameGaloisType p (asTuple f trivial b) (Equiv.refl _) (Equiv.refl _) →
        ∀ (N : P.scheme.Object μ hμ)
          (g : SystemArrow K oneVertexShape (P.scheme.asSystem hμ X) (P.scheme.asSystem hμ N))
          (b' : p.idx → Occurrence K oneVertexShape (P.scheme.asSystem hμ N)),
          SameGaloisType p (asTuple g trivial b') (Equiv.refl _) (Equiv.refl _) →
          ∃ h : SystemArrow K oneVertexShape (P.scheme.asSystem hμ Y) (P.scheme.asSystem hμ N),
            SystemArrow.comp f h = g ∧ ∀ i, h.onVertex (b i).1 (b i).2 = (b' i).2

/-- **Theorem 7.13 (3) from the general Theorem 7.9 (proved reduction, cycle 93).** As in the
English proof, Definition 7.7 for the marked marginal is clause (2) (`infra_713_continuity`), so the
paper hypothesis `infra_78_def77_bounded_marks` is not needed here. -/
theorem infra_713_realize_of_general (P : SingleModelData K) (hG : infra79GeneralStatement P) :
    infra713RealizeStatement P := by
  intro μ hμ hl X L _ _ _ hPI hS
  have hC := infra_713_continuity P hμ hl X L hPI hS
  obtain ⟨⟨Y, f, b, hAll, hSG⟩, hprime⟩ := hG hμ hl X L.whole rfl hS hC
  have hN : SameGaloisType L.whole (asTuple L.incl trivial L.whole.val)
      (Equiv.refl _) (Equiv.refl _) := SameGaloisType.refl L.whole
  obtain ⟨g, hcomp, hval⟩ := hprime Y f b hAll hSG L.host L.incl L.whole.val hN
  refine ⟨Y, f, b, hAll, hSG, L.host, SystemArrow.refl _, g, ?_, ?_⟩
  · intro v
    ext x
    exact congrArg (fun a => a.onVertex v x) hcomp
  · intro a
    have h1 := hval a
    revert h1
    generalize b a = o1
    generalize L.whole.val a = o2
    obtain ⟨⟨⟩, x1⟩ := o1
    obtain ⟨⟨⟩, x2⟩ := o2
    intro h1
    exact congrArg (Sigma.mk PUnit.unit) h1

-- `infra_79_general`, `infra_713_realize_infinite` and `infra_713_realize` are proved in
-- `AEC/Section7/Prop78General.lean` (cycle 94; they need the general Prop 7.8).

end
end AEC
