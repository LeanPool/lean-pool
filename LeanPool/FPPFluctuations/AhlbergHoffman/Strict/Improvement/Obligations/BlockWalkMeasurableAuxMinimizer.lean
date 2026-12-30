/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurableAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkMeasurableAux

/-!
# Helpers for `blockWalk_measurable`: measurability of the first minimizing crossing

Source: Part V, Section 4.3 ("their order, using relative step sequences and occurrence indices,
gives a measurable
translation-covariant optimizer").

The first minimizing crossing `crossingMinimizer` has a type depending on the world, so it is
replaced by its data
`(a, a', ⟨_, _, γ⟩)` in the countable type `ℤ × ℤ × AnyWalk` (`minData`). The data are the first
minimizer of a
countable family of real costs with a key (`measurable_firstMin`): the set of valid data, their
costs and their keys
are measurable functions of the world for each fixed datum. The transfer between the triples and the
data is
`firstMin_transfer`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux

open PrimaryBlockWalkLocalAux

/-! ### The first minimizer over a countable family -/

section FirstMin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The first minimizer of a countable family of measurable costs with measurable keys, over
measurable sets of
admissible indices, is a measurable `Option`. -/
theorem measurable_firstMin {T : Type*} [Countable T]
    (S : Ω → Set T) (c : Ω → T → ℝ) (k : Ω → T → ℕ)
    (hS : ∀ t, MeasurableSet {x | t ∈ S x}) (hc : ∀ t, Measurable (fun x => c x t))
    (hk : ∀ t, Measurable (fun x => k x t))
    (hinj : ∀ x, ∀ u ∈ S x, ∀ v ∈ S x, k x u = k x v → u = v) :
    Measurable (fun x => firstMin (S x) (c x) (k x)) := by
  classical
  have hmin : ∀ t, MeasurableSet {x | ∀ u ∈ S x, c x t ≤ c x u} := by
    intro t
    have : {x | ∀ u ∈ S x, c x t ≤ c x u} = ⋂ u, ({x | u ∈ S x}ᶜ ∪ {x | c x t ≤ c x u}) := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [this]
    exact MeasurableSet.iInter fun u => (hS u).compl.union (measurableSet_le (hc t) (hc u))
  refine measurable_to_countable' fun o => ?_
  cases o with
  | none =>
    have : (fun x => firstMin (S x) (c x) (k x)) ⁻¹' {none} =
        (⋃ t, ({x | t ∈ S x} ∩ {x | ∀ u ∈ S x, c x t ≤ c x u}))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, firstMin_eq_none_iff, mem_compl_iff, mem_iUnion,
      mem_inter_iff,
        mem_ofPred_eq, not_exists, not_and]
    rw [this]
    exact (MeasurableSet.iUnion fun t => (hS t).inter (hmin t)).compl
  | some t =>
    have hmin2 : ∀ u, MeasurableSet {x | u ∈ S x → ¬ (∀ u' ∈ S x, c x u ≤ c x u') ∨ k x t ≤ k x u}
    := by
      intro u
      have : {x | u ∈ S x → ¬ (∀ u' ∈ S x, c x u ≤ c x u') ∨ k x t ≤ k x u} =
          ({x | u ∈ S x}ᶜ ∪ ({x | ∀ u' ∈ S x, c x u ≤ c x u'}ᶜ ∪ {x | k x t ≤ k x u})) := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [this]
      exact (hS u).compl.union ((hmin u).compl.union (measurableSet_le (hk t) (hk u)))
    have : (fun x => firstMin (S x) (c x) (k x)) ⁻¹' {some t} =
        {x | t ∈ S x} ∩ ({x | ∀ u ∈ S x, c x t ≤ c x u} ∩
          ⋂ u, {x | u ∈ S x → ¬ (∀ u' ∈ S x, c x u ≤ c x u') ∨ k x t ≤ k x u}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h
        obtain ⟨h1, h2, h3⟩ := firstMin_spec h
        refine ⟨h1, h2, fun u hu => ?_⟩
        by_cases hu' : ∀ u' ∈ S x, c x u ≤ c x u'
        · exact Or.inr (h3 u hu hu')
        · exact Or.inl hu'
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨t', ht'⟩ := firstMin_isSome (S := S x) (cost := c x) (key := k x) ⟨t, h1, h2⟩
        obtain ⟨h1', h2', h3'⟩ := firstMin_spec ht'
        have e1 : k x t' ≤ k x t := h3' t h1 h2
        have e2 : k x t ≤ k x t' := by
          rcases h3 t' h1' with h | h
          · exact absurd h2' h
          · exact h
        have : t' = t := hinj x t' h1' t h1 (le_antisymm e1 e2)
        rw [ht', this]
    rw [this]
    exact (hS t).inter ((hmin t).inter (MeasurableSet.iInter hmin2))

end FirstMin

/-! ### The data of a crossing triple -/

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The data of a crossing: the two occurrence indices and the walk (with its endpoints). -/
abbrev MinData : Type := ℤ × ℤ × AnyWalk

/-- The data of a crossing triple. -/
noncomputable def tripleData {π : RoadPair P g n} {φ : ℝ} {j : ℤ} {x : World π.U (Bool × ℤ)}
    (t : CrossingTriple π φ j x) : MinData :=
  (t.1, t.2.1, ⟨_, _, t.2.2⟩)

/-- The data of the first minimizing crossing (`none` if there is none). -/
noncomputable def minData (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) :
    Option MinData :=
  (crossingMinimizer π φ j k x).map tripleData

/-- The valid data in the world `x`: the walk joins the two vertex occurrences and is a simple
admissible crossing.
-/
noncomputable def dataSet (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x : World π.U (Bool × ℤ)) : Set MinData :=
  {d | (copyWalk π (gridRoad g n φ (true, j)) x).val.1 d.1 = d.2.2.1 ∧
    (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 d.2.1 = d.2.2.2.1 ∧
    d.2.2.2.2.IsPath ∧ IsAdmissibleCrossing g n φ j k d.2.2.2.2}

/-- The cost of a datum. -/
noncomputable def dataCost (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x : World π.U (Bool × ℤ)) (d : MinData) : ℝ :=
  LinkMeasurableAux.cost π φ j k d.1 d.2.1 d.2.2.2.2 x

/-- The key of a datum. -/
noncomputable def dataKey (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) (d :
MinData) : ℕ :=
  Encodable.encode (d.1 - ⌊wallCenter π φ j k x⌋, d.2.1 - ⌊wallCenter π φ (j + 1) k x⌋, walkCode
  d.2.2.2.2)

/-- The key is injective on the valid data. -/
theorem dataKey_injective (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) :
    ∀ u ∈ dataSet π φ j k x, ∀ v ∈ dataSet π φ j k x,
      dataKey π φ j k x u = dataKey π φ j k x v → u = v := by
  rintro ⟨a, b, u, v, γ⟩ ⟨hu, hv, -, -⟩ ⟨a', b', u', v', γ'⟩ ⟨hu', hv', -, -⟩ h
  simp only at hu hv hu' hv'
  unfold dataKey at h
  have h' := Encodable.encode_injective h
  simp only [Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  subst e1 e2 hu hv hu' hv'
  have := walkCode_injective h3
  subst this
  rfl

/-- The data of the first minimizing crossing is the first minimizer of the costs of the valid data.
-/
theorem minData_eq (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) :
    minData π φ j k x = firstMin (dataSet π φ j k x) (dataCost π φ j k x) (dataKey π φ j k x) := by
  have key := firstMin_transfer (S := CrossingMinimizerSpecAux.crossingSet π φ j k x)
    (S' := dataSet π φ j k x) (c := tripleCost π φ j k x) (c' := dataCost π φ j k x)
    (k := tripleKey π φ j k x) (k' := dataKey π φ j k x)
    (fun t d => tripleData t = d)
    (fun t ht => ⟨tripleData t, ⟨rfl, rfl, ht.1, ht.2⟩, rfl⟩)
    (by
      rintro ⟨a, b, u, v, γ⟩ ⟨hu, hv, hp, ha⟩
      simp only at hu hv hp ha
      subst hu hv
      exact ⟨⟨a, b, γ⟩, ⟨hp, ha⟩, rfl⟩)
    (fun t d h => by subst h; rfl) (fun t d h => by subst h; rfl)
    (dataKey_injective π φ j k x)
  unfold minData
  rw [crossingMinimizer_eq_firstMin]
  rcases key with ⟨h1, h2⟩ | ⟨t, d, h1, h2, h3⟩
  · rw [h1, h2]
    rfl
  · rw [h1, h2, ← h3]
    rfl

/-- The data of the first minimizing crossing are measurable functions of the grid world. -/
theorem measurable_minData (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (minData π φ j k) := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hcut (i : ℤ) (r : ℤ) : Measurable (wallCenter π φ i r) :=
    Roads.measurable_cutParameter (copyMeasurable_walk π (gridRoad g n φ (true, i))) _
  have hS (d : MinData) : MeasurableSet {x | d ∈ dataSet π φ j k x} := by
    obtain ⟨a, b, u, v, γ⟩ := d
    exact (measurableSet_eq_fun
      (Roads.measurable_walkVertex (copyMeasurable_walk π _) measurable_const)
      measurable_const).inter
      ((measurableSet_eq_fun
        (Roads.measurable_walkVertex (copyMeasurable_walk π _) measurable_const)
        measurable_const).inter
        ((MeasurableSet.const _).inter (MeasurableSet.const _)))
  have hc (d : MinData) : Measurable (fun x => dataCost π φ j k x d) :=
    LinkMeasurableAux.cost_measurable π φ j k d.1 d.2.1 d.2.2.2.2
  have hk (d : MinData) : Measurable (fun x => dataKey π φ j k x d) := by
    have h1 := Int.measurable_floor.comp (hcut j k)
    have h2 := Int.measurable_floor.comp (hcut (j + 1) k)
    exact measurable_comp₂ h1 h2 (fun p q => Encodable.encode (d.1 - p, d.2.1 - q, walkCode
    d.2.2.2.2))
  have := measurable_firstMin (dataSet π φ j k) (dataCost π φ j k) (dataKey π φ j k) hS hc hk
    (dataKey_injective π φ j k)
  convert this using 1
  funext x
  exact minData_eq π φ j k x

/-- `Option.bind` over the first minimizing crossing, with a continuation reading only its data, is
measurable.
-/
theorem measurable_bind_minimizer {Ω : Type*} [MeasurableSpace Ω] {π : RoadPair P g n} {φ : ℝ} {j k
: ℤ}
    {w : Ω → World π.U (Bool × ℤ)} {β : Type*} [MeasurableSpace (Option β)]
    (hw : @Measurable _ _ _ (worldMeasurableSpace π.U (Bool × ℤ)) w)
    (F : ℤ → ℤ → AnyWalk → Ω → Option β) (hF : ∀ a b γ, Measurable (F a b γ)) :
    Measurable (fun x => (crossingMinimizer π φ j k (w x)).bind
      fun t => F t.1 t.2.1 ⟨_, _, t.2.2⟩ x) := by
  have hm : Measurable (fun x => minData π φ j k (w x)) :=
    (@measurable_minData P _ μ f g n π φ j k).comp hw
  have := measurable_bind hm (F := fun d x => F d.1 d.2.1 d.2.2 x) (fun d => hF _ _ _)
  convert this using 2 with x
  unfold minData
  cases crossingMinimizer π φ j k (w x) <;> rfl

/-- `Option.map` over the first minimizing crossing, reading only its data, is measurable. -/
theorem measurable_map_minimizer {Ω : Type*} [MeasurableSpace Ω] {π : RoadPair P g n} {φ : ℝ} {j k :
ℤ}
    {w : Ω → World π.U (Bool × ℤ)} {β : Type*} [MeasurableSpace (Option β)]
    (hw : @Measurable _ _ _ (worldMeasurableSpace π.U (Bool × ℤ)) w)
    (G : ℤ → ℤ → AnyWalk → β) :
    Measurable (fun x => (crossingMinimizer π φ j k (w x)).map
      fun t => G t.1 t.2.1 ⟨_, _, t.2.2⟩) := by
  have hm : Measurable (fun x => minData π φ j k (w x)) :=
    (@measurable_minData P _ μ f g n π φ j k).comp hw
  have := measurable_map hm (fun d => G d.1 d.2.1 d.2.2)
  convert this using 2 with x
  unfold minData
  cases crossingMinimizer π φ j k (w x) <;> rfl

end AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux
