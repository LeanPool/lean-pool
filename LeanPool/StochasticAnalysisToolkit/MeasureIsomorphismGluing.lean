/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Probability.Kernel.Defs

/-!
# From an isomorphism of measures modulo null sets to a bijection, with a parameter

Two maps `u : X → Y` and `v : Y → X` that carry a measure `κ` to `ρ`, with `v ∘ u = id` almost
everywhere, form an isomorphism modulo null sets. On uncountable standard Borel spaces such a pair
is almost everywhere equal to a bimeasurable bijection. Here everything depends on a parameter `a`
in an arbitrary measurable space, and the bijection is jointly measurable in `(a, x)`: with a
predictable σ-field on the parameter, it is predictable. No selection theorem is used.

## Main results

* `exists_measurableSet_null_not_countable`: every s-finite measure on an uncountable standard Borel
  space has an uncountable measurable null set.
* `exists_measurableEquiv_of_leftInverse`: the measurable Schröder–Bernstein theorem, with the
  information that the bijection is, at each point, one of the two embeddings.
* `exists_measurableEquiv_of_ae_leftInverse`: the statement above.

Mathlib's `MeasurableEmbedding.schroederBernstein` gives the bijection without the pointwise
information, which is what lets a null set be absorbed here.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer
  (1995), doi:10.1007/978-1-4612-4190-4, Section 15 (the Borel Schröder–Bernstein theorem, without
  a parameter).
-/

@[expose] public section

open Set Filter ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

/-- **An uncountable null set**: an s-finite measure on an uncountable standard Borel space vanishes
on some uncountable measurable set. Identify the space with `ℝ × ℝ`: only countably many of the
disjoint lines `{t} × ℝ` have a positive mass. -/
theorem exists_measurableSet_null_not_countable {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (hX : ¬ Countable X) (μ : Measure X) [SFinite μ] :
    ∃ C : Set X, MeasurableSet C ∧ ¬ C.Countable ∧ μ C = 0 := by
  have hR : ¬ Countable ℝ := not_countable_iff.2 inferInstance
  have hR2 : ¬ Countable (ℝ × ℝ) := fun h =>
    hR ((Prod.mk_right_injective (0 : ℝ)).countable)
  let e : X ≃ᵐ ℝ × ℝ := PolishSpace.measurableEquivOfNotCountable hX hR2
  have hg : Measurable fun x => (e x).1 := measurable_fst.comp e.measurable
  have hc := Measure.countable_meas_level_set_pos₀ (μ := μ) hg.nullMeasurable
  obtain ⟨t, ht⟩ : ∃ t, t ∉ {t : ℝ | 0 < μ {a | (e a).1 = t}} := by
    by_contra hcon
    push Not at hcon
    exact hR (countable_univ_iff.1 (hc.mono fun t _ => hcon t))
  refine ⟨{a | (e a).1 = t}, hg (measurableSet_singleton t), fun hC => hR ?_, by simpa using ht⟩
  have hinj : Function.Injective fun s : ℝ => (⟨e.symm (t, s), by simp⟩ : {a | (e a).1 = t}) :=
    fun a b hab => by simpa using congrArg Subtype.val hab
  have := hC.to_subtype
  exact hinj.countable

/-- An uncountable standard Borel space embeds in a null set of another one. -/
theorem exists_embedding_null {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (hX : ¬ Countable X) (hY : ¬ Countable Y)
    (μ : Measure Y) [SFinite μ] :
    ∃ (C : Set Y) (j : X → Y) (k : Y → X), MeasurableSet C ∧ μ C = 0 ∧ Measurable j ∧
      Measurable k ∧ (∀ x, j x ∈ C) ∧ ∀ x, k (j x) = x := by
  classical
  obtain ⟨C, hC, hC', hμ⟩ := exists_measurableSet_null_not_countable hY μ
  have := hC.standardBorel
  let e : X ≃ᵐ C := PolishSpace.measurableEquivOfNotCountable hX
    (fun h => hC' (countable_coe_iff.1 h))
  have : Nonempty X := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact hX inferInstance
  let x₀ : X := Classical.arbitrary X
  refine ⟨C, fun x => e x, fun y => if h : y ∈ C then e.symm ⟨y, h⟩ else x₀, hC, hμ,
    measurable_subtypeVal.comp e.measurable, ?_, fun x => (e x).property, fun x => by simp⟩
  exact Measurable.dite (e.symm.measurable) measurable_const hC

/-- **The measurable Schröder–Bernstein theorem**, for two embeddings `f`, `g` with measurable left
inverses: there is a measurable bijection `e` with, at each point, `e x = f x` or `g (e x) = x`. -/
theorem exists_measurableEquiv_of_leftInverse {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} {g : β → α} {f' : β → α} {g' : α → β}
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) (hf' : Measurable f')
    (hg' : Measurable g') (h1 : ∀ x, f' (f x) = x) (h2 : ∀ y, g' (g y) = y) :
    ∃ e : α ≃ᵐ β, ∀ x, e x = f x ∨ g (e x) = x := by
  classical
  let S : ℕ → Set α := fun n => (fun B => g '' (f '' B))^[n] (range g)ᶜ
  have hS : ∀ n, S (n + 1) = g '' (f '' S n) := fun n => Function.iterate_succ_apply' _ _ _
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    induction n with
    | zero => exact hg.measurableSet_range.compl
    | succ n ih =>
      rw [hS]
      exact hg.measurableSet_image' (hf.measurableSet_image' ih)
  set A : Set α := ⋃ n, S n with hA
  have hAm : MeasurableSet A := MeasurableSet.iUnion hSm
  have hfA : MeasurableSet (f '' A) := hf.measurableSet_image' hAm
  have hrange : ∀ x ∉ A, ∃ y, g y = x := fun x hx => by
    by_contra h
    exact hx (mem_iUnion.2 ⟨0, h⟩)
  have k1 : ∀ x ∉ A, g (g' x) = x := fun x hx => by
    obtain ⟨y, rfl⟩ := hrange x hx
    rw [h2]
  have k2 : ∀ x ∉ A, g' x ∉ f '' A := by
    rintro x hx ⟨z, hz, hzx⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    refine hx (mem_iUnion.2 ⟨n + 1, ?_⟩)
    rw [hS]
    exact ⟨g' x, ⟨z, hn, hzx⟩, k1 x hx⟩
  have k3 : ∀ y ∉ f '' A, g y ∉ A := fun y hy hgy => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hgy
    cases n with
    | zero => exact hn ⟨y, rfl⟩
    | succ n =>
      rw [hS] at hn
      obtain ⟨-, ⟨z, hz, rfl⟩, hzy⟩ := hn
      exact hy ⟨z, mem_iUnion.2 ⟨n, hz⟩, hg.injective hzy⟩
  refine ⟨⟨⟨fun x => if x ∈ A then f x else g' x, fun y => if y ∈ f '' A then f' y else g y,
    fun x => ?_, fun y => ?_⟩, Measurable.ite hAm hf.measurable hg',
    Measurable.ite hfA hf' hg.measurable⟩, fun x => ?_⟩
  · by_cases hx : x ∈ A
    · simp only [hx, ite_true, mem_image_of_mem f hx, h1]
    · simp only [hx, ite_false, k2 x hx, k1 x hx]
  · by_cases hy : y ∈ f '' A
    · obtain ⟨z, hz, rfl⟩ := hy
      simp only [mem_image_of_mem f hz, ite_true, h1, hz]
    · simp only [hy, ite_false, k3 y hy, h2]
  · change (if x ∈ A then f x else g' x) = f x ∨ g (if x ∈ A then f x else g' x) = x
    by_cases hx : x ∈ A
    · exact Or.inl (by simp only [hx, ite_true])
    · exact Or.inr (by simp only [hx, ite_false, k1 x hx])

section Parameter

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

omit [StandardBorelSpace X] in
/-- The graph map `(a, x) ↦ (a, F(a, x))` of a family of maps with a jointly measurable family of
left inverses is a measurable embedding. -/
theorem measurableEmbedding_graph_of_leftInverse {F : A × X → Y} {L : A × Y → X}
    (hF : Measurable F) (hL : Measurable L) (h : ∀ a x, L (a, F (a, x)) = x) :
    MeasurableEmbedding fun p : A × X => (p.1, F p) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun q : A × Y => (q.1, L q))
    (measurable_fst.prodMk hF) ?_ (measurable_fst.prodMk hL) fun p => Prod.ext rfl (h p.1 p.2)
  have e : range (fun p : A × X => (p.1, F p)) = {q | F (q.1, L q) = q.2} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact congrArg F (Prod.ext rfl (h p.1 p.2))
    · intro hq
      exact ⟨(q.1, L q), Prod.ext rfl hq⟩
  rw [e]
  exact measurableSet_eq_fun (hF.comp (measurable_fst.prodMk hL)) measurable_snd

/-- **From an isomorphism modulo null sets to a bijection, with a parameter.** Let `κ`, `ρ` be
families of measures on `X`, `Y`, all absolutely continuous with respect to one s-finite measure
(`μ`, `μ'`). If `u(a, ·)` carries `κ_a` to `ρ_a` and `v(a, u(a, x)) = x` for `κ_a`-almost every `x`,
there is a bijection of `A × X` with `A × Y`, measurable both ways, that keeps `a` and is almost
everywhere equal to `u`; so it carries `κ_a` to `ρ_a` for every `a`. -/
theorem exists_measurableEquiv_of_ae_leftInverse (hX : ¬ Countable X) (hY : ¬ Countable Y)
    {κ : A → Measure X} {ρ : A → Measure Y} {μ : Measure X} {μ' : Measure Y} [SFinite μ]
    [SFinite μ'] (hκ : ∀ a, κ a ≪ μ) (hρ : ∀ a, ρ a ≪ μ') {u : A × X → Y} {v : A × Y → X}
    (hu : Measurable u) (hv : Measurable v) (huρ : ∀ a, (κ a).map (fun x => u (a, x)) = ρ a)
    (hvu : ∀ a, ∀ᵐ x ∂κ a, v (a, u (a, x)) = x) :
    ∃ T : A × X ≃ᵐ A × Y, (∀ p, (T p).1 = p.1) ∧ (∀ a, ∀ᵐ x ∂κ a, (T (a, x)).2 = u (a, x)) ∧
      ∀ a, (κ a).map (fun x => (T (a, x)).2) = ρ a := by
  classical
  have hua : ∀ a, Measurable fun x => u (a, x) := fun a => hu.comp measurable_prodMk_left
  have hva : ∀ a, Measurable fun y => v (a, y) := fun a => hv.comp measurable_prodMk_left
  obtain ⟨C, j, k, hC, hC0, hj, hk, hjC, hkj⟩ := exists_embedding_null hX hY μ'
  obtain ⟨D, j', k', hD, hD0, hj', hk', hjD, hkj'⟩ := exists_embedding_null hY hX μ
  -- the symmetric facts
  have hmu : Measurable fun p : A × X => v (p.1, u p) := hv.comp (measurable_fst.prodMk hu)
  have hmv : Measurable fun q : A × Y => u (q.1, v q) := hu.comp (measurable_fst.prodMk hv)
  have huv : ∀ a, ∀ᵐ y ∂ρ a, u (a, v (a, y)) = y := fun a => by
    rw [← huρ a]
    refine (ae_map_iff (hua a).aemeasurable
      (measurableSet_eq_fun (hmv.comp (measurable_prodMk_left (x := a))) measurable_id)).2 ?_
    filter_upwards [hvu a] with x hx
    simp only [Function.comp_apply, hx, id]
  have hvκ : ∀ a, (ρ a).map (fun y => v (a, y)) = κ a := fun a => by
    rw [← huρ a, Measure.map_map (hva a) (hua a)]
    exact (Measure.map_congr (hvu a)).trans Measure.map_id
  -- the two embeddings
  set P : Set (A × X) := {p | v (p.1, u p) = p.2} ∩ u ⁻¹' Cᶜ with hP
  set Q : Set (A × Y) := {q | u (q.1, v q) = q.2} ∩ v ⁻¹' Dᶜ with hQ
  have hPm : MeasurableSet P := (measurableSet_eq_fun hmu measurable_snd).inter (hu hC.compl)
  have hQm : MeasurableSet Q := (measurableSet_eq_fun hmv measurable_snd).inter (hv hD.compl)
  set F : A × X → Y := fun p => if p ∈ P then u p else j p.2 with hF
  set H : A × Y → X := fun q => if q ∈ Q then v q else j' q.2 with hH
  have hFm : Measurable F := Measurable.ite hPm hu (hj.comp measurable_snd)
  have hHm : Measurable H := Measurable.ite hQm hv (hj'.comp measurable_snd)
  set L : A × Y → X := fun q => if q.2 ∈ C then k q.2 else v q with hL
  set K : A × X → Y := fun p => if p.2 ∈ D then k' p.2 else u p with hK
  have hLm : Measurable L := Measurable.ite (measurable_snd hC) (hk.comp measurable_snd) hv
  have hKm : Measurable K := Measurable.ite (measurable_snd hD) (hk'.comp measurable_snd) hu
  have hLF : ∀ a x, L (a, F (a, x)) = x := fun a x => by
    by_cases hx : (a, x) ∈ P
    · have h2 : u (a, x) ∉ C := hx.2
      simp only [hL, hF, hx, ite_true, h2, ite_false]
      exact hx.1
    · simp only [hL, hF, hx, ite_false, hjC, ite_true, hkj]
  have hKH : ∀ a y, K (a, H (a, y)) = y := fun a y => by
    by_cases hy : (a, y) ∈ Q
    · have h2 : v (a, y) ∉ D := hy.2
      simp only [hK, hH, hy, ite_true, h2, ite_false]
      exact hy.1
    · simp only [hK, hH, hy, ite_false, hjD, ite_true, hkj']
  obtain ⟨T, hT⟩ := exists_measurableEquiv_of_leftInverse
    (measurableEmbedding_graph_of_leftInverse hFm hLm hLF)
    (measurableEmbedding_graph_of_leftInverse hHm hKm hKH)
    (measurable_fst.prodMk hLm : Measurable fun q : A × Y => (q.1, L q))
    (measurable_fst.prodMk hKm : Measurable fun p : A × X => (p.1, K p))
    (fun p => Prod.ext rfl (hLF p.1 p.2)) (fun q => Prod.ext rfl (hKH q.1 q.2))
  have hT1 : ∀ p, (T p).1 = p.1 := fun p => by
    rcases hT p with h | h
    · rw [h]
    · exact congrArg Prod.fst h
  have hFu : ∀ a, ∀ᵐ x ∂κ a, F (a, x) = u (a, x) := fun a => by
    have h0 : κ a {x | u (a, x) ∈ C} = 0 := by
      have := hρ a hC0
      rwa [← huρ a, Measure.map_apply (hua a) hC] at this
    filter_upwards [hvu a, measure_eq_zero_iff_ae_notMem.1 h0] with x hx hx'
    have : (a, x) ∈ P := ⟨hx, hx'⟩
    simp only [hF, this, ite_true]
  have hHv : ∀ a, ∀ᵐ y ∂ρ a, H (a, y) = v (a, y) := fun a => by
    have h0 : ρ a {y | v (a, y) ∈ D} = 0 := by
      have := hκ a hD0
      rwa [← hvκ a, Measure.map_apply (hva a) hD] at this
    filter_upwards [huv a, measure_eq_zero_iff_ae_notMem.1 h0] with y hy hy'
    have : (a, y) ∈ Q := ⟨hy, hy'⟩
    simp only [hH, this, ite_true]
  have hTa : ∀ a, Measurable fun x => (T (a, x)).2 := fun a =>
    measurable_snd.comp (T.measurable.comp measurable_prodMk_left)
  have hae : ∀ a, ∀ᵐ x ∂κ a, (T (a, x)).2 = u (a, x) := fun a => by
    -- where `T` is the inverse of the second embedding
    have h2 : ∀ᵐ x ∂κ a, H (a, (T (a, x)).2) = x → (T (a, x)).2 = u (a, x) := by
      rw [← hvκ a, ae_map_iff (hva a).aemeasurable]
      · filter_upwards [hHv a, huv a] with y hy hy' hx
        have : K (a, H (a, (T (a, v (a, y))).2)) = K (a, H (a, y)) := by rw [hx, hy]
        rw [hKH, hKH] at this
        rw [this, hy']
      · have hs : MeasurableSet {x | H (a, (T (a, x)).2) = x} :=
          measurableSet_eq_fun (hHm.comp (measurable_const.prodMk (hTa a))) measurable_id
        have hs' : MeasurableSet {x | (T (a, x)).2 = u (a, x)} :=
          measurableSet_eq_fun (hTa a) (hua a)
        exact hs.imp hs'
    filter_upwards [hFu a, h2] with x hx hx'
    rcases hT (a, x) with h | h
    · rw [← hx]
      exact congrArg Prod.snd h
    · refine hx' ?_
      have e : T (a, x) = (a, (T (a, x)).2) := Prod.ext (hT1 (a, x)) rfl
      rw [← e]
      exact congrArg Prod.snd h
  exact ⟨T, hT1, hae, fun a => (Measure.map_congr (hae a)).trans (huρ a)⟩

end Parameter

end MeasureTheory
