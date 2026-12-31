/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Lean Pool adapted the imports and updated the code for its Lean and Mathlib version. -/

module

public import LeanPool.SidorenkoCases.Graphon
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Sidorenko's inequality for complete bipartite graphs in graphons

Direct proof via Fubini's theorem on product probability spaces and two applications
of Jensen's inequality (`ConvexOn.map_integral_le`) for `r ↦ r ^ |B|` and `r ↦ r ^ |A|`.
-/

@[expose] public section

open Finset SimpleGraph MeasureTheory LimitObjects

namespace CompleteBipartiteGraphon

private lemma bipartite_edge_card {A B : Type*} [Fintype A] [Fintype B]
    [DecidableRel (completeBipartiteGraph A B).Adj] :
    (completeBipartiteGraph A B).edgeFinset.card = Fintype.card A * Fintype.card B := by
  have h := encard_edgeSet_completeBipartiteGraph (W₁ := A) (W₂ := B)
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard] at h
  simpa using congrArg ENat.toNat h

private lemma integrand_eq_prod {A B : Type*} [Fintype A] [Fintype B]
    [DecidableRel (completeBipartiteGraph A B).Adj]
    (W : LimitObjects.Graphon) (x : A ⊕ B → UnitInterval) :
    graphonHomIntegrand (completeBipartiteGraph A B) W x =
      ∏ a : A, ∏ b : B, (W (x (.inl a), x (.inr b)) : ℝ) := by
  unfold graphonHomIntegrand
  rw [← Fintype.prod_prod_type']
  symm
  refine Finset.prod_bij (fun (p : A × B) _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_ ?_
  · intro p _
    rw [mem_edgeFinset]
    simp [completeBipartiteGraph_adj]
  · intro p₁ _ p₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      rcases u with a | b <;> rcases v with a' | b'
      · simp [completeBipartiteGraph_adj] at he
      · exact ⟨(a, b'), mem_univ _, rfl⟩
      · exact ⟨(a', b), mem_univ _, Sym2.eq_swap⟩
      · simp [completeBipartiteGraph_adj] at he
  · intro p _
    rfl

private lemma measurable_val (W : LimitObjects.Graphon) :
    Measurable (fun p : UnitInterval × UnitInterval => (W p : ℝ)) :=
  measurable_subtypeVal.comp W.measurable

private lemma integrable_W (W : LimitObjects.Graphon) :
    Integrable (fun p : UnitInterval × UnitInterval => (W p : ℝ)) (volume.prod volume) :=
  Integrable.of_bound (measurable_val W).aestronglyMeasurable 1 <|
  Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (W p).property.1]
    exact (W p).property.2

private lemma integrable_prod_A {A : Type*} [Fintype A] (W : LimitObjects.Graphon) :
    Integrable (fun p : (A → UnitInterval) × UnitInterval => ∏ a : A, (W (p.1 a, p.2) : ℝ))
      ((Measure.pi fun _ : A => (volume : Measure UnitInterval)).prod volume) := by
  have hm : Measurable
      (fun p : (A → UnitInterval) × UnitInterval => ∏ a : A, (W (p.1 a, p.2) : ℝ)) :=
    Finset.measurable_prod univ fun a _ =>
      (measurable_val W).comp (((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun p => ?_
  have h0 : 0 ≤ ∏ a : A, (W (p.1 a, p.2) : ℝ) := Finset.prod_nonneg fun a _ => (W _).property.1
  have h1 : ∏ a : A, (W (p.1 a, p.2) : ℝ) ≤ 1 :=
    Finset.prod_le_one₀ (fun a _ => (W _).property.1) (fun a _ => (W _).property.2)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

private lemma integrable_prod_AB {A B : Type*} [Fintype A] [Fintype B] (W : LimitObjects.Graphon) :
    Integrable
      (fun p : (A → UnitInterval) × (B → UnitInterval) =>
        ∏ a : A, ∏ b : B, (W (p.1 a, p.2 b) : ℝ))
      ((Measure.pi fun _ : A => (volume : Measure UnitInterval)).prod
        (Measure.pi fun _ : B => (volume : Measure UnitInterval))) := by
  have hm : Measurable
      (fun p : (A → UnitInterval) × (B → UnitInterval) =>
        ∏ a : A, ∏ b : B, (W (p.1 a, p.2 b) : ℝ)) :=
    Finset.measurable_prod univ fun a _ =>
      Finset.measurable_prod univ fun b _ =>
        (measurable_val W).comp
          (((measurable_pi_apply a).comp measurable_fst).prodMk
            ((measurable_pi_apply b).comp measurable_snd))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun p => ?_
  have h0 : 0 ≤ ∏ a : A, ∏ b : B, (W (p.1 a, p.2 b) : ℝ) :=
    Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => (W _).property.1
  have h1 : ∏ a : A, ∏ b : B, (W (p.1 a, p.2 b) : ℝ) ≤ 1 :=
    Finset.prod_le_one₀ (fun a _ => Finset.prod_nonneg fun b _ => (W _).property.1)
      (fun a _ => Finset.prod_le_one₀
        (fun b _ => (W _).property.1) (fun b _ => (W _).property.2))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

theorem bound {A B : Type*} [Fintype A] [Fintype B]
    [DecidableRel (completeBipartiteGraph A B).Adj]
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (completeBipartiteGraph A B).edgeFinset.card ≤
      graphonHomDensity (completeBipartiteGraph A B) W := by
  let μA : Measure (A → UnitInterval) := Measure.pi fun _ => volume
  let μB : Measure (B → UnitInterval) := Measure.pi fun _ => volume
  let g : (A → UnitInterval) → ℝ := fun x => ∫ t : UnitInterval, ∏ a : A, (W (x a, t) : ℝ)
  let d : UnitInterval → ℝ := fun t => ∫ s : UnitInterval, (W (s, t) : ℝ)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x =>
    integral_nonneg fun t => Finset.prod_nonneg fun a _ => (W _).property.1
  have hg_le_one : ∀ x, g x ≤ 1 := fun x => by
    have hslice : Integrable (fun t : UnitInterval => ∏ a : A, (W (x a, t) : ℝ)) volume := by
      have hm : Measurable (fun t : UnitInterval => ∏ a : A, (W (x a, t) : ℝ)) :=
        Finset.measurable_prod univ fun a _ =>
          (measurable_val W).comp (measurable_const.prodMk measurable_id)
      exact Integrable.of_bound hm.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun a _ => (W _).property.1)]
        exact Finset.prod_le_one₀ (fun a _ => (W _).property.1) (fun a _ => (W _).property.2)
    calc g x ≤ ∫ _ : UnitInterval, (1 : ℝ) :=
          integral_mono hslice (integrable_const 1) fun t =>
            Finset.prod_le_one₀ (fun a _ => (W _).property.1) (fun a _ => (W _).property.2)
      _ = 1 := by simp
  have hg_meas : StronglyMeasurable g := by
    have hm : StronglyMeasurable
        (fun p : (A → UnitInterval) × UnitInterval => ∏ a : A, (W (p.1 a, p.2) : ℝ)) :=
      (Finset.measurable_prod univ fun a _ =>
        (measurable_val W).comp
          (((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
    exact hm.integral_prod_right
  have hg_int : Integrable g μA :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
      exact hg_le_one x
  have hg_pow_int : Integrable (fun x => g x ^ Fintype.card B) μA :=
    Integrable.of_bound (hg_meas.pow _).aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg_nonneg x) _)]
        exact pow_le_one₀ (hg_nonneg x) (hg_le_one x)
  have hd_nonneg : ∀ t, 0 ≤ d t := fun t => integral_nonneg fun s => (W _).property.1
  have hd_le_one : ∀ t, d t ≤ 1 := fun t => by
    have hslice : Integrable (fun s : UnitInterval => (W (s, t) : ℝ)) volume :=
      Integrable.of_bound
        ((measurable_val W).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1 <|
          Filter.Eventually.of_forall fun s => by
            rw [Real.norm_eq_abs, abs_of_nonneg (W _).property.1]
            exact (W _).property.2
    calc d t ≤ ∫ _ : UnitInterval, (1 : ℝ) :=
          integral_mono hslice (integrable_const 1) fun s => (W _).property.2
      _ = 1 := by simp
  have hd_meas : StronglyMeasurable d := (measurable_val W).stronglyMeasurable.integral_prod_left
  have hd_int : Integrable d volume :=
    Integrable.of_bound hd_meas.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg t)]
      exact hd_le_one t
  have hd_pow_int : Integrable (fun t => d t ^ Fintype.card A) volume :=
    Integrable.of_bound (hd_meas.pow _).aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hd_nonneg t) _)]
        exact pow_le_one₀ (hd_nonneg t) (hd_le_one t)
  have hhom_eq : graphonHomDensity (completeBipartiteGraph A B) W =
      ∫ x, g x ^ Fintype.card B ∂μA := by
    unfold graphonHomDensity
    simp_rw [integrand_eq_prod]
    let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => UnitInterval)
    have hmp : MeasurePreserving e.symm (μA.prod μB) (Measure.pi fun _ : A ⊕ B => volume) :=
      measurePreserving_sumPiEquivProdPi_symm (fun _ : A ⊕ B => (volume : Measure UnitInterval))
    rw [← hmp.integral_comp']
    have hfun : (fun p : (A → UnitInterval) × (B → UnitInterval) =>
          ∏ a : A, ∏ b : B, (W (e.symm p (.inl a), e.symm p (.inr b)) : ℝ)) =
        (fun p : (A → UnitInterval) × (B → UnitInterval) =>
          ∏ a : A, ∏ b : B, (W (p.1 a, p.2 b) : ℝ)) := by
      funext p
      rfl
    rw [hfun, integral_prod _ (integrable_prod_AB W)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    calc ∫ y : B → UnitInterval, (∏ a : A, ∏ b : B, (W (x a, y b) : ℝ)) ∂μB
        = ∫ y : B → UnitInterval, (∏ b : B, ∏ a : A, (W (x a, y b) : ℝ)) ∂μB :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ => Finset.prod_comm)
      _ = g x ^ Fintype.card B :=
          MeasureTheory.integral_fintype_prod_eq_pow
            (fun t : UnitInterval => ∏ a : A, (W (x a, t) : ℝ))
  have hg_integral : ∫ x, g x ∂μA = ∫ t : UnitInterval, d t ^ Fintype.card A := by
    calc ∫ x, g x ∂μA
        = ∫ t : UnitInterval, (∫ x : A → UnitInterval, (∏ a : A, (W (x a, t) : ℝ)) ∂μA) :=
          MeasureTheory.integral_integral_swap (integrable_prod_A W)
      _ = ∫ t : UnitInterval, d t ^ Fintype.card A := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          exact MeasureTheory.integral_fintype_prod_eq_pow (fun s : UnitInterval => (W (s, t) : ℝ))
  have hd_integral : ∫ t : UnitInterval, d t = graphonEdgeDensity W := by
    unfold graphonEdgeDensity
    exact (MeasureTheory.integral_prod_symm _ (integrable_W W)).symm
  have hjensen_A : (graphonEdgeDensity W) ^ Fintype.card A ≤ ∫ x, g x ∂μA := by
    rw [hg_integral, ← hd_integral]
    exact (convexOn_pow (Fintype.card A)).map_integral_le
      (continuous_pow _).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall hd_nonneg) hd_int hd_pow_int
  have hjensen_B : (∫ x, g x ∂μA) ^ Fintype.card B ≤
      graphonHomDensity (completeBipartiteGraph A B) W := by
    rw [hhom_eq]
    exact (convexOn_pow (Fintype.card B)).map_integral_le
      (continuous_pow _).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall hg_nonneg) hg_int hg_pow_int
  have hedge_nonneg : 0 ≤ graphonEdgeDensity W :=
    integral_nonneg fun p => (W p).property.1
  rw [bipartite_edge_card, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hedge_nonneg _) hjensen_A _).trans hjensen_B

end CompleteBipartiteGraphon
