/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.FixedLabel
public import LeanPool.IrregularRegular.Threshold
import Mathlib.Tactic

/-! Identification of the threshold degree law, equation (28). -/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IrregularRegular

/-- The labels on any injected finite family of vertices have their own product law. -/
theorem label_subfamily {V I : Type*} [Fintype V] [Fintype I] (f : I → V)
    (hf : Function.Injective f) :
    (labelMeasure V).map (fun (x : V → ℝ) i => x (f i)) = labelMeasure I := by
  have hi := (label_indep V).precomp hf
  rw [hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply (f i)).aemeasurable)]
  unfold labelMeasure
  congr 1
  funext i
  exact label_marginal V (f i)

/-- The vertex label and its entire tuple of distinct neighbor labels have the
product measure used to compute the conditional binomial law. -/
theorem vertex_neighbor_labels {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (labelMeasure V).map (fun x : V → ℝ =>
      (x v, fun j : (↑(G.neighborFinset v) : Type _) => x j)) =
      uniformUnit.prod (labelMeasure (↑(G.neighborFinset v) : Type _)) := by
  classical
  let S : Finset V := {v}
  let T := G.neighborFinset v
  have hd : Disjoint S T := disjoint_singleton_left.mpr (G.notMem_neighborFinset_self v)
  have h := ((label_indep V).indepFun_finset S T hd (fun i => measurable_pi_apply i)).comp
    (measurable_pi_apply (⟨v, mem_singleton_self v⟩ : (↑S : Type _))) measurable_id
  have hf : Measurable (fun x : V → ℝ => x v) := measurable_pi_apply v
  have hg : Measurable (fun (x : V → ℝ) (i : (↑T : Type _)) => x i) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : V)
  have hp := h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  change (labelMeasure V).map (fun x : V → ℝ => (x v, fun i : (↑T : Type _) => x i)) =
    ((labelMeasure V).map (fun x => x v)).prod ((labelMeasure V).map (fun (x : V → ℝ) (i : (↑T :
      Type _)) => x i)) at hp
  rw [label_marginal,
    label_subfamily (fun i : (↑T : Type _) => (i : V)) Subtype.val_injective] at hp
  exact hp

/-- In the random threshold subgraph of a regular graph, each vertex degree is
uniform on `0, …, d`. -/
theorem threshold_degree_uniform {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (v : V) (k : ℕ) (hk : k ≤ d) :
    (labelMeasure V) {x | (thresholdGraph G x).degree v = k} =
      ENNReal.ofReal (1 / ((d : ℝ) + 1)) := by
  classical
  let T := G.neighborFinset v
  let f (x : V → ℝ) : ℝ × ((↑T : Type _) → ℝ) := (x v, fun j => x j)
  let B (p : ℝ × ((↑T : Type _) → ℝ)) : ℕ := (univ.filter fun j => 1 ≤ p.1 + p.2 j).card
  have hBm : Measurable B := by
    unfold B
    simp only [card_eq_sum_ones, sum_filter]
    apply Finset.measurable_fun_sum _
    intro j _
    have h : MeasurableSet {p : ℝ × ((↑T : Type _) → ℝ) | 1 ≤ p.1 + p.2 j} :=
      measurableSet_le measurable_const (measurable_fst.add ((measurable_pi_apply j).comp
        measurable_snd))
    have hm := (measurable_const : Measurable (fun _ : ℝ × ((↑T : Type _) → ℝ) => (1 :
      ℕ))).indicator h
    convert hm using 1
    funext p
    simp only [Set.indicator, Set.mem_ofPred]
  have hE : MeasurableSet {p : ℝ × ((↑T : Type _) → ℝ) | B p = k} :=
    hBm (measurableSet_singleton k)
  have hdeg (x : V → ℝ) : B (f x) = (thresholdGraph G x).degree v := by
    let I := (thresholdGraph G x).neighborFinset v
    have hI : I ⊆ T := by
      intro w hw
      simp only [I, T, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw.1
    let emb : (↑T : Type _) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hh : (univ.filter (fun j : (↑T : Type _) => 1 ≤ x v + x j)).map emb = I := by
      ext w
      simp only [mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        simp only [I, SimpleGraph.mem_neighborFinset]
        exact ⟨by simpa only [emb, Function.Embedding.coeFn_mk, T, SimpleGraph.mem_neighborFinset]
          using j.property, hj⟩
      · intro hw
        have hh := hI hw
        simp only [I, SimpleGraph.mem_neighborFinset] at hw
        exact ⟨⟨w, hh⟩, hw.2, rfl⟩
    change (univ.filter (fun j : (↑T : Type _) => 1 ≤ x v + x j)).card = I.card
    simpa only [card_map] using congrArg Finset.card hh
  have hpre : {x | (thresholdGraph G x).degree v = k} = f ⁻¹' {p | B p = k} := by
    ext x
    change (thresholdGraph G x).degree v = k ↔ B (f x) = k
    rw [hdeg]
  rw [hpre, ← Measure.map_apply (show Measurable f by fun_prop) hE]
  change ((labelMeasure V).map f) {p | B p = k} = _
  rw [show (labelMeasure V).map f = uniformUnit.prod (labelMeasure (↑T : Type _)) from
    vertex_neighbor_labels G v]
  have hc : Fintype.card (↑T : Type _) = d := by
    rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, hG v]
  have hu := uniform_hit_count (ι := (↑T : Type _)) k (hc ▸ hk)
  rw [hc] at hu
  exact hu

/-- The degree in a threshold graph is a measurable function of the labels. -/
theorem measurable_threshold_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Measurable (fun x : V → ℝ => (thresholdGraph G x).degree v) := by
  classical
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, card_eq_sum_ones, sum_filter]
  apply Finset.measurable_fun_sum _
  intro w _
  have hm : MeasurableSet {x : V → ℝ | (thresholdGraph G x).Adj v w} := by
    change MeasurableSet {x : V → ℝ | G.Adj v w ∧ 1 ≤ x v + x w}
    by_cases he : G.Adj v w
    · simp only [he, true_and]
      exact measurableSet_le measurable_const ((measurable_pi_apply v).add (measurable_pi_apply w))
    · simp [he]
  have h₁ := (measurable_const : Measurable (fun _ : V → ℝ => (1 : ℕ))).indicator hm
  convert h₁ using 1
  funext x
  simp only [Set.indicator, Set.mem_ofPred]

/-- The mean size of every degree class in the random threshold graph. -/
theorem expected_degreeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (k : ℕ) (hk : k ≤ d) :
    (∫ x, (degreeCount (thresholdGraph G x) k : ℝ) ∂labelMeasure V) =
      (Fintype.card V : ℝ) / ((d : ℝ) + 1) := by
  classical
  let E (v : V) : Set (V → ℝ) := {x | (thresholdGraph G x).degree v = k}
  have hE (v : V) : MeasurableSet (E v) :=
    (measurable_threshold_degree G v) (measurableSet_singleton k)
  let I (v : V) := (E v).indicator (1 : (V → ℝ) → ℝ)
  have hh (x : V → ℝ) : (degreeCount (thresholdGraph G x) k : ℝ) = ∑ v, I v x := by
    simp only [degreeCount, card_eq_sum_ones, sum_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro v _
    simp only [I, E, Set.indicator, Set.mem_ofPred, Pi.one_apply]
    split <;> simp
  simp_rw [hh]
  have hI (v : V) : Integrable (I v) (labelMeasure V) := (integrable_const (1 : ℝ)).indicator (hE v)
  rw [integral_finsetSum univ (fun v _ => hI v)]
  have hp (v : V) : (∫ x, I v x ∂labelMeasure V) = 1 / ((d : ℝ) + 1) := by
    change (∫ x, (E v).indicator (1 : (V → ℝ) → ℝ) x ∂labelMeasure V) = _
    rw [integral_indicator_one (hE v), measureReal_def]
    change ((labelMeasure V) {x | (thresholdGraph G x).degree v = k}).toReal = _
    rw [threshold_degree_uniform G hG v k hk, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hp]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]

/-- A finite weighted sum against the histogram equals the sum over vertices. -/
theorem weighted_degree_eq_hist {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ} (hd : ∀ v, H.degree v ≤ d) (f : ℕ → ℝ) :
    (∑ v, f (H.degree v)) = ∑ i : Fin (d + 1), f i.val * (degreeCount H i.val : ℝ) := by
  classical
  symm
  simp only [degreeCount, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  let i : Fin (d + 1) := ⟨H.degree v, Nat.lt_succ_of_le (hd v)⟩
  simp_rw [show ∀ j : Fin (d + 1), H.degree v = j.val ↔ j = i from fun j =>
    ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩]
  simp [i]

/-- The expectation of a degree statistic is the finite sum of its weights
against the uniform mean histogram. -/
theorem expected_weighted_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (f : ℕ → ℝ) :
    (∫ x, (∑ v, f ((thresholdGraph G x).degree v)) ∂labelMeasure V) =
      ∑ i : Fin (d + 1), f i.val * ((Fintype.card V : ℝ) / ((d : ℝ) + 1)) := by
  classical
  simp_rw [fun x : V → ℝ => weighted_degree_eq_hist (thresholdGraph G x)
    (degree_le_of_spanning hG (thresholdGraph_le G x)) f]
  have hI (i : Fin (d + 1)) : Integrable (fun x => (degreeCount (thresholdGraph G x) i.val : ℝ))
    (labelMeasure V) := by
    let E (v : V) := {x : V → ℝ | (thresholdGraph G x).degree v = i.val}
    have hE (v : V) : MeasurableSet (E v) := (measurable_threshold_degree G v)
      (measurableSet_singleton i.val)
    have hh (x : V → ℝ) : (degreeCount (thresholdGraph G x) i.val : ℝ) =
        ∑ v, (E v).indicator (1 : (V → ℝ) → ℝ) x := by
      simp only [degreeCount, card_eq_sum_ones, sum_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro v _
      simp only [E, Set.indicator, Set.mem_ofPred, Pi.one_apply]
      split <;> simp
    simp_rw [hh]
    exact integrable_finsetSum _ (fun v _ => (integrable_const (1 : ℝ)).indicator (hE v))
  rw [integral_finsetSum univ (fun i _ => (hI i).const_mul (f i.val))]
  simp_rw [integral_const_mul, fun i : Fin (d + 1) => expected_degreeCount G hG i.val
    (Nat.le_of_lt_succ i.isLt)]

end IrregularRegular
