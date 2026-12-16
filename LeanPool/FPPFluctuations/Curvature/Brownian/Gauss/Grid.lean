/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Shorten
public import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Minimum
import Mathlib.Probability.Independence.InfinitePi

/-! The joint law of increments across consecutive grid sites (pl:3137–3138). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal BigOperators

private def gaussInterval {K r : ℕ} (y : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
    Finset (GridEdge K) :=
  if hi : i.val + 1 < r + 1 then
    Finset.univ.filter fun e => y i ≤ (e : ℤ) ∧ (e : ℤ) < y ⟨i.val + 1, hi⟩
  else ∅

private theorem gaussInterval_card {K r : ℕ} {y : Fin (r + 1) → ℤ}
    (hy : ∀ i, |y i| ≤ (K : ℤ)) (i : Fin (r + 1)) :
    (gaussInterval y i : Finset (GridEdge K)).card = (gaussSiteGap y i).toNat := by
  classical
  by_cases hi : i.val + 1 < r + 1
  · rw [gaussInterval, gaussSiteGap, dite_eq_left hi, dite_eq_left hi, ← Int.card_Ico]
    let e : GridEdge K ↪ ℤ := Function.Embedding.subtype _
    rw [← Finset.card_map e]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, Finset.mem_Ico.mpr
        ⟨(abs_le.mp (hy i)).1.trans hx.1, hx.2.trans_le (abs_le.mp (hy _)).2⟩⟩, hx, rfl⟩
  · simp only [gaussInterval, gaussSiteGap, dite_eq_right hi, Finset.card_empty, Int.toNat_zero]

private theorem gaussInterval_injective {K r : ℕ} {y : Fin (r + 1) → ℤ} (hy : StrictMono y) :
    Function.Injective (fun a : Σ i : Fin (r + 1), ↥(gaussInterval (K := K) y i) =>
      (a.2 : GridEdge K)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  have ha := a.property
  have hb := b.property
  dsimp only at hab
  have hi : i.val + 1 < r + 1 := by
    by_contra hn
    simp [gaussInterval, hn] at ha
  have hj : j.val + 1 < r + 1 := by
    by_contra hn
    simp [gaussInterval, hn] at hb
  simp only [gaussInterval, dite_eq_left hi, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  simp only [gaussInterval, dite_eq_left hj, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rw [hab] at ha
  rcases lt_trichotomy i j with h | rfl | h
  · have hh : (⟨i.val + 1, hi⟩ : Fin (r + 1)) ≤ j := h
    exact (not_lt_of_ge ((hy.monotone hh).trans hb.1) ha.2).elim
  · cases Subtype.ext hab
    rfl
  · have hh : (⟨j.val + 1, hj⟩ : Fin (r + 1)) ≤ i := h
    exact (not_lt_of_ge ((hy.monotone hh).trans ha.1) hb.2).elim

private theorem gaussInterval_measurePreserving {K r : ℕ} {y : Fin (r + 1) → ℤ}
    (hy : StrictMono y) (hw : ∀ i, |y i| ≤ (K : ℤ)) (v : ℝ≥0) :
    MeasurePreserving
      (fun (ξ : GridEdge K → ℝ) (i : Fin (r + 1)) =>
        ∑ e : ↥(gaussInterval (K := K) y i), ξ e)
      (gaussIncrLaw (GridEdge K) v)
      (Measure.pi fun i => gaussianReal 0 (((gaussSiteGap y i).toNat : ℝ≥0) * v)) := by
  let I (i : Fin (r + 1)) := ↥(gaussInterval (K := K) y i)
  let e (a : Σ i, I i) : GridEdge K := a.2
  let curry := MeasurableEquiv.piCurry (fun (i : Fin (r + 1)) (_ : I i) => ℝ)
  have he : MeasurePreserving (fun (ξ : GridEdge K → ℝ) a => ξ (e a))
      (gaussIncrLaw (GridEdge K) v) (gaussIncrLaw (Σ i, I i) v) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [gaussIncrLaw, Measure.infinitePi_eq_pi] using
      Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : GridEdge K => gaussianReal 0 v) (gaussInterval_injective hy)
  have hc : MeasurePreserving curry (gaussIncrLaw (Σ i, I i) v)
      (Measure.pi fun i => gaussIncrLaw (I i) v) := by
    refine ⟨curry.measurable, ?_⟩
    simpa only [curry, gaussIncrLaw, Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_piCurry (fun (i : Fin (r + 1)) (_ : I i) => gaussianReal 0 v)
  have hs (i : Fin (r + 1)) : MeasurePreserving (fun ξ : I i → ℝ => ∑ a, ξ a)
      (gaussIncrLaw (I i) v) (gaussianReal 0 (((gaussSiteGap y i).toNat : ℝ≥0) * v)) := by
    apply HasLaw.measurePreserving _ (by fun_prop)
    have hcard : Fintype.card (I i) = (gaussSiteGap y i).toNat := by
      simpa only [I, Fintype.card_coe] using gaussInterval_card hw i (K := K)
    simpa [hcard] using hasLaw_sum_mul_gaussIncrLaw (I i) v (fun _ => 1)
  exact (measurePreserving_pi _ _ hs).comp (hc.comp he)

private theorem gauss_gridCoeff_sub {a b e : ℤ} (hab : a ≤ b) :
    gridCoeff b e - gridCoeff a e = if a ≤ e ∧ e < b then 1 else 0 := by
  unfold gridCoeff
  split_ifs <;> norm_num <;> omega

private theorem gauss_gridWalk_step {K r : ℕ} {y : Fin (r + 1) → ℤ} (hy : StrictMono y)
    (ξ : GridEdge K → ℝ) (i : Fin (r + 1)) (hi : i.val + 1 < r + 1) :
    gridWalk ξ (y ⟨i.val + 1, hi⟩) - gridWalk ξ (y i) =
      ∑ e : ↥(gaussInterval (K := K) y i), ξ (e : GridEdge K) := by
  classical
  have h : y i ≤ y ⟨i.val + 1, hi⟩ := hy.monotone (by change i.val ≤ i.val + 1; omega)
  simp only [gridWalk, ← Finset.sum_sub_distrib, ← sub_mul, gauss_gridCoeff_sub h, ite_mul,
    one_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.sum_coe_sort (gaussInterval (K := K) y i) ξ]
  unfold gaussInterval
  rw [dite_eq_left hi]

private theorem gauss_gridWalk_prefix {K r : ℕ} {y : Fin (r + 1) → ℤ}
    (hy : StrictMono y) (ξ : GridEdge K → ℝ) (i : Fin (r + 1)) :
    gridWalk ξ (y i) - gridWalk ξ (y 0) =
      ∑ l ∈ Finset.Iio i, ∑ e : ↥(gaussInterval (K := K) y l), ξ (e : GridEdge K) := by
  classical
  induction i using Fin.induction with
  | zero =>
    rw [show Finset.Iio (0 : Fin (r + 1)) = ∅ by simp [Finset.eq_empty_iff_forall_notMem],
      Finset.sum_empty, sub_self]
  | succ i ih =>
    have hi : i.castSucc.val + 1 < r + 1 := i.succ.isLt
    have hset : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
      ext l
      simp only [Finset.mem_Iio, Finset.mem_insert]
      constructor
      · intro h
        have h' : l.val < i.val + 1 := h
        by_cases he : l.val = i.val
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (show l.val < i.val by omega)
      · rintro (rfl | h)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt h
    rw [hset, Finset.sum_insert (by simp), ← ih, ← gauss_gridWalk_step hy ξ i.castSucc hi]
    change _ = gridWalk ξ (y i.succ) - gridWalk ξ (y i.castSucc) + _
    ring

/-- The expected priced minimum of the walk can be computed using independent normals, one per
gap. The value at the first site has zero mean. -/
theorem gauss_gridWalk_minimum {K r : ℕ} (y : Fin (r + 1) → ℤ)
    (hy : StrictMono y) (hw : ∀ i, |y i| ≤ (K : ℤ)) (u : Fin (r + 1) → ℝ) (v : ℝ≥0) :
    (∫ ξ, ⨅ i, u i + gridWalk ξ (y i) ∂gaussIncrLaw (GridEdge K) v) =
      ∫ η, ⨅ i, u i + ∑ l ∈ Finset.Iio i, η l
        ∂(Measure.pi fun l => gaussianReal 0 (((gaussSiteGap y l).toNat : ℝ≥0) * v)) := by
  let P := gaussIncrLaw (GridEdge K) v
  let B (ξ : GridEdge K → ℝ) i := gridWalk ξ (y i)
  have hB (i : Fin (r + 1)) : Integrable (B · i) P :=
    ((hasLaw_gridWalk K v (y i) (hw i)).measurePreserving (measurable_gridWalk
    _)).integrable_comp_of_integrable (gauss_integrable_gaussianReal_id _)
  have hmean : ∫ ξ, B ξ 0 ∂P = 0 := by
    have h := hasLaw_gridWalk K v (y 0) (hw 0)
    have he := integral_map (μ := P) h.aemeasurable
      (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (id : ℝ → ℝ) _)
    change (∫ x, x ∂P.map (B · 0)) = ∫ ξ, B ξ 0 ∂P at he
    rw [show P.map (B · 0) = _ from h.map_eq, integral_id_gaussianReal] at he
    exact he.symm
  let f (ξ : Fin (r + 1) → ℝ) := ⨅ i, u i + ∑ l ∈ Finset.Iio i, ξ l
  have hf : Measurable f := Measurable.iInf fun i => by fun_prop
  have hm := gaussInterval_measurePreserving hy hw v
  have he := integral_map (μ := P) hm.measurable.aemeasurable hf.aestronglyMeasurable
  rw [show P.map _ = _ from hm.map_eq] at he
  change _ = ∫ η, f η ∂_
  rw [he]
  change (∫ ξ, ⨅ i, u i + B ξ i ∂P) =
    ∫ ξ, ⨅ i, u i + ∑ l ∈ Finset.Iio i, ∑ e : ↥(gaussInterval (K := K) y l), ξ (e : GridEdge K) ∂P
  simp_rw [← gauss_gridWalk_prefix hy, ← add_sub_assoc, sub_eq_add_neg, gauss_ciInf_add]
  change _ = ∫ ξ, (⨅ i, u i + B ξ i) + -B ξ 0 ∂P
  have hi (i : Fin (r + 1)) : Integrable (fun ξ => u i + B ξ i) P :=
    (integrable_const _).add (hB i)
  have hneg : Integrable (fun ξ => -B ξ 0) P := (hB 0).neg
  rw [integral_add (gauss_integrable_ciInf hi) hneg, integral_neg, hmean, neg_zero, add_zero]

end FPPCurvature
