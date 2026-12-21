/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.Independent
public import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Martingale.Basic

/-! First-crossing estimates from the finite product of centered step laws. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The largest absolute partial sum over all times of the finite geometric walk. -/
noncomputable def geometricWalkMaximum {n : ℕ} (w : Fin n → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) => |geometricWalk w k.val|)

private def walkPrefix {n : ℕ} (k : ℕ) (w : Fin n → ℕ) :
    {i : Fin n // i.val < k} → ℕ := fun i => w i.val

private def walkFiltration (n : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Fin n → ℕ))
  where
  seq k := MeasurableSpace.comap (walkPrefix (n := n) k) inferInstance
  mono' := by
    intro i j hij s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    let r : ({k : Fin n // k.val < j} → ℕ) → ({k : Fin n // k.val < i} → ℕ) :=
      fun w k => w ⟨k, k.property.trans_le hij⟩
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨r ⁻¹' t, ht.preimage (measurable_of_countable r), rfl⟩
  le' k := (measurable_of_countable (walkPrefix (n := n) k)).comap_le

private theorem walk_eq_prefix_sum {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    geometricWalk w k = ∑ i : {i : Fin n // i.val < k}, centeredStep (walkPrefix k w i) := by
  classical
  rw [geometricWalk, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rfl

private theorem walk_split {n : ℕ} (w : Fin n → ℕ) {i j : ℕ} (hij : i ≤ j) :
    geometricWalk w j = geometricWalk w i +
      ∑ k : {k : Fin n // ¬ k.val < i}, if k.val.val < j then centeredStep (w k.val) else 0 := by
  classical
  rw [geometricWalk, ← Fintype.sum_subtype_add_sum_subtype (p := fun k : Fin n => k.val < i),
    walk_eq_prefix_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [ite_eq_left (k.property.trans_le hij)]
  rfl

private theorem walk_map_submartingale {n : ℕ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (hc : Continuous g)
    (hi : ∀ k, Integrable (fun w : Fin n → ℕ => g (geometricWalk w k)) (geometricSteps n)) :
    Submartingale (fun k w => g (geometricWalk w k)) (walkFiltration n) (geometricSteps n) := by
  refine submartingale_of_setIntegral_le ?_ hi ?_
  · intro k
    change StronglyMeasurable[walkFiltration n k] (fun w => g (geometricWalk w k))
    rw [show (fun w : Fin n → ℕ => g (geometricWalk w k)) =
        (fun v => g (∑ i, centeredStep (v i))) ∘ walkPrefix k by
      funext w
      exact congrArg g (walk_eq_prefix_sum w k)]
    have hm : @Measurable _ _ (walkFiltration n k) _ (walkPrefix (n := n) k) :=
      comap_measurable _
    exact ((measurable_of_countable _).comp hm).stronglyMeasurable
  intro i j hij s hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℕ) (fun k => k.val < i)
  let μ := Measure.pi (fun _ : {k : Fin n // k.val < i} => geometricStep)
  let ν := Measure.pi (fun _ : {k : Fin n // ¬ k.val < i} => geometricStep)
  have he : MeasurePreserving e (geometricSteps n) (μ.prod ν) :=
    measurePreserving_piEquivPiSubtypeProd _ _
  let P (v : {k : Fin n // k.val < i} → ℕ) := ∑ k, centeredStep (v k)
  let Q (v : {k : Fin n // ¬ k.val < i} → ℕ) :=
    ∑ k, if k.val.val < j then centeredStep (v k) else 0
  have hP (w : Fin n → ℕ) : geometricWalk w i = P (e w).1 := walk_eq_prefix_sum w i
  have hQ (w : Fin n → ℕ) : geometricWalk w j = P (e w).1 + Q (e w).2 := by
    rw [walk_split w hij, hP]
    rfl
  have hQi : Integrable Q ν := by
    apply integrable_finsetSum
    intro k _
    split_ifs
    · exact (measurePreserving_eval (fun _ : {k : Fin n // ¬ k.val < i} => geometricStep) k)
        |>.integrable_comp_of_integrable geometricStep_moments.2.2.1
    · exact integrable_zero _ _ _
  have hQ0 : (∫ v, Q v ∂ν) = 0 := by
    rw [integral_finsetSum _ (fun k _ => ?_)]
    · apply Finset.sum_eq_zero
      intro k _
      split_ifs
      · let hp := measurePreserving_eval (fun _ : {k : Fin n // ¬ k.val < i} => geometricStep) k
        change (∫ v, centeredStep (Function.eval k v) ∂ν) = 0
        rw [← MeasureTheory.integral_map hp.measurable.aemeasurable
          measurable_centeredStep.aestronglyMeasurable, hp.map_eq,
          geometricStep_moments.2.2.2.1]
      · simp
    · split_ifs
      · exact (measurePreserving_eval (fun _ : {k : Fin n // ¬ k.val < i} => geometricStep) k)
          |>.integrable_comp_of_integrable geometricStep_moments.2.2.1
      · exact integrable_zero _ _ _
  have transfer (f : (Fin n → ℕ) → ℝ) (F : _ → ℝ) (hf : ∀ w, f w = F (e w)) :
      (∫ w in walkPrefix i ⁻¹' t, f w ∂geometricSteps n) =
        ∫ v, (Prod.fst ⁻¹' t).indicator F v ∂(μ.prod ν) := by
    rw [← integral_indicator (ht.preimage (measurable_of_countable _)),
      ← he.integral_comp' (g := (Prod.fst ⁻¹' t).indicator F)]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : walkPrefix i w ∈ t
    · rw [indicator_of_mem (show w ∈ walkPrefix i ⁻¹' t from hw),
        indicator_of_mem (show e w ∈ Prod.fst ⁻¹' t from hw), hf]
    · rw [indicator_of_notMem (show w ∉ walkPrefix i ⁻¹' t from hw),
        indicator_of_notMem (show e w ∉ Prod.fst ⁻¹' t from hw)]
  let F (v : ({k : Fin n // k.val < i} → ℕ) × ({k : Fin n // ¬ k.val < i} → ℕ)) :=
    g (P v.1 + Q v.2)
  have hF : Integrable F (μ.prod ν) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    convert hi j using 1
    funext w
    exact (congrArg g (hQ w)).symm
  have hG : Integrable (fun v => g (P v.1)) (μ.prod ν) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    convert hi i using 1
    funext w
    exact (congrArg g (hP w)).symm
  rw [transfer _ (fun v => g (P v.1)) (fun w => congrArg g (hP w)),
    transfer _ F (fun w => congrArg g (hQ w)),
    integral_prod _ (hG.indicator (ht.preimage measurable_fst)),
    integral_prod _ (hF.indicator (ht.preimage measurable_fst))]
  apply integral_mono_ae
    (hG.indicator (ht.preimage measurable_fst)).integral_prod_left
    (hF.indicator (ht.preimage measurable_fst)).integral_prod_left
  filter_upwards [hF.prod_right_ae] with v hv
  by_cases hvt : v ∈ t
  · have hJ := hg.map_integral_le (μ := ν) hc.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => mem_univ _) ((integrable_const (P v)).add hQi) hv
    simp only [Pi.add_apply, integral_add (integrable_const _) hQi, hQ0, add_zero,
      integral_const, probReal_univ, one_smul] at hJ
    simp only [show ∀ b, (Prod.fst ⁻¹' t).indicator (fun z => g (P z.1)) (v, b) = g (P v) from
        fun b => indicator_of_mem (show (v, b) ∈ Prod.fst ⁻¹' t from hvt) _,
      show ∀ b, (Prod.fst ⁻¹' t).indicator F (v, b) = F (v, b) from
        fun b => indicator_of_mem (show (v, b) ∈ Prod.fst ⁻¹' t from hvt) _,
      integral_const, probReal_univ, one_smul]
    exact hJ
  · simp [show ∀ b, (v, b) ∉ Prod.fst ⁻¹' t from fun _ => hvt]

theorem geometricWalk_first_crossing {n : ℕ} {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    (hc : Continuous g)
    (hi : ∀ k, Integrable (fun w : Fin n → ℕ => g (geometricWalk w k)) (geometricSteps n))
    (u : ℝ≥0) :
    (u : ℝ≥0∞) * geometricSteps n
        {w | ∃ k : Fin (n + 1), (u : ℝ) ≤ g (geometricWalk w k.val)} ≤
      ENNReal.ofReal (∫ w in {w | ∃ k : Fin (n + 1), (u : ℝ) ≤ g (geometricWalk w k.val)},
        g (geometricWalk w n) ∂geometricSteps n) := by
  classical
  let A (k : ℕ) := {w : Fin n → ℕ | (u : ℝ) ≤ g (geometricWalk w k)}
  let B (k : Fin (n + 1)) := A k.val \ ⋃ l : Fin k.val, A l.val
  have hsub := walk_map_submartingale hg hc hi
  have hA (k : ℕ) : MeasurableSet[walkFiltration n k] (A k) :=
    measurableSet_le measurable_const (hsub.stronglyMeasurable k).measurable
  have hB (k : Fin (n + 1)) : MeasurableSet[walkFiltration n k.val] (B k) :=
    (hA k.val).diff (MeasurableSet.iUnion fun l => (walkFiltration n).mono l.isLt.le _ (hA l))
  have hBm (k : Fin (n + 1)) : MeasurableSet (B k) := (walkFiltration n).le k _ (hB k)
  have hd : Pairwise (fun k l => Disjoint (B k) (B l)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro w hk hl
    have hlt : k.val < l.val ∨ l.val < k.val :=
      lt_or_gt_of_ne (fun h => hkl (Fin.ext h))
    rcases hlt with h | h
    · exact hl.2 (mem_iUnion.mpr ⟨⟨k, h⟩, hk.1⟩)
    · exact hk.2 (mem_iUnion.mpr ⟨⟨l, h⟩, hl.1⟩)
  have he : {w | ∃ k : Fin (n + 1), (u : ℝ) ≤ g (geometricWalk w k.val)} =
      ⋃ k, B k := by
    ext w
    constructor
    · rintro ⟨k, hk⟩
      have hw : ∃ j : ℕ, w ∈ A j := ⟨k, hk⟩
      have hbound := (Nat.find_min' hw (show w ∈ A k from hk)).trans_lt k.isLt
      refine mem_iUnion.mpr ⟨⟨Nat.find hw, hbound⟩, Nat.find_spec hw, ?_⟩
      intro hprev
      obtain ⟨l, hl⟩ := mem_iUnion.mp hprev
      exact Nat.find_min hw l.isLt hl
    · intro hw
      obtain ⟨k, hk⟩ := mem_iUnion.mp hw
      exact ⟨k, hk.1⟩
  have hpart (k : Fin (n + 1)) :
      (u : ℝ) * (geometricSteps n).real (B k) ≤
        ∫ w in B k, g (geometricWalk w n) ∂geometricSteps n := by
    calc
      _ = ∫ _ in B k, (u : ℝ) ∂geometricSteps n := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in B k, g (geometricWalk w k.val) ∂geometricSteps n :=
        setIntegral_mono_on (integrable_const _) (hi k.val).integrableOn (hBm k) fun _ hw => hw.1
      _ ≤ _ := hsub.setIntegral_le (Nat.le_of_lt_succ k.isLt) (hB k)
  rw [he, ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul u.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [measureReal_iUnion_fintype hd hBm, Finset.mul_sum,
    integral_iUnion_fintype hBm hd (fun _ => (hi n).integrableOn)]
  exact Finset.sum_le_sum fun k _ => hpart k

theorem geometricWalkMaximum_nonneg {n : ℕ} (w : Fin n → ℕ) :
    0 ≤ geometricWalkMaximum w :=
  (abs_nonneg (geometricWalk w 0)).trans
    (Finset.le_sup' (fun k : Fin (n + 1) => |geometricWalk w k.val|)
      (Finset.mem_univ (0 : Fin (n + 1))))

theorem le_geometricWalkMaximum_iff {n : ℕ} {w : Fin n → ℕ} {u : ℝ} :
    u ≤ geometricWalkMaximum w ↔ ∃ k : Fin (n + 1), u ≤ |geometricWalk w k.val| := by
  simp only [geometricWalkMaximum, Finset.le_sup'_iff, Finset.mem_univ, true_and]

end KPZDirectedLandscape.KPZFixedPoint
