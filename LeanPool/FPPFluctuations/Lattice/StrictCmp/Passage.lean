/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Classical.BumpLaw
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Passage-time estimates and their limits on lattice rays -/

public section

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

theorem strictCmp_l1Dist_eq (x : Vertex 1) :
    (l1Dist 0 x : ℝ) = |(x.1 : ℝ)| + |(x.2 0 : ℝ)| := by
  rw [l1Dist_comm]
  simp [l1Dist, Nat.cast_natAbs]

private theorem strictCmp_l1Dist_nsmul (n : ℕ) (x : Vertex 1) :
    (l1Dist 0 (n • x) : ℝ) = n * (l1Dist 0 x : ℝ) := by
  rw [strictCmp_l1Dist_eq, strictCmp_l1Dist_eq]
  change |((n • x.1 : ℤ) : ℝ)| + |((n • x.2 0 : ℤ) : ℝ)| = _
  simp [abs_mul, mul_add]

private theorem one_le_l1Dist_of_ne_zero {x : Vertex 1} (hx : x ≠ 0) : 1 ≤ l1Dist 0 x := by
  by_contra! h
  have hn : l1Dist 0 x = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
  have heq := strictCmp_l1Dist_eq x
  rw [hn, Nat.cast_zero] at heq
  have ha : (x.1 : ℝ) = 0 := by
    apply abs_eq_zero.mp
    linarith only [heq, abs_nonneg (x.1 : ℝ), abs_nonneg (x.2 0 : ℝ)]
  have hb : (x.2 0 : ℝ) = 0 := by
    apply abs_eq_zero.mp
    linarith only [heq, abs_nonneg (x.1 : ℝ), abs_nonneg (x.2 0 : ℝ)]
  apply hx
  refine Prod.ext (by exact_mod_cast ha) (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  exact_mod_cast hb

private theorem ae_eventually_not_fewHeavy {P : Measure (Config 1)} {v : ℝ≥0}
    {θ c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hbound : ∀ m : ℕ, 1 ≤ m → P (fewHeavy v θ {0} m) ≤ ENNReal.ofReal (C * Real.exp (-(c * m)))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ fewHeavy v θ {0} n := by
  let B (n : ℕ) := fewHeavy v θ {0} (n + 1)
  have hsum : Summable (fun n : ℕ => C * Real.exp (-c) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
      hc))).mul_left _
  have hB (n : ℕ) : P (B n) ≤ ENNReal.ofReal (C * Real.exp (-c) ^ n) := by
    refine (hbound (n + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_natCast_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; linarith)) hC
  have hfin : (∑' n, P (B n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hB)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  exact eventually_atTop.mpr ⟨N + 1, fun n hn => by
    simpa only [B, Nat.sub_add_cancel (by omega : 1 ≤ n)] using hN (n - 1) (by omega)⟩

private theorem strictCmp_le_passageTime_of_paths (ω : Config 1) (x y : Vertex 1) {r : ℝ}
    (h : ∀ γ : (latticeGraph 1).Walk x y, γ.IsPath → r ≤ (walkCost ω γ : ℝ)) :
    r ≤ (passageTime ω x y : ℝ) := by
  by_cases hr : 0 ≤ r
  · have : Nonempty ((latticeGraph 1).Walk x y) := by
      obtain ⟨γ, _, _⟩ := exists_isPath_length_eq_l1Dist x y
      exact ⟨γ⟩
    rw [← Real.coe_toNNReal _ hr, NNReal.coe_le_coe]
    unfold passageTime
    refine le_ciInf fun γ => (NNReal.coe_le_coe.mp ?_).trans (walkCost_bypass_le ω γ)
    simpa only [Real.coe_toNNReal _ hr] using h γ.bypass γ.bypass_isPath
  · exact (le_of_not_ge hr).trans (NNReal.coe_nonneg _)

private theorem heavyCount_ge_of_not_fewHeavy {v : ℝ≥0} {θ : ℝ} {m : ℕ}
    {ω : Config 1} (hω : ω ∉ fewHeavy v θ {0} m)
    {y : Vertex 1} (γ : (latticeGraph 1).Walk 0 y) (hγ : γ.IsPath) (hm : m ≤ γ.length) :
    θ * γ.length ≤ (heavyCount v ω γ : ℝ) :=
  le_of_not_gt fun h => hω ⟨0, Finset.mem_singleton_self _, y, γ, hγ, hm, h⟩

private theorem bump_passage_lower {v : ℝ≥0} {θ : ℝ} {m : ℕ} (hθ : 0 ≤ θ)
    {ω : Config 1} (hω : ω ∉ fewHeavy v θ {0} m) {y : Vertex 1} (hm : m ≤ l1Dist 0 y) :
    (passageTime ω 0 y : ℝ) + θ * (l1Dist 0 y : ℝ) ≤
      (passageTime (bumpConfig v ω) 0 y : ℝ) := by
  refine strictCmp_le_passageTime_of_paths _ _ _ fun γ hγ => ?_
  have hl := l1Dist_le_length γ
  rw [walkCost_bumpConfig]
  exact add_le_add (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ))
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hθ).trans
      (heavyCount_ge_of_not_fewHeavy hω γ hγ (hm.trans hl)))

private theorem heavy_walkCost_lower {v τ : ℝ≥0} {ω : Config 1} (hω : ∀ e, τ ≤ ω e)
    {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) :
    (τ : ℝ) * γ.length + ((v : ℝ) - τ) * heavyCount v ω γ ≤ (walkCost ω γ : ℝ) := by
  induction γ with
  | nil => simp [heavyCount, walkCost]
  | @cons u w y h γ ih =>
    let e : Edge 1 := ⟨s(u, w), h⟩
    let d : (latticeGraph 1).Dart := ⟨(u, w), h⟩
    let keep (t : (latticeGraph 1).Dart) := decide (v ≤ ω ⟨t.edge, t.edge_mem⟩)
    have hcount : heavyCount v ω (γ.cons h) =
        heavyCount v ω γ + (if v ≤ ω e then 1 else 0) := by
      change ((d :: γ.darts).filter keep).length = (γ.darts.filter keep).length + _
      rw [List.filter_cons]
      change (if decide (v ≤ ω e) = true then d :: γ.darts.filter keep
        else γ.darts.filter keep).length = _
      by_cases hv : v ≤ ω e
      · simp only [hv, decide_true, ite_true, List.length_cons]
      · simp only [hv, decide_false, Bool.false_eq_true, ite_false, add_zero]
    rw [walkCost_cons, NNReal.coe_add, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
      hcount]
    change _ ≤ (ω e : ℝ) + (walkCost ω γ : ℝ)
    by_cases hv : v ≤ ω e
    · simp only [hv, ite_true, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith only [ih, NNReal.coe_le_coe.mpr hv]
    · simp only [hv, ite_false, add_zero, mul_add, mul_one]
      linarith only [ih, NNReal.coe_le_coe.mpr (hω e)]

private theorem gap_passage_lower {v τ : ℝ≥0} {θ : ℝ} {m : ℕ} (hθ : 0 ≤ θ) (hτv : τ ≤ v)
    {ω : Config 1} (hω : ω ∉ fewHeavy v θ {0} m) (hτω : ∀ e, τ ≤ ω e)
    {y : Vertex 1} (hm : m ≤ l1Dist 0 y) :
    ((τ : ℝ) + θ * ((v : ℝ) - τ)) * (l1Dist 0 y : ℝ) ≤ (passageTime ω 0 y : ℝ) := by
  refine strictCmp_le_passageTime_of_paths _ _ _ fun γ hγ => ?_
  have hl := l1Dist_le_length γ
  have hvτ : 0 ≤ (v : ℝ) - τ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτv)
  calc
    _ ≤ ((τ : ℝ) + θ * ((v : ℝ) - τ)) * γ.length :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by positivity)
    _ = (τ : ℝ) * γ.length + ((v : ℝ) - τ) * (θ * γ.length) := by ring
    _ ≤ _ := (add_le_add_right (mul_le_mul_of_nonneg_left
      (heavyCount_ge_of_not_fewHeavy hω γ hγ (hm.trans hl)) hvτ) _).trans
        (heavy_walkCost_lower hτω γ)

private theorem le_l1Dist_nsmul {x : Vertex 1} (hx : x ≠ 0) (n : ℕ) :
    n ≤ l1Dist 0 (n • x) := by
  suffices (n : ℝ) ≤ (l1Dist 0 (n • x) : ℝ) from Nat.cast_le.mp this
  rw [strictCmp_l1Dist_nsmul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (one_le_l1Dist_of_ne_zero
    hx))

theorem timeConstant_add_l1Dist_le_of_fewHeavy {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {v : ℝ≥0} {θ c C : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c) (hC : 0 ≤ C)
    (hbound : ∀ m : ℕ, 1 ≤ m → P (fewHeavy v θ {0} m) ≤ ENNReal.ofReal (C * Real.exp (-(c * m))))
    {μ μp : PtNorm 1} (hμ : IsTimeConstant P μ) (hμp : IsTimeConstant (P.map (bumpConfig v)) μp)
    (x : Vertex 1) :
    μ.val (point x) + θ * (l1Dist 0 x : ℝ) ≤ μp.val (point x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hmap : MeasurePreserving (bumpConfig v) P (P.map (bumpConfig v)) :=
    ⟨measurable_bumpConfig v, rfl⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (passageTime (bumpConfig v ω) 0 (n • x) : ℝ) / n) atTop (𝓝 (μp.val (point x))) :=
    hmap.quasiMeasurePreserving.ae (hμp x)
  obtain ⟨ω, hω, h₁, h₂⟩ :=
    ((ae_eventually_not_fewHeavy hc hC hbound).and ((hμ x).and hlim)).exists
  refine le_of_tendsto_of_tendsto (h₁.add tendsto_const_nhds) h₂ ?_
  filter_upwards [hω, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := bump_passage_lower hθ hn (le_l1Dist_nsmul hx n)
  rw [strictCmp_l1Dist_nsmul] at h
  apply (le_div_iff₀ hnpos).mpr
  rw [add_mul, div_mul_cancel₀ _ hnpos.ne']
  convert h using 1
  ring

theorem l1Dist_mul_le_timeConstant_of_fewHeavy {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {v τ : ℝ≥0} {θ c C : ℝ} (hτv : τ ≤ v) (hθ : 0 ≤ θ) (hc : 0 < c) (hC : 0 ≤ C)
    (hbound : ∀ m : ℕ, 1 ≤ m → P (fewHeavy v θ {0} m) ≤ ENNReal.ofReal (C * Real.exp (-(c * m))))
    (hτ : ∀ᵐ ω ∂P, ∀ e, τ ≤ ω e) {μ : PtNorm 1} (hμ : IsTimeConstant P μ) (x : Vertex 1) :
    ((τ : ℝ) + θ * ((v : ℝ) - τ)) * (l1Dist 0 x : ℝ) ≤ μ.val (point x) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨ω, hω, hτω, hlim⟩ :=
    ((ae_eventually_not_fewHeavy hc hC hbound).and (hτ.and (hμ x))).exists
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [hω, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := gap_passage_lower hθ hτv hn hτω (le_l1Dist_nsmul hx n)
  rw [strictCmp_l1Dist_nsmul] at h
  apply (le_div_iff₀ hnpos).mpr
  convert h using 1
  ring

end FPPLattice
