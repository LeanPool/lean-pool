/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PoincareA
public import Mathlib.MeasureTheory.Measure.Real

/-! # Covering estimates from the reference measure alone -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Measure assumptions for comparing volumes and kernel rows on metric balls. -/
structure BallData (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  /-- The reference measure used for ball volumes. -/
  μ : Measure X
  pos : μ.IsOpenPosMeasure
  measure_ball_lt_top : ∀ x : X, ∀ r : ℝ, μ (ball x r) < ⊤

namespace BallData
variable (G : BallData X) {c R t r s M : ℝ} {x y o : X} {n : ℕ}

/-- Volume doubling below the given radius for the reference measure. -/
def rowVolume (R c : ℝ) : Prop :=
  ∀ x : X, ∀ s : ℝ, 0 < s → s ≤ R →
    G.μ (ball x (2*s)) ≤ ENNReal.ofReal c * G.μ (ball x s)

/-- The real-valued measure of an open ball. -/
def V (x : X) (r : ℝ) := (G.μ (ball x r)).toReal
theorem V_pos (x : X) (p : 0 < r) : 0 < G.V x r := by
  have := G.pos
  exact ENNReal.toReal_pos (measure_ball_pos _ _ p).ne' (G.measure_ball_lt_top _ _).ne

variable [OpensMeasurableSpace X]
omit [OpensMeasurableSpace X] in
theorem volume_double (hc : 1 ≤ c) (D : G.rowVolume R c) (hs : 0 < s) (j : s ≤ R) (x : X) :
    G.V x (2*s) ≤ c * G.V x s := by
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (G.measure_ball_lt_top x s).ne) (D x s hs j)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0 ≤ c)] at q
  exact q

omit [OpensMeasurableSpace X] in
theorem volume_move [GeodesicSpace X] (hc : 1 ≤ c) (D : G.rowVolume R c)
    (hs : 0 < s) (j : s ≤ R) (i : dist x y ≤ n * s) : G.V x s ≤ c^n * G.V y s := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at i
    simp [dist_eq_zero.mp (le_antisymm i dist_nonneg)]
  | succ n ih =>
    obtain ⟨z,hz,hy⟩ := geo_step x y s hs.le
    have k : ball x s ⊆ ball z (2*s) := by
      intro w hw
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w x z]
    have a : G.V x s ≤ G.V z (2*s) :=
      ENNReal.toReal_mono (G.measure_ball_lt_top z _).ne (measure_mono k)
    have b : dist z y ≤ n*s := by
      push_cast at i
      exact hy.trans (max_le (by linarith) (by positivity))
    rw [pow_succ',mul_assoc]
    exact (a.trans (G.volume_double hc D hs j z)).trans
      (mul_le_mul_of_nonneg_left (ih b) (by linarith))

theorem packing (hc : 1 ≤ c) (D : G.rowVolume R c) (hs : 0 < s) (j : s ≤ R)
    {S : Finset X} (hp : (↑S : Set X).Pairwise (fun a b => s ≤ dist a b))
    (i : ∀ a ∈ S, x ∈ ball a s) : (S.card:ℝ) ≤ c^3 := by
  have dis : (↑S : Set X).PairwiseDisjoint (fun a => ball a (s/2)) :=
    fun a ha b hb hab => ball_disjoint_ball (by linarith [hp ha hb hab])
  have e : (⋃ a ∈ S, ball a (s/2)) ⊆ ball x (2*s) := by
    intro y hy
    obtain ⟨a,ha,hya⟩ := mem_iUnion₂.mp hy
    rw [mem_ball] at hya ⊢
    linarith [mem_ball.mp (i a ha),dist_triangle_right y x a]
  have z : ∑ a ∈ S, G.V a (s/2) ≤ c*G.V x s := by
    refine le_trans ?_ (G.volume_double hc D hs j x)
    unfold V
    change ∑ a ∈ S, G.μ.real (ball a (s/2)) ≤ _
    rw [← measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
      (fun a _ => (G.measure_ball_lt_top a _).ne)]
    exact measureReal_mono e (G.measure_ball_lt_top _ _).ne
  have w (a : X) (ha : a ∈ S) : G.V x s ≤ c^2 * G.V a (s/2) := by
    have l := G.volume_double hc D (half_pos hs) (by linarith) a
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at l
    rw [sq,mul_assoc]
    refine le_trans (b:=G.V a (2*s)) ?_ ((G.volume_double hc D hs j a).trans
      (mul_le_mul_of_nonneg_left l (by linarith)))
    apply ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
    apply measure_mono
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y x a,mem_ball.mp (i a ha)]
  have l := Finset.sum_le_sum w
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at l
  exact le_of_mul_le_mul_right (l.trans ((mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans_eq
    (by ring))) (G.V_pos x hs)

theorem net_integral (hc : 1 ≤ c) (D : G.rowVolume R c) (hs : 0 < s) (j : s ≤ R)
    {S : Finset X} (hp : (↑S : Set X).Pairwise (fun a b => s ≤ dist a b))
    {f : X → ℝ} (i : Integrable f G.μ) (n : ∀ᵐ y ∂G.μ, 0 ≤ f y) :
    (∑ a ∈ S, ∫ y in ball a s, f y ∂G.μ) ≤ c^3 * ∫ y, f y ∂G.μ := by
  classical
  simp_rw [← integral_indicator measurableSet_ball]
  rw [← integral_finsetSum _ (fun a _ => i.indicator measurableSet_ball),← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun a _ => i.indicator measurableSet_ball))
    (i.const_mul _)
  filter_upwards [n] with y hy
  let T := S.filter fun a => y ∈ ball a s
  have p := G.packing hc D hs j (x:=y) (S:=T)
    (hp.mono (by intro a ha;exact (Finset.mem_filter.mp ha).1))
    (fun a ha => (Finset.mem_filter.mp ha).2)
  change ∑ a ∈ S, (ball a s).indicator f y ≤ _
  simp only [Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right p hy

theorem net_cover_integral {S : Finset X} (j : ∀ y ∈ ball o r, ∃ a ∈ S, y ∈ ball a s)
    {f : X → ℝ} (i : Integrable f G.μ) (n : ∀ᵐ y ∂G.μ, 0 ≤ f y) :
    (∫ y in ball o r, f y ∂G.μ) ≤ ∑ a ∈ S, ∫ y in ball a s, f y ∂G.μ := by
  simp_rw [← integral_indicator measurableSet_ball]
  rw [← integral_finsetSum _ (fun a _ => i.indicator measurableSet_ball)]
  apply integral_mono_ae (i.indicator measurableSet_ball)
    (integrable_finsetSum _ (fun a _ => i.indicator measurableSet_ball))
  filter_upwards [n] with y hy
  have b (a : X) (_ : a ∈ S) : 0 ≤ (ball a s).indicator f y :=
    by by_cases h : y ∈ ball a s <;> simp [h,hy]
  by_cases h : y ∈ ball o r
  · obtain ⟨a,ha,l⟩ := j y h
    rw [indicator_of_mem h]
    exact le_trans (le_of_eq (indicator_of_mem l f).symm) (Finset.single_le_sum b ha)
  rw [indicator_of_notMem h]
  exact Finset.sum_nonneg b


end BallData
end
end LiYau.FormData.IsDirichlet
