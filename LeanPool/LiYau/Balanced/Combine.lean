/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Product

/-! # Combining subgroup and normal covering bounds with conjugation control -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau.Balanced
noncomputable section
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

variable [IsIsometricSMul X X] {δ ε : ℝ} {S U : Set X} {Z : Subgroup X}

omit [IsTopologicalGroup X] in
theorem transfer (h : BallIntersection X) (p : 0 < δ)
    (k : ∀ x : X, dist x 1 < δ → ∀ g ∈ Z, dist (g*x*g⁻¹) 1 < 1)
    {x y g : X} (j : g ∈ Z) : dist (x*g) (y*g) ≤ dist x y / δ + 1 := by
  let n := ⌊dist x y / δ⌋₊
  have b : dist (x⁻¹*y) 1 < ((n:ℝ)+1)*δ := by
    rw [← dist_mul_left x,mul_inv_cancel_left,mul_one,dist_comm,← div_lt_iff₀ p]
    exact Nat.lt_floor_add_one _
  have l := long_conjugate h p k b (Z.inv_mem j)
  rw [← dist_mul_left (x*g),mul_one,show x*g*(g⁻¹*(x⁻¹*y)*(g⁻¹)⁻¹) = y*g by group,dist_comm] at l
  exact l.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)

omit [IsTopologicalGroup X] in
theorem combine (h : BallIntersection X) (p : 0 < δ) (k : Small S Z U δ) (a : Cover S)
    (b : Net Z U) (d : 0 < ε)
    (g : ∀ x : X, dist x 1 < ε → ∀ y ∈ Z, dist (y*x*y⁻¹) 1 < 1) :
    ∃ B : ℕ, ∀ᶠ R : ℝ in atTop, ∃ T : Finset X, T.card ≤ B ∧
      ball 1 (2*R) ⊆ ⋃ x ∈ T, ball x R := by
  obtain ⟨F,u⟩ := b (δ/12) (by positivity)
  obtain ⟨M,v⟩ := a (δ*ε/12) (by positivity)
  classical
  refine ⟨M*F.card,?_⟩
  have e : Tendsto (fun R : ℝ => ⌊2*R/δ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_div_const p)
  filter_upwards [eventually_gt_atTop (2:ℝ),eventually_gt_atTop δ,e.eventually v] with R r q l
  let n := ⌊2*R/δ⌋₊
  obtain ⟨T,m,f⟩ := l
  let φ := fun z : X × X => z.1 * z.2^(n+1)
  refine ⟨(T ×ˢ F).image φ, Finset.card_image_le.trans (by
    rw [Finset.card_product];exact Nat.mul_le_mul_right _ m),fun x hx => ?_⟩
  have j : dist x 1 < ((n:ℝ)+1)*δ :=
    (mem_ball.mp hx).trans ((div_lt_iff₀ p).mp (Nat.lt_floor_add_one _))
  obtain ⟨l,w,i,t,o,z,y⟩ := separate_product h p k j
  obtain ⟨s,a₁,b₁⟩ := f l i o
  obtain ⟨v,a₂,b₂⟩ := u n w t z
  have a₃ := transfer h d g (x:=l.prod) (y:=s) (Z.list_prod_mem fun _ i => (z _ i).1)
  refine mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem φ
    (show (s,v) ∈ T ×ˢ F from Finset.mem_product.mpr ⟨a₁,a₂⟩),?_⟩
  rw [mem_ball,y]
  apply lt_of_le_of_lt (dist_triangle _ (s*w.prod) _)
  unfold φ
  rw [dist_mul_left]
  refine lt_of_le_of_lt (add_le_add (a₃.trans
    (add_le_add (div_le_div_of_nonneg_right b₁ d.le) le_rfl)) b₂) ?_
  have t₀ : (n:ℝ)*δ ≤ 2*R := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  change ((n:ℝ)+1)*(δ*ε/12)/ε + 1 + ((n:ℝ)+1)*(δ/12) < R
  rw [show ((n:ℝ)+1)*(δ*ε/12)/ε = ((n:ℝ)+1)*δ/12 by field_simp]
  nlinarith

open MeasureTheory FormData.IsDirichlet.Kernel

theorem product_volume [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsHaarMeasure]
    (h : BallIntersection X) (p : 0 < δ) (k : Small S Z U δ) (a : Cover S)
    (b : Net Z U) (d : 0 < ε)
    (g : ∀ x : X, dist x 1 < ε → ∀ y ∈ Z, dist (y*x*y⁻¹) 1 < 1) :
    ∃ B : ℝ, ∀ᶠ R : ℝ in atTop, μ (ball (1:X) (2*R)) ≤ ENNReal.ofReal B * μ (ball 1 R) := by
  obtain ⟨B,e⟩ := combine h p k a b d g
  refine ⟨B,?_⟩
  filter_upwards [e] with R j
  obtain ⟨T,m,v⟩ := j
  refine (measure_mono v).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [group_ball μ,Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_natCast]
  exact mul_le_mul_left (by exact_mod_cast m) _

end
end LiYau.Balanced
