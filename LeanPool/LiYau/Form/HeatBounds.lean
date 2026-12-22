/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.TheoremCFinal
public import LeanPool.LiYau.Form.Product

/-! # Heat averages of signed square-integrable data -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace LiYau.LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (G : LinkKernel X)

/-- Measurable initial data with integrable square against the kernel measure. -/
def SquareData (f : X → ℝ) : Prop := Measurable f ∧ Integrable (fun x => f x ^ 2) G.μ

/-- The integral of the initial function against the positive-time heat row. -/
noncomputable def avg (f : X → ℝ) (t : ℝ) (x : X) := ∫ y, G.p t x y * f y ∂G.μ

/-- Uniform local growth at zero measured in powers of the inverse diffusion length. -/
def Growth (o : X) (r : ℝ) (f : X → ℝ) (n : ℕ) : Prop :=
  ∃ T B : ℝ, 0 < T ∧ 0 ≤ B ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ ball o r,
    |G.avg f t x| ≤ B / (Real.sqrt t)^n

variable {G} {f g : X → ℝ}

lemma SquareData.fin (hf : G.SquareData f) : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂G.μ < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.2 (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

lemma SquareData.add (hf : G.SquareData f) (hg : G.SquareData g) :
    G.SquareData (fun x => f x + g x) := by
  have hm := hf.1.add hg.1
  refine ⟨hm,((hf.2.add hg.2).const_mul 2).mono' (hm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply]
  nlinarith [sq_nonneg (f x - g x)]

lemma SquareData.mul (hf : G.SquareData f) (hg : Measurable g)
    {C : ℝ} (hb : ∀ᵐ x ∂G.μ, |g x| ≤ C) : G.SquareData (fun x => g x * f x) := by
  have hm := hg.mul hf.1
  refine ⟨hm,(hf.2.const_mul (C^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (g x),abs_nonneg (g x)]) (sq_nonneg _)

variable [BorelSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma SquareData.int (hf : G.SquareData f) {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun y => G.p t x y * f y) G.μ := G.int_pF ht x hf.1 hf.fin

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma avg_add (hf : G.SquareData f) (hg : G.SquareData g) {t : ℝ} (ht : 0 < t) (x : X) :
    G.avg (fun y => f y + g y) t x = G.avg f t x + G.avg g t x := by
  unfold avg
  simp_rw [mul_add]
  exact integral_add (hf.int ht x) (hg.int ht x)

omit [BorelSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma SquareData.abs (hf : G.SquareData f) : G.SquareData (fun y => |f y|) :=
  ⟨hf.1.abs,by simpa only [sq_abs] using hf.2⟩

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma SquareData.cont (hf : G.SquareData f) :
    ContinuousOn (fun q : ℝ × X => G.avg f q.1 q.2) (Ioi 0 ×ˢ univ) := by
  have aux {h : X → ℝ} (hh : G.SquareData h) :
      ContinuousOn (fun q : ℝ × X => G.avg (fun y => |h y|) q.1 q.2) (Ioi 0 ×ˢ univ) := by
    obtain ⟨_,hs⟩ := G.heat_sol h hh.1 hh.fin (Ioi 0 ×ˢ univ) (fun _ h => h.1)
    exact (G.S.sol_cont hs).1
  refine ((aux (hf.add hf.abs)).sub (aux hf)).congr ?_
  intro q hq
  have he : (fun y => |f y + (|f y|)|) = fun y => f y + |f y| :=
    funext fun y => abs_of_nonneg (by linarith [neg_le_abs (f y)])
  change G.avg f q.1 q.2 = G.avg (fun y => |f y + (|f y|)|) q.1 q.2 - G.avg (fun y => |f y|) q.1 q.2
  rw [he,avg_add hf hf.abs (show 0 < q.1 from hq.1),add_sub_cancel_right]

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma SquareData.space (hf : G.SquareData f) {t : ℝ} (ht : 0 < t) : Continuous (G.avg f t) :=
  hf.cont.comp_continuous ((continuous_const (y := t)).prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

omit [SecondCountableTopology X] [GeodesicSpace X] in
lemma SquareData.bound (hf : G.SquareData f) {t : ℝ} (ht : 0 < t) (o : X) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ ball o r, |G.avg f t x| ≤ B := by
  obtain ⟨B,hB⟩ :=
    (isCompact_closedBall o r).exists_bound_of_continuousOn (hf.space ht).continuousOn
  exact ⟨|B|,abs_nonneg _,fun x hx => (hB x (ball_subset_closedBall hx)).trans (le_abs_self _)⟩

lemma SquareData.growth (hf : G.SquareData f) {A Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hLY : G.LY A Λ δ) {N : ℕ} (hN : A / δ ≤ N) (o : X) (r : ℝ) :
    G.Growth o r f (2*N) := by
  obtain ⟨B,hB,hb⟩ := hf.abs.bound one_pos o r
  refine ⟨1/2,B * Real.exp (Λ/δ),by norm_num,by positivity,?_⟩
  intro t ht x hx
  have ht0 := ht.1
  have ht1 : t < 1 := by linarith [ht.2]
  have hpow : (1/t)^(A/δ) ≤ 1/(Real.sqrt t)^(2*N) := by
    rw [pow_mul,Real.sq_sqrt ht0.le,← one_div_pow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div ht0).mpr ht1.le) hN
  let L := 1/(Real.sqrt t)^(2*N) * Real.exp (Λ/δ)
  have hp (y : X) : G.p t x y ≤ G.p 1 x y * L := by
    have hh := G.toHeatKernelSpace.kernel_harnack_of_LY hδ hLY ht0 ht1 x x y
    rw [dist_self,show (0:ℝ)^2=0 by norm_num,mul_zero,zero_div,add_zero,mul_assoc] at hh
    have hex : Real.exp (Λ*(1-t)/δ) ≤ Real.exp (Λ/δ) := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by nlinarith) hδ.le)
    exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpow hex
      (Real.exp_pos _).le (by positivity)) (G.pos _ one_pos _ _).le)
  calc
    _ ≤ ∫ y, (G.p 1 x y * |f y|) * L ∂G.μ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((hf.abs.int one_pos x).mul_const L)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (G.pos _ ht0 _ _),mul_right_comm _ _ L]
      exact mul_le_mul_of_nonneg_right (hp y) (abs_nonneg _)
    _ ≤ B * L := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb x hx)) (by unfold L; positivity)
    _ = _ := by unfold L; ring

end LiYau.LinkKernel
