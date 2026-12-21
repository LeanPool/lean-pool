/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatGain

/-! # Iterated local Poisson equations with bounded heat averages of the errors -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Interval

namespace LiYau.LinkKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
  {G : LinkKernel X} {o : X} {r : ℝ} {n : ℕ} {f g : X → ℝ}

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
lemma Growth.add_bounded (h : G.Growth o r f n) (h' : G.Growth o r g 0)
    (hf : G.SquareData f) (hg : G.SquareData g) :
    G.Growth o r (fun x => f x + g x) n := by
  obtain ⟨T,B,hT,hB,hb⟩ := h
  obtain ⟨S,C,hS,hC,hc⟩ := h'
  refine ⟨min T S,B+C*(Real.sqrt T)^n,lt_min hT hS,by positivity,?_⟩
  intro t ht x hx
  obtain ⟨ht0,htT,htS⟩ := And.intro ht.1 (le_min_iff.mp ht.2)
  have he := hc t ⟨ht0,htS⟩ x hx
  rw [pow_zero,div_one] at he
  rw [avg_add hf hg ht0,add_div]
  exact (abs_add_le _ _).trans (add_le_add (hb t ⟨ht0,htT⟩ x hx)
    (he.trans ((le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt htT) _) hC))))

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- For each further integration one more weak Laplacian is used. -/
theorem iterate_growth {u e : ℕ → X → ℝ} (hu : ∀ k, G.SquareData (u k))
    (he : ∀ k, G.SquareData (e k)) (herr : ∀ k, G.Growth o r (e k) 0)
    (hl : ∀ k, G.LDom (u k) (fun x => u (k + 1) x + e k x))
    (h : ∀ k, G.Growth o r (u k) n) : ∀ k, G.Growth o r (u k) 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    intro k
    exact ((h (k+1)).add_bounded (herr k) (hu _) (he k)).lower (hu k)
      ((hu _).add (he _)) (hl k)

omit [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- When the heat averages of the generator are bounded, the semigroup
identity gives local uniform approximation modulo null sets. -/
lemma Growth.oscillation (h : G.Growth o r g 0) (hf : G.SquareData f)
    (hl : G.LDom f g) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ o ∈ V ∧ V ⊆ ball o r ∧
      ∃ a b : ℝ, b-a < ε ∧ ∀ᵐ y ∂G.μ, y ∈ V → f y ∈ Icc a b := by
  obtain ⟨T,B,hT,hB,hb⟩ := h
  let t := min T (ε/8/(B+1))
  have ht : 0 < t := by unfold t; positivity
  have htT : t ≤ T := min_le_left _ _
  have hbt : B*t ≤ ε/8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < B+1)).mp
      (show t ≤ ε/8/(B+1) from min_le_right _ _)
    nlinarith
  let V := ball o r ∩ G.avg f t ⁻¹' ball (G.avg f t o) (ε/8)
  refine ⟨V,isOpen_ball.inter (isOpen_ball.preimage (hf.space ht)),
    ⟨mem_ball_self hr,mem_ball_self (x :=
      G.avg f t o) (show 0 < ε/8 by positivity)⟩,inter_subset_left,
    G.avg f t o - ε/4,G.avg f t o + ε/4,by linarith,?_⟩
  filter_upwards [G.ftc f g hl t ht] with x hx hxv
  have hi : |∫ s in (0:ℝ)..t, G.avg g s x| ≤ ε/8 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
    · rw [uIoc_of_le ht.le]
      intro s hs
      simpa using hb s ⟨hs.1,hs.2.trans htT⟩ x hxv.1
    rwa [sub_zero,abs_of_pos ht]
  have hv : dist (G.avg f t x) (G.avg f t o) < ε/8 := hxv.2
  rw [Real.dist_eq,abs_lt] at hv
  rw [abs_le] at hi
  change f x = G.avg f t x - ∫ s in (0:ℝ)..t, G.avg g s x at hx
  constructor <;> linarith

end LiYau.LinkKernel
