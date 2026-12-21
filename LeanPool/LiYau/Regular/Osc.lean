/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Raise

/-! # One-step contraction of the essential oscillation for bounded sources -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
namespace Regularity
variable {f g v w χ : X → ℝ} {U : Set X} {α β : ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] {K W b : ℝ} {S : Set X}
    {u z : Lp ℝ 2 μ}


include m in
theorem affine_raise (L : Raise h d R K) (hr : 0 < r) (j : r ≤ R)
    (p : 0 ≤ M) (w : 0 < W) (q : M * r ^ 2 ≤ W) (k : 1 ≤ K)
    (i : D.HasOperator u z) (l : MeasurableSet S) (s : S ⊆ ball o r)
    (v : μ.real (ball o r) / 2 ≤ μ.real S)
    (e : ∀ᵐ x ∂μ, x ∈ S → K * W ≤ α * u x + β)
    (a : ∀ᵐ x ∂μ, x ∈ ball o (2 * r) → α * u x + β ∈ Icc 0 (2 * K * W) ∧ -M ≤ α * z x) :
    ∀ᵐ x ∂μ, x ∈ ball o (r / 2) → W / 2 ≤ α * u x + β := by
  obtain ⟨f,H,E⟩ := super_of_operator h d (M:=M/W) (α:=α/W) (β:=β/W)
    i (h.intrinsic_ball_finite d m o (2*r)) measurableSet_ball
    (show 0 ≤ 2*K by positivity) (by
      filter_upwards [a] with x hx hy
      obtain ⟨⟨A,B⟩,C⟩ := hx hy
      rw [div_mul_eq_mul_div,← add_div,div_mul_eq_mul_div,← neg_div]
      exact ⟨⟨div_nonneg A w.le,(div_le_iff₀ w).mpr B⟩,div_le_div_of_nonneg_right C w.le⟩)
  have q₀ : M/W*r^2 ≤ 1 := by rw [div_mul_eq_mul_div,div_le_one w]; exact q
  have B : ball o r ⊆ ball o (2*r) := ball_subset_ball (by linarith)
  have t := L hr j (by positivity) q₀ H l s v (by
    filter_upwards [e,E] with x hx hy hz
    rw [hy (B (s hz)),div_mul_eq_mul_div,← add_div,le_div_iff₀ w]
    exact hx hz)
  filter_upwards [E,t] with x hx hy hz
  have U := hy hz
  rw [hx (B (ball_subset_ball (half_le_self hr.le) hz)),div_mul_eq_mul_div,← add_div,
    le_div_iff₀ w] at U
  linarith

/-- The oscillation contraction factor at each step of the scale iteration. -/
def shrink (K : ℝ) := 1-1/(4*K)

omit [MetricSpace X] [MeasurableSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] [CompleteSpace X] in
theorem shrink_bounds (k : 1 ≤ K) : 1/2 ≤ shrink K ∧ shrink K < 1 := by
  unfold shrink
  constructor
  · have : 1/(4*K) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  exact sub_lt_self _ (by positivity)

include m in
theorem contract (L : Raise h d R K) (hr : 0 < r) (j : r ≤ R)
    (p : 0 ≤ M) (w : 0 < W) (q : M * r ^ 2 ≤ W) (k : 1 ≤ K)
    (i : D.HasOperator u z)
    (a : ∀ᵐ x ∂μ, x ∈ ball o (2 * r) → u x ∈ Icc b (b + 2 * K * W) ∧ |z x| ≤ M) :
    ∃ b' : ℝ, ∀ᵐ x ∂μ, x ∈ ball o (r / 2) →
      u x ∈ Icc b' (b'+2*K*(shrink K * W)) ∧ |z x| ≤ M := by
  let S := ball o r ∩ {x | b+K * W ≤ u x}
  let T := ball o r ∩ {x | u x ≤ b+K * W}
  have e : ball o r = S ∪ T := by
    ext x
    simp only [S,T,mem_union,mem_inter_iff,mem_ofPred_eq,← and_or_left]
    simp [le_total (b+K * W) (u x)]
  have l : Measurable (fun x => u x) := (Lp.stronglyMeasurable _).measurable
  have E : 2*K*(shrink K * W) = 2*K * W-W / 2 := by
    unfold shrink
    field_simp
    ring
  have J : ball o (r / 2) ⊆ ball o (2*r) := ball_subset_ball (by linarith)
  by_cases v : μ.real (ball o r)/2 ≤ μ.real S
  · have A := affine_raise h d m (α:=1) (β:=-b) L hr j p w q k i
      (measurableSet_ball.inter (measurableSet_le measurable_const l))
      inter_subset_left v (Eventually.of_forall fun x hx => by
        linarith [show b+K * W ≤ u x from hx.2]) (by
          filter_upwards [a] with x hx hy
          obtain ⟨⟨d₁,d₂⟩,d₃⟩ := hx hy
          exact ⟨⟨by linarith,by linarith⟩,by linarith [(abs_le.mp d₃).1]⟩)
    refine ⟨b+W / 2,?_⟩
    filter_upwards [a,A] with x hx hy hz
    obtain ⟨⟨_,d₂⟩,d₃⟩ := hx (J hz)
    exact ⟨⟨by linarith [hy hz],by rw [E];linarith⟩,d₃⟩
  have v' : μ.real (ball o r)/2 ≤ μ.real T := by
    have H := measureReal_union_le (μ:=μ) S T
    rw [← e] at H
    linarith
  have A := affine_raise h d m (α:=-1) (β:=b+2*K * W) L hr j p w q k i
    (measurableSet_ball.inter (measurableSet_le l measurable_const))
    inter_subset_left v' (Eventually.of_forall fun x hx => by
      linarith [show u x ≤ b+K * W from hx.2]) (by
        filter_upwards [a] with x hx hy
        obtain ⟨⟨d₁,d₂⟩,d₃⟩ := hx hy
        exact ⟨⟨by linarith,by linarith⟩,by linarith [(abs_le.mp d₃).2]⟩)
  refine ⟨b,?_⟩
  filter_upwards [a,A] with x hx hy hz
  obtain ⟨⟨d₁,_⟩,d₃⟩ := hx (J hz)
  exact ⟨⟨d₁,by rw [E];linarith [hy hz]⟩,d₃⟩

end Regularity
end
end LiYau.FormData.IsDirichlet
