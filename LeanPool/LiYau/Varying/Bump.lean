/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Parabolic
public import LeanPool.LiYau.Varying.Evolution

/-! # A uniform diagonal bound for small times -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}
local notation "D" => ℝ × X

local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure] {x : X} {U B : Set X} {r a t : ℝ}
  {p : P → ℝ → X → X → ℝ}
local notation "Λ" => Measure.prod (volume : Measure ℝ) ν

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Fintype ι] in
theorem horizontal_smooth (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))
    {f : P → X → ℝ} (g : ContDiff ℝ ∞ f.uncurry) (i : ι) :
    ContDiff ℝ ∞ (fun z : P × X => VectorForm.horizontal (Y z.1 i) (f z.1) z.2) := by
  simp only [VectorForm.horizontal,mvfderiv_eq_fderiv]
  exact (partial_space g).clm_apply (c i)

variable (k : IsCompact A) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))
include k c

omit [MeasurableSpace X] [BorelSpace X] in
theorem uniform_laplace {f : X → ℝ} (g : CMDiff ∞ f) (s : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ l ∈ A, ∀ y, ‖laplace (Y l) (euclideanCorrection (Y l)) f y‖ ≤ C := by
  have t (i : ι) := horizontal_smooth c (f:=fun _ => f) (g.contDiff.comp contDiff_snd) i
  have h : ContDiff ℝ ∞ (fun z : P × X =>
      laplace (Y z.1) (euclideanCorrection (Y z.1)) f z.2) := by
    unfold laplace
    exact ContDiff.sum fun i _ =>
      (horizontal_smooth c (f:=fun l => VectorForm.horizontal (Y l i) f) (t i) i).sub
        ((correction_smooth c i).mul (t i))
  obtain ⟨C,j⟩ := (k.prod s.isCompact).exists_bound_of_continuousOn h.continuous.continuousOn
  refine ⟨max C 1,by positivity,fun l hl y => ?_⟩
  by_cases a : y ∈ tsupport f
  · exact (j (l,y) ⟨hl,a⟩).trans (le_max_left _ _)
  rw [laplace_off _ _ a,norm_zero]
  positivity

theorem uniform_diagonal (e : ∀ l ∈ A, Evolution ν (Y l) (p l)) (x : X) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∀ l ∈ A, ∀ s ∈ Ioc 0 r, 4*d ≤ p l s x x := by
  obtain ⟨f,g,s,_,_,a⟩ := VectorForm.bump J (isCompact_singleton (x:=x))
    isOpen_univ (subset_univ _)
  obtain ⟨C,j,m⟩ := uniform_laplace k c g s
  let v := g.continuous.memLp_of_hasCompactSupport (μ:=ν) (p:=2) s
  let H := ‖v.toLp f‖^2 + 1
  have h : 0 < H := by unfold H; positivity
  refine ⟨(1/16)/H,C⁻¹,by positivity,by positivity,fun l hl t ht => ?_⟩
  have z := (e l hl).test f g s C (m l hl) x (a x rfl).self_of_nhds (t/2) (half_pos ht.1)
    (by nlinarith [(le_inv_mul_iff₀ j).mp (by simpa using ht.2 : t ≤ C⁻¹ * 1)])
  rw [add_halves] at z
  rw [← mul_div_assoc,div_le_iff₀ h,mul_comm (p l t x x)]
  change 1/4 ≤ H * p l t x x at z
  linarith

end
end LiYau.Varying
