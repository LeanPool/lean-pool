/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Test

/-! # The real L² pairing and formal adjoints on a compact support -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure E} [ν.IsAddHaarMeasure]

/-- The divergence of a smooth vector field, packaged as a smooth coefficient. -/
def divergence (V : VF E) : Coeff E :=
  ⟨VectorForm.divE V.val,contDiff_iff_contDiffAt.mpr fun _ =>
    VectorForm.divE_smooth V.property.contDiffAt⟩

variable (ν) in
/-- The L² integral pairing of test functions against the reference measure. -/
def dot : D →ₗ[ℝ] D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∫ x, f x * g x ∂ν)
    (by
      intro f g h
      simp only [add_apply, add_mul]
      exact integral_add
        ((f.continuous.mul h.continuous).integrable_of_hasCompactSupport
           f.hasCompactSupport.mul_right)
        ((g.continuous.mul h.continuous).integrable_of_hasCompactSupport
           g.hasCompactSupport.mul_right))
    (by intro a f g; simp [mul_assoc,integral_const_mul])
    (by
      intro f g h
      simp only [add_apply, mul_add]
      exact integral_add
        ((f.continuous.mul g.continuous).integrable_of_hasCompactSupport
           f.hasCompactSupport.mul_right)
        ((f.continuous.mul h.continuous).integrable_of_hasCompactSupport
           f.hasCompactSupport.mul_right))
    (by intro a f g; simp [mul_left_comm _ a,integral_const_mul])

variable (ν) in
/-- The L² seminorm induced by the integral pairing. -/
def size (f : D) : ℝ := √(dot ν f f)

omit [FiniteDimensional ℝ E] in
theorem dot_eq (f g : D) : dot ν f g = ∫ x, f x * g x ∂ν := rfl
omit [FiniteDimensional ℝ E] in
theorem symm (f g : D) : dot ν f g = dot ν g f := by simp only [dot_eq,mul_comm]
omit [FiniteDimensional ℝ E] in
theorem positive (f : D) : 0 ≤ dot ν f f := integral_nonneg fun _ => mul_self_nonneg _
omit [FiniteDimensional ℝ E] in
theorem size_sq (f : D) : size ν f ^ 2 = dot ν f f := Real.sq_sqrt (positive _)
omit [FiniteDimensional ℝ E] in
theorem size_pos (f : D) : 0 ≤ size ν f := Real.sqrt_nonneg _

theorem parts (V : VF E) (f g : D) :
    dot ν (diff V f) g = - dot ν f (diff V g) - dot ν f (mul (divergence V) g) := by
  have t := VectorForm.divE_integral (Y := V.val) ν (f := (f : E → ℝ) * (g : E → ℝ))
    f.hasCompactSupport.mul_right (f.contDiff.mul g.contDiff) (fun _ _ => V.property.contDiffAt)
  have a : ∀ x, fderiv ℝ ((f : E → ℝ) * (g : E → ℝ)) x (V.val x) =
      diff V f x * g x + f x * diff V g x := by
    intro x
    rw [fderiv_mul (f.contDiff.differentiable (by simp) x) (g.contDiff.differentiable (by simp) x)]
    simp [diff_apply,add_comm,mul_comm]
  simp_rw [a] at t
  rw [integral_add (((diff V f).continuous.fun_mul g.continuous).integrable_of_hasCompactSupport
    g.hasCompactSupport.mul_left)
    ((f.continuous.fun_mul (diff V g).continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right)] at t
  simp only [dot_eq,mul_apply,divergence, mul_left_comm (f _) (VectorForm.divE _ _)]
  simp only [Pi.mul_apply] at t
  linarith


omit [FiniteDimensional ℝ E]

theorem schwarz (f g : D) : |dot ν f g| ≤ size ν f * size ν g := by
  have b (x y : ℝ) : 0 ≤ x^2 * dot ν f f + 2*x*y * dot ν f g + y^2 * dot ν g g := by
    have h := positive (ν := ν) (x • f + y • g)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      symm g f] at h
    linarith
  have t : dot ν f g ^ 2 ≤ dot ν f f * dot ν g g := by
    rcases (positive (ν := ν) f).eq_or_lt with l|l
    · rcases (positive (ν := ν) g).eq_or_lt with m|m
      · have d := b 1 1
        have e := b 1 (-1)
        have z : dot ν f g = 0 := by rw [← l,← m] at d e; linarith
        simp [← l,z]
      apply le_of_mul_le_mul_left _ m
      linarith [b (dot ν g g) (-dot ν f g)]
    apply le_of_mul_le_mul_left _ l
    linarith [b (-dot ν f g) (dot ν f f)]
  apply le_of_sq_le_sq _ (mul_nonneg (size_pos _) (size_pos _))
  rwa [sq_abs,mul_pow,size_sq,size_sq]

theorem size_add (f g : D) : size ν (f+g) ≤ size ν f + size ν g := by
  apply le_of_sq_le_sq _ (add_nonneg (size_pos _) (size_pos _))
  rw [size_sq,add_sq,size_sq,size_sq]
  simp only [map_add,LinearMap.add_apply,symm g f]
  linarith [(le_abs_self _).trans (schwarz (ν := ν) f g)]

theorem size_smul (t : ℝ) (f : D) : size ν (t • f) = |t| * size ν f := by
  apply (sq_eq_sq₀ (size_pos _) (mul_nonneg (abs_nonneg _) (size_pos _))).mp
  rw [size_sq,mul_pow,sq_abs,size_sq]
  simp [mul_assoc,sq]


theorem size_mul (a : Coeff E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : D, size ν (mul a f) ≤ B * size ν f := by
  obtain ⟨B,h⟩ := K.isCompact.exists_bound_of_continuousOn a.property.continuous.continuousOn
  refine ⟨|B|,abs_nonneg _,fun f => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (size_pos _))
  rw [size_sq,mul_pow,size_sq,dot_eq,dot_eq,← integral_const_mul]
  have i (g : D) : Integrable (fun x => g x * g x) ν :=
    (g.continuous.fun_mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  apply integral_mono (i _) ((i f).const_mul _)
  intro x
  simp only [mul_apply,← sq,mul_pow]
  by_cases b : x ∈ K
  · have l : |a.val x| ≤ |B| := (h x b).trans (le_abs_self B)
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs (a.val x)];gcongr) (sq_nonneg _)
  simp [f.zero_on_compl b]

theorem size_zero : size ν (0 : D) = 0 := by simp [size]

end
end LiYau.Subelliptic
