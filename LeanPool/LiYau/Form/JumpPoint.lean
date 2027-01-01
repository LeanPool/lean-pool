/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartDuhamel

/-! # The jump integral and its ambient upper bound at one starting point -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o)
variable [SigmaFinite μ] [μ.IsOpenPosMeasure]
  {w z : Lp ℝ 2 μ}

omit [SigmaFinite μ] [μ.IsOpenPosMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [MetricSpace X] in
theorem jump_integral {P : X → ℝ} (m : MemLp P 2 μ) (i : Integrable P μ)
    (e : ⇑u =ᵐ[μ] f) (j : ⇑w =ᵐ[μ] fun x => f x ^ 2) (c : ℝ) :
    Integrable (fun y => P y * (c-f y)^2) μ ∧
      (∫ y, P y * (c-f y)^2 ∂μ) = (∫ y, P y * w y ∂μ) -
        2*c*(∫ y, P y * u y ∂μ) + c^2*(∫ y, P y ∂μ) := by
  have a := m.integrable_mul (Lp.memLp u)
  have b := m.integrable_mul (Lp.memLp w)
  have r : (fun y => P y * (c-f y)^2) =ᵐ[μ]
      fun y => P y * w y - 2*c*(P y * u y) + c^2*P y := by
    filter_upwards [e,j] with y he hj
    rw [he,hj]
    ring
  refine ⟨((b.sub (a.const_mul (2*c))).add (i.const_mul (c^2))).congr r.symm,?_⟩
  rw [integral_congr_ae r]
  erw [integral_add (b.sub (a.const_mul (2*c))) (i.const_mul (c^2)),
    integral_sub b (a.const_mul (2*c)),integral_const_mul,integral_const_mul]
  rfl

theorem jump_compare (ht : 0 < t) (e : ⇑u =ᵐ[μ] f)
    (j : ⇑w =ᵐ[μ] fun x => f x ^ 2) (x : X) (c : ℝ) :
    (∫ y, R.kernel t x y * (c-f y)^2 ∂μ) ≤
      (∫ y, p t x y * w y ∂μ) - 2*c*(∫ y, p t x y * u y ∂μ) + c^2 := by
  obtain ⟨a,b⟩ := jump_integral (K.mem ht x) (K.integrable ht x) e j c
  apply (integral_mono (jump_integral (R.mem ht x) (R.integrable ht x) e j c).1 a
    (fun y => mul_le_mul_of_nonneg_right (R.dominated ht x y) (sq_nonneg _))).trans
  rw [b]
  exact add_le_add_right (mul_le_of_le_one_right (sq_nonneg _) (K.mass_le_one ht x)) _

theorem jump_point (ht : 0 < t) (e : ⇑u =ᵐ[μ] f) (j : ⇑w =ᵐ[μ] fun x => f x ^ 2)
    (a : ⇑z =ᵐ[μ] U.indicator (fun _ => (1 : ℝ))) :
    ∀ᵐ x ∂μ, ∀ c : ℝ, (∫ y, R.kernel t x y * (c-f y)^2 ∂μ) =
      h.killed o t w x - 2*c*h.killed o t u x + c^2*h.killed o t z x := by
  filter_upwards [R.represents_kernel ht w,R.represents_kernel ht u,R.represents_kernel ht z]
    with x hx hy hz c
  rw [(jump_integral (R.mem ht x) (R.integrable ht x) e j c).2,hx,hy,hz]
  have r : (∫ y, R.kernel t x y * z y ∂μ) = ∫ y, R.kernel t x y ∂μ := by
    apply integral_congr_ae
    filter_upwards [a] with y he
    rw [he]
    by_cases k : y ∈ U
    · simp [k]
    rw [R.symm,R.zero _ k,zero_mul]
  rw [r]

include R in
theorem jump_nonneg (ht : 0 < t) (e : ⇑u =ᵐ[μ] f) (j : ⇑w =ᵐ[μ] fun x => f x ^ 2)
    (a : ⇑z =ᵐ[μ] U.indicator (fun _ => (1 : ℝ))) :
    ∀ᵐ x ∂μ, 0 ≤ h.killed o t w x - 2*f x*h.killed o t u x + (f x)^2*h.killed o t z x := by
  filter_upwards [R.jump_point ht e j a] with x hx
  rw [← hx]
  exact integral_nonneg fun _ => mul_nonneg (R.nonneg _ _ _) (sq_nonneg _)

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData
