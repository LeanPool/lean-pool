/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardSquaredEquations
public import LeanPool.SchrodingerPoissonConvergence.ChoquardRadialDecayRates

/-! # Exterior weighted estimates through fourth order in squared radius -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace ExteriorBound

theorem sqrt_comp {f : ℝ → ℝ} {n : ℕ} (h : ExteriorBound f (2 * n)) :
    ExteriorBound (fun s => f (Real.sqrt s)) n := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h, eventually_ge_atTop (0 : ℝ)]
    with s hs hs₀
  simpa only [pow_mul, Real.sq_sqrt hs₀] using hs

theorem constant_profile (x : ℝ) : ExteriorBound (fun _ => x) 0 :=
  ⟨|x|, abs_nonneg _, Eventually.of_forall (by simp)⟩

/-- Solve the weighted coefficient of the highest derivative in the
    differentiated radial equation. -/
theorem of_euler_equation {G H F : ℝ → ℝ} {n : ℕ} (c : ℝ)
    (hH : ExteriorBound H n) (hF : ExteriorBound F n)
    (h : ∀ s > 0, 4 * s * G s + c * H s = F s) :
    ExteriorBound G (n + 1) := by
  have hR := ((hF.sub (hH.const_mul c)).div_pow 1).const_mul (1 / 4)
  apply hR.congr
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hs₀ := zero_lt_one.trans_le hs
  simp only [pow_one]
  have he := h s hs₀
  field_simp [hs₀.ne']
  linarith only [he]

end ExteriorBound

private theorem derivative_of_radial_euler (G F : ℝ → ℝ) (c : ℝ) (s : ℝ) (hs : 0 < s)
    (hG : HasDerivAt G (deriv G s) s) (hG' : HasDerivAt (deriv G) (deriv (deriv G) s) s)
    (hEq : ∀ z > 0, 4 * z * deriv G z + c * G z = F z) :
    4 * s * deriv (deriv G) s + (4 + c) * deriv G s = deriv F s := by
  have h := (((hasDerivAt_id s).const_mul 4).mul hG').add (hG.const_mul c)
  have hEvent : (fun z => 4 * z * deriv G z + c * G z) =ᶠ[𝓝 s] F := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact hEq r hr
  have hDeriv : HasDerivAt F (4 * s * deriv (deriv G) s + (4 + c) * deriv G s) s := by
    apply (h.congr_deriv ?_).congr_of_eventuallyEq hEvent.symm
    simp only [id_eq, mul_one]
    ring
  exact hDeriv.deriv.symm

private theorem squared_comp_derivative {U F : ℝ → ℝ}
    (hU : ∀ s > 0, U s = F (Real.sqrt s))
    (hF : ∀ r > 0, DifferentiableAt ℝ F r) (s : ℝ) (hs : 0 < s) :
    deriv U s = deriv F (Real.sqrt s) / (2 * Real.sqrt s) := by
  have he : U =ᶠ[𝓝 s] (F ∘ Real.sqrt) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact hU t ht
  have h := (hF _ (Real.sqrt_pos.2 hs)).hasDerivAt.comp s ((hasDerivAt_id s).sqrt hs.ne')
  rw [he.deriv_eq, h.deriv, mul_one_div, id_eq]

private theorem squared_first_of_radial {U F : ℝ → ℝ} {n : ℕ}
    (hU : ∀ s > 0, U s = F (Real.sqrt s))
    (hF : ∀ r > 0, DifferentiableAt ℝ F r) (hRate : ExteriorBound (deriv F) (2 * n)) :
    ExteriorBound (deriv U) n := by
  obtain ⟨C, hC, hBound⟩ := ExteriorBound.sqrt_comp hRate
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBound, eventually_ge_atTop (1 : ℝ)] with s h hs
  have hs₀ := zero_lt_one.trans_le hs
  have hr : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  rw [squared_comp_derivative hU hF s hs₀, abs_div,
    abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hs₀))]
  exact (mul_le_mul_of_nonneg_right
    (div_le_self (abs_nonneg _) (by linarith only [hr])) (pow_nonneg hs₀.le _)).trans h

private theorem squared_first_coulomb {U F : ℝ → ℝ}
    (hU : ∀ s > 0, U s = F (Real.sqrt s))
    (hF : ∀ r > 0, DifferentiableAt ℝ F r) (hRate : ExteriorBound (deriv F) 2) :
    ∃ C ≥ 0, ∀ᶠ s in atTop, |deriv U s| * (Real.sqrt s) ^ 3 ≤ C := by
  obtain ⟨C, hC, h⟩ := hRate
  refine ⟨C, hC, ?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h, eventually_ge_atTop (1 : ℝ)]
    with s h hs
  have hr := Real.sqrt_pos.2 (zero_lt_one.trans_le hs)
  rw [squared_comp_derivative hU hF s (zero_lt_one.trans_le hs), abs_div,
    abs_of_pos (mul_pos (by norm_num) hr)]
  calc
    _ = (|deriv F (Real.sqrt s)| * (Real.sqrt s) ^ 2) / 2 := by
      field_simp [hr.ne']
    _ ≤ C := (div_le_self (by positivity) (by norm_num)).trans h

/-- The same global shot has weighted squared-radius jets through fourth
    order. The stronger first potential estimate keeps its exact Coulomb
    gradient rate under conversion to Cartesian derivatives. -/
theorem choquard_squared_weighted_derivatives (a M t₀ : ℝ) (ha₀ : 0 < a)
    (hM : 1 ≤ M) (haM : |a| ≤ M) (h₀ : (2 * (2 * M ^ 2) ^ 2) * (Real.exp t₀) ^ 2 < 1)
    (hGlobal : ∀ t : ℝ, choquardShotDecreasing a t₀ t) :
    let U := fun s => (choquardSquaredPath a t₀ s).1
    let W := fun s => (choquardSquaredPath a t₀ s).2
    (∀ n : ℕ, ExteriorBound U n ∧ ExteriorBound (deriv U) n ∧
      ExteriorBound (deriv (deriv U)) n ∧ ExteriorBound (deriv (deriv (deriv U))) n ∧
      ExteriorBound (deriv (deriv (deriv (deriv U)))) n) ∧
    ExteriorBound W 0 ∧ ExteriorBound (deriv W) 1 ∧
      ExteriorBound (deriv (deriv W)) 2 ∧ ExteriorBound (deriv (deriv (deriv W))) 3 ∧
      ExteriorBound (deriv (deriv (deriv (deriv W)))) 4 ∧
      (∃ C ≥ 0, ∀ᶠ s in atTop, |deriv W s| * (Real.sqrt s) ^ 3 ≤ C) := by
  intro U W
  let f := choquardRadialPath a t₀
  let u := fun r => (f r).1
  let w := fun r => (f r).2.1
  let Uh := deriv U
  let Wh := deriv W
  let U₁ := deriv Uh
  let W₁ := deriv Wh
  let U₂ := deriv U₁
  let W₂ := deriv W₁
  let U₃ := deriv U₂
  let W₃ := deriv W₂
  obtain ⟨L, hL, hAB, hWB, hWd⟩ :=
    choquard_first_weighted_radial_derivatives a M t₀ ha₀ hM haM h₀ hGlobal
  have hUeq (s : ℝ) (hs : 0 < s) : U s = u (Real.sqrt s) := by
    simp only [U, u, f, choquardSquaredPath, ite_eq_right hs.not_gt]
  have hWeq (s : ℝ) (hs : 0 < s) : W s = w (Real.sqrt s) := by
    simp only [W, w, f, choquardSquaredPath, ite_eq_right hs.not_gt]
  have H (R : ℝ) := choquard_maximal_radial_segment a M t₀ R hM haM h₀ (hGlobal (Real.log R)).1
  have huDiff (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ u r :=
    ((H (r + 1)).uRate r ⟨hr, by linarith⟩).differentiableAt
  have hwDiff (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ w r :=
    ((H (r + 1)).wRate r ⟨hr, by linarith⟩).differentiableAt
  have hU (n : ℕ) : ExteriorBound U n := (ExteriorBound.sqrt_comp (hAB (2 * n)).1).congr
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr; exact (hUeq r
      (zero_lt_one.trans_le hr)).symm)
  have hUh (n : ℕ) : ExteriorBound Uh n :=
    squared_first_of_radial hUeq huDiff ((hAB (2 * n)).2)
  have hwBound : ExteriorBound w 0 := by
    apply (ExteriorBound.constant_profile L).sub (hWB.weaken (by decide : 0 ≤ 1)) |>.congr
    exact Eventually.of_forall (fun r => by change L - (L - w r) = w r; ring)
  have hW : ExteriorBound W 0 := (ExteriorBound.sqrt_comp hwBound).congr
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr; exact (hWeq r
      (zero_lt_one.trans_le hr)).symm)
  have hWh : ExteriorBound Wh 1 := squared_first_of_radial hWeq hwDiff hWd
  have hWhSharp := squared_first_coulomb hWeq hwDiff hWd
  have hWm := hW.sub (ExteriorBound.constant_profile 1)
  have hE (s : ℝ) (hs : 0 < s) :
      4 * s * U₁ s + 6 * Uh s = (W s - 1) * U s ∧ 4 * s * W₁ s + 6 * Wh s = (U s) ^ 2 :=
    choquard_squared_path_equations a M t₀ hM haM h₀ hGlobal s hs.le
  have hU₁ (n : ℕ) : ExteriorBound U₁ n := by
    have hProduct : ExteriorBound (fun s => (W s - 1) * U s) n := by
      simpa only [Nat.zero_add] using hWm.mul (hU n)
    exact (ExteriorBound.of_euler_equation 6 (hUh n) hProduct
      (fun s hs => (hE s hs).1)).weaken (Nat.le_succ n)
  have hFastSquare (n : ℕ) : ExteriorBound (fun s => (U s) ^ 2) n := by
    simpa only [pow_two, Nat.add_zero] using (hU n).mul (hU 0)
  have hW₁ : ExteriorBound W₁ 2 :=
    ExteriorBound.of_euler_equation 6 hWh (hFastSquare 1) (fun s hs => (hE s hs).2)
  have hSmooth (s : ℝ) (hs : 0 < s) :=
    choquard_squared_path_smooth_on_nonnegative a M t₀ hM haM h₀ hGlobal s hs.le
  have hD (G : ℝ → ℝ) (s : ℝ) (h : ContDiffAt ℝ ∞ G s) :
      HasDerivAt G (deriv G s) s ∧ HasDerivAt (deriv G) (deriv (deriv G) s) s ∧
        HasDerivAt (deriv (deriv G)) (deriv (deriv (deriv G)) s) s := by
    have h₁ : ContDiffAt ℝ ∞ (deriv G) s := h.derivWithin (by simp)
    have h₂ : ContDiffAt ℝ ∞ (deriv (deriv G)) s := h₁.derivWithin (by simp)
    exact ⟨(h.differentiableAt (by simp)).hasDerivAt,
      (h₁.differentiableAt (by simp)).hasDerivAt, (h₂.differentiableAt (by simp)).hasDerivAt⟩
  have hE₁ (s : ℝ) (hs : 0 < s) :
      4 * s * U₂ s + 10 * U₁ s = Wh s * U s + (W s - 1) * Uh s ∧
      4 * s * W₂ s + 10 * W₁ s = 2 * U s * Uh s := by
    have hu := hD U s (hSmooth s hs).1
    have hw := hD W s (hSmooth s hs).2
    constructor
    · have hh := derivative_of_radial_euler Uh _ 6 s hs hu.2.1 hu.2.2 (fun r hr => (hE r hr).1)
      have hProd := ((hw.1.sub_const 1).mul hu.1).deriv
      change deriv (fun r => (W r - 1) * U r) s = Wh s * U s + (W s - 1) * Uh s at hProd
      rw [hProd] at hh
      norm_num at hh
      exact hh
    · have hh := derivative_of_radial_euler Wh _ 6 s hs hw.2.1 hw.2.2 (fun r hr => (hE r hr).2)
      have hProd := (hu.1.pow 2).deriv
      change deriv (fun r => (U r) ^ 2) s = _ at hProd
      rw [hProd] at hh
      norm_num at hh
      exact hh
  have hU₂ (n : ℕ) : ExteriorBound U₂ n := by
    have hF : ExteriorBound (fun s => Wh s * U s + (W s - 1) * Uh s) n := by
      simpa only [Nat.zero_add] using ((hWh.weaken (by decide : 0 ≤ 1)).mul (hU n)).add (hWm.mul
        (hUh n))
    exact (ExteriorBound.of_euler_equation 10 (hU₁ n) hF
      (fun s hs => (hE₁ s hs).1)).weaken (Nat.le_succ n)
  have hW₂ : ExteriorBound W₂ 3 := by
    have hF : ExteriorBound (fun s => 2 * U s * Uh s) 2 := by
      simpa only [← mul_assoc, Nat.add_zero] using ((hU 2).mul (hUh 0)).const_mul 2
    exact ExteriorBound.of_euler_equation 10 hW₁ hF (fun s hs => (hE₁ s hs).2)
  have hE₂ (s : ℝ) (hs : 0 < s) :
      4 * s * U₃ s + 14 * U₂ s = W₁ s * U s + 2 * Wh s * Uh s + (W s - 1) * U₁ s ∧
      4 * s * W₃ s + 14 * W₂ s = 2 * (Uh s) ^ 2 + 2 * U s * U₁ s := by
    have hu := hD U s (hSmooth s hs).1
    have hw := hD W s (hSmooth s hs).2
    have hu₃ := hD Uh s ((hSmooth s hs).1.derivWithin (by simp))
    have hw₃ := hD Wh s ((hSmooth s hs).2.derivWithin (by simp))
    constructor
    · have hh := derivative_of_radial_euler U₁ _ 10 s hs hu.2.2 hu₃.2.2 (fun r hr => (hE₁ r hr).1)
      have hProd := ((hw.2.1.mul hu.1).add ((hw.1.sub_const 1).mul hu.2.1)).deriv
      change deriv (fun r => Wh r * U r + (W r - 1) * Uh r) s = _ at hProd
      rw [hProd] at hh
      change 4 * s * U₃ s + (4 + 10) * U₂ s =
        W₁ s * U s + Wh s * Uh s + (Wh s * Uh s + (W s - 1) * U₁ s) at hh
      linarith only [hh]
    · have hh := derivative_of_radial_euler W₁ _ 10 s hs hw.2.2 hw₃.2.2 (fun r hr => (hE₁ r hr).2)
      have hProd := ((hu.1.const_mul 2).mul hu.2.1).deriv
      change deriv (fun r => 2 * U r * Uh r) s = _ at hProd
      rw [hProd] at hh
      change 4 * s * W₃ s + (4 + 10) * W₂ s = 2 * Uh s * Uh s + (2 * U s) * U₁ s at hh
      nlinarith only [hh]
  have hU₃ (n : ℕ) : ExteriorBound U₃ n := by
    have hF := (((hW₁.weaken (by decide : 0 ≤ 2)).mul (hU n)).add
      (((hWh.weaken (by decide : 0 ≤ 1)).mul (hUh n)).const_mul 2)).add (hWm.mul (hU₁ n))
    have hF' : ExteriorBound (fun s => W₁ s * U s + 2 * Wh s * Uh s + (W s - 1) * U₁ s) n := by
      simpa only [← mul_assoc, Nat.zero_add] using hF
    exact (ExteriorBound.of_euler_equation 14 (hU₂ n) hF'
      (fun s hs => (hE₂ s hs).1)).weaken (Nat.le_succ n)
  have hW₃ : ExteriorBound W₃ 4 := by
    have hF : ExteriorBound (fun s => 2 * (Uh s) ^ 2 + 2 * U s * U₁ s) 3 := by
      simpa only [pow_two, ← mul_assoc, Nat.add_zero] using
        (((hUh 3).mul (hUh 0)).const_mul 2).add (((hU 3).mul (hU₁ 0)).const_mul 2)
    exact ExteriorBound.of_euler_equation 14 hW₂ hF (fun s hs => (hE₂ s hs).2)
  exact ⟨fun n => ⟨hU n, hUh n, hU₁ n, hU₂ n, hU₃ n⟩, hW, hWh, hW₁, hW₂, hW₃, hWhSharp⟩

end
end C19SchrodingerPoisson
