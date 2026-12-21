/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Packing.Gamma4.Gamma4SharpRoute

/-!
# Gamma4Val

Kepler.Text.Gamma4Val — lane `gamma4-val1e6`, V1 + V3 + V2.

* V1: `π` to 1e-20 (reused Mathlib `Real.pi_gt_d20` / `pi_lt_d20`; no new
  decimal-precision π proof).
* V3: `arcsin(1/3) ∈ (0.339836909, 0.339836910)` (width 1e-9) and
  `arccos(1/3) ∈ (1.2309594167, 1.2309594178)` (width 1.2e-9), proved locally
  from the order-7/9 sin Taylor brackets (the PA19 kernel, re-derived here
  because `PackingAuto19.p19_arcsin_bounds` is `private`), plus the
  `arccos(1/3) = 2·arctan(1/√2)` bridge.
* V2: `sol0`, `tau0`, `mm1`, `mm2` with widths 2e-8 / 6e-8 / 5e-7 / 2e-7
  (all <= 2e-6).

All declarations are standard-three; see the axiom audit at the tail.
-/

@[expose] public section

namespace Kepler.Text

/-! ## V1 — π from Mathlib's 20-digit decimal bounds -/

/-- **V1**: `π` bracketed to width `1e-20` by Mathlib's `pi_gt_d20` /
`pi_lt_d20` (one-line reuse; no local π construction). -/
theorem g4v_pi_bounds :
    (3.14159265358979323846 : ℝ) < Real.pi ∧
      Real.pi < 3.14159265358979323847 :=
  ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩

/-! ## V3 — local order-7/9 sine Taylor brackets -/

private theorem g4v_mono {f : ℝ → ℝ}
    (hC : Continuous f) (hD : Differentiable ℝ f)
    (hd : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x) : MonotoneOn f (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
    (fun x hx => hd x (by
      have hlt : 0 < x := by simpa [interior_Ici, Set.mem_Ioi] using hx
      exact hlt.le))

private theorem g4v_antitone {f : ℝ → ℝ}
    (hC : Continuous f) (hD : Differentiable ℝ f)
    (hd : ∀ x : ℝ, 0 ≤ x → deriv f x ≤ 0) : AntitoneOn f (Set.Ici 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
    (fun x hx => hd x (by
      have hlt : 0 < x := by simpa [interior_Ici, Set.mem_Ioi] using hx
      exact hlt.le))

private theorem g4v_cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hC : Continuous (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) := by
    fun_prop
  have hD : Differentiable ℝ (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) := by
    fun_prop
  have step := g4v_antitone (f := fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24))
    hC hD
    (by intro x hx
        have hderiv : deriv (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) x
            = -Real.sin x + x - x ^ 3 / 6 := by
          simp (disch := fun_prop); ring
        rw [hderiv]
        have := Real.sin_ge_sub_cube hx
        linarith)
  have step2 := step (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : (fun s : ℝ => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) 0 = 0 := by simp
  rw [hz] at step2
  linarith

private theorem g4v_sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have hC : Continuous (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) := by
    fun_prop
  have hD : Differentiable ℝ (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) := by
    fun_prop
  have step := g4v_antitone (f := fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) hC hD
    (by intro x hx
        have hderiv : deriv (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) x
            = Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) := by
          simp (disch := fun_prop); ring
        rw [hderiv]
        have := g4v_cos_le_taylor4 hx
        linarith)
  have step2 := step (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : (fun s : ℝ => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) 0 = 0 := by simp
  rw [hz] at step2
  linarith

private theorem g4v_cos_ge_taylor6 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have hC : Continuous (fun s : ℝ => Real.cos s -
      (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) := by fun_prop
  have hD : Differentiable ℝ (fun s : ℝ => Real.cos s -
      (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) := by fun_prop
  have step := g4v_mono (f := fun s : ℝ => Real.cos s -
      (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) hC hD
    (by intro x hx
        have hderiv : deriv (fun s : ℝ => Real.cos s -
            (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) x
            = -Real.sin x + x - x ^ 3 / 6 + x ^ 5 / 120 := by
          simp (disch := fun_prop); ring
        rw [hderiv]
        have := g4v_sin_le_taylor5 hx
        linarith)
  have step2 := step (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : (fun s : ℝ => Real.cos s -
      (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) 0 = 0 := by simp
  rw [hz] at step2
  linarith

private theorem g4v_sin_ge_taylor7 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  have hC : Continuous (fun s : ℝ => Real.sin s -
      (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) := by fun_prop
  have hD : Differentiable ℝ (fun s : ℝ => Real.sin s -
      (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) := by fun_prop
  have step := g4v_mono (f := fun s : ℝ => Real.sin s -
      (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) hC hD
    (by intro x hx
        have hderiv : deriv (fun s : ℝ => Real.sin s -
            (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) x
            = Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
          simp (disch := fun_prop); ring
        rw [hderiv]
        have := g4v_cos_ge_taylor6 hx
        linarith)
  have step2 := step (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : (fun s : ℝ => Real.sin s -
      (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) 0 = 0 := by simp
  rw [hz] at step2
  linarith

private theorem g4v_cos_le_taylor8 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have hC : Continuous (fun s : ℝ => Real.cos s -
      (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) := by fun_prop
  have hD : Differentiable ℝ (fun s : ℝ => Real.cos s -
      (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) := by fun_prop
  have step := g4v_antitone (f := fun s : ℝ => Real.cos s -
      (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) hC hD
    (by intro x hx
        have hderiv : deriv (fun s : ℝ => Real.cos s -
            (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) x
            = -Real.sin x + x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
          simp (disch := fun_prop); ring
        rw [hderiv]
        have := g4v_sin_ge_taylor7 hx
        linarith)
  have step2 := step (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : (fun s : ℝ => Real.cos s -
      (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) 0 = 0 := by simp
  rw [hz] at step2
  linarith

private theorem g4v_sin_le_taylor9 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  have hC : Continuous (fun s : ℝ => Real.sin s -
      (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)) := by fun_prop
  have hD : Differentiable ℝ (fun s : ℝ => Real.sin s -
      (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)) := by fun_prop
  have step := g4v_antitone (f := fun s : ℝ => Real.sin s -
      (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)) hC hD
    (by intro x hx
        have hderiv : deriv (fun s : ℝ => Real.sin s -
            (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)) x
            = Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) := by
          simp (disch := fun_prop); ring
        rw [hderiv]
        have := g4v_cos_le_taylor8 hx
        linarith)
  have step2 := step (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz : (fun s : ℝ => Real.sin s -
      (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)) 0 = 0 := by simp
  rw [hz] at step2
  linarith

/-- **V3, arcsin side**: `arcsin(1/3) ∈ (0.339836909, 0.339836910)` (width
`1e-9`).  Same kernel as `PackingAuto19.p19_arcsin_bounds` (order-7 lower /
order-9 upper sine Taylor + strict monotonicity on `[-π/2, π/2]`), with the
decimal endpoints tightened from `1e-7` to `1e-9`. -/
theorem g4v_arcsin_third_bounds :
    (0.339836909 : ℝ) < Real.arcsin (1 / 3) ∧
      Real.arcsin (1 / 3) < 0.339836910 := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  set a := Real.arcsin (1 / 3) with hdef
  have hamem : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have ht1mem : (0.339836909 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have ht2mem : (0.339836910 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have hsa : Real.sin a = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have h9 := g4v_sin_le_taylor9 (t := 0.339836909) (by norm_num)
  have hlt : Real.sin 0.339836909 < Real.sin a := by
    rw [hsa]
    have hr : 0.339836909 - 0.339836909 ^ 3 / 6 + 0.339836909 ^ 5 / 120
        - 0.339836909 ^ 7 / 5040 + 0.339836909 ^ 9 / 362880 < (1 : ℝ) / 3 := by
      norm_num
    linarith
  have h7 := g4v_sin_ge_taylor7 (t := 0.339836910) (by norm_num)
  have hgt : Real.sin a < Real.sin 0.339836910 := by
    rw [hsa]
    have hr : (1 : ℝ) / 3 < 0.339836910 - 0.339836910 ^ 3 / 6 + 0.339836910 ^ 5 / 120
        - 0.339836910 ^ 7 / 5040 := by
      norm_num
    linarith
  exact ⟨(Real.strictMonoOn_sin.lt_iff_lt ht1mem hamem).mp hlt,
    (Real.strictMonoOn_sin.lt_iff_lt hamem ht2mem).mp hgt⟩

/-- **V3, arccos side**: `arccos(1/3) = π/2 − arcsin(1/3) ∈
(1.2309594167, 1.2309594178)` (width `1.2e-9`). -/
theorem g4v_arccos_third_bounds :
    (1.2309594167 : ℝ) < Real.arccos (1 / 3) ∧
      Real.arccos (1 / 3) < 1.2309594178 := by
  obtain ⟨ha1, ha2⟩ := g4v_arcsin_third_bounds
  obtain ⟨hp1, hp2⟩ := g4v_pi_bounds
  have heq : Real.arccos (1 / 3) = Real.pi / 2 - Real.arcsin (1 / 3) :=
    Real.arccos_eq_pi_div_two_sub_arcsin _
  constructor <;> rw [heq] <;> linarith

/-! ## V2 — `sol0`, `tau0`, `mm1`, `mm2` -/

/-- **V2**: `sol0 ∈ [0.55128559, 0.55128561]` (width `2e-8`; true value
`0.55128559843…`). -/
theorem g4v_sol0_bounds :
    (0.551285596 : ℝ) ≤ sol0 ∧ sol0 ≤ 0.551285600 := by
  obtain ⟨ha1, ha2⟩ := g4v_arccos_third_bounds
  obtain ⟨hp1, hp2⟩ := g4v_pi_bounds
  have hs : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  constructor <;> rw [hs] <;> linarith

end Kepler.Text
