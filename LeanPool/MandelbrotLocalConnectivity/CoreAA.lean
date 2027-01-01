/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulD
public import LeanPool.MandelbrotLocalConnectivity.CoverFacts

/-!
# The convex core, part A: turning numbers in the annular covers

See Section 1 of `notes-review/CoreArea-proof.md` for the paper proof.

`Turn P h N`: the derivative of `P`, on the strip `S h`, has a logarithm `ℓ` with `ℓ (z + 1) = ℓ z
+ 2 π i N`.
`turn_inner`: `N = -1` if the lower end of the strip belongs to a full continuum (Hopf's argument
with two points).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

namespace MLC.CoreA
open MLC.CoverFacts
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Annul (FreeHtpy Ext)
open MLC.ArmLoop (wind wind_eq wind_const)

/-- the derivative of `P` has a logarithm with increment `2 π i N` along the period -/
def Turn (P : ℂ → ℂ) (h : ℝ) (N : ℂ) : Prop :=
  ∃ l : ℂ → ℂ,
    DifferentiableOn ℂ l (S h) ∧
      (∀ z ∈ S h, exp (l z) = deriv P z) ∧ ∀ z ∈ S h, l (z + 1) = l z + 2 * π * I * N

variable {R : ℂ → ℂ} {h δ : ℝ}

lemma line_mem {y : ℝ} (hy : 0 < y) (hyh : y < h) (t : ℝ) : (t + y * I : ℂ) ∈ S h := by
  change 0 < (_ : ℂ).im ∧ (_ : ℂ).im < h; simp [hy, hyh]

lemma one_mem {z : ℂ} (hz : z ∈ S h) : z + 1 ∈ S h := by simpa using add_int_mem hz 1

lemma deriv_per (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z) {z : ℂ}
    (hz : z ∈ S h) : deriv R (z + 1) = deriv R z :=
  by
  have h1 :=
    ((hd.differentiableAt ((isOpen_S h).mem_nhds (one_mem hz))).hasDerivAt.comp_add_const z
      1)
  have h2 : (fun x => R (x + 1)) =ᶠ[𝓝 z] R := by
    filter_upwards [(isOpen_S h).mem_nhds hz] with x hx using hp x hx
  exact (h1.congr_of_eventuallyEq h2.symm).deriv.symm

/-- a logarithm of `P'` exists, and its increment is a winding number -/
lemma turn_of_wind (hh : 0 < h) (hd : DifferentiableOn ℂ R (S h))
    (hp : ∀ z ∈ S h, R (z + 1) = R z) (hne : ∀ z ∈ S h, deriv R z ≠ 0) {y : ℝ} (hy : 0 < y)
    (hyh : y < h) : Turn R h (wind (fun t : ℝ => deriv R (t + y * I)) 0) :=
  by
  obtain ⟨l, l1, l2⟩ :=
    MLC.Lin.exists_log (isOpen_S h) (convex_S h)
      ⟨_, line_mem (h := h) (half_pos hh) (by linarith) 0⟩ (hd.deriv (isOpen_S h)) hne
  refine ⟨l, l1, l2, ?_⟩
  have h1 :=
    wind_eq (J := fun t : ℝ => deriv R (t + y * I)) (q := 0) (L := fun t : ℝ =>
      l (t + y * I)) (l1.continuousOn.comp (by fun_prop) fun t _ => line_mem hy hyh t)
      fun t _ => by rw [l2 _ (line_mem hy hyh t), sub_zero]
  have h2 :
    ∀ z ∈ S h,
      l (z + 1) - l z = l (((0 : ℝ) : ℂ) + y * I + 1) - l (((0 : ℝ) : ℂ) + y * I) :=
    fun z hz =>
    by
    have :=
      MLC.ArmLoop.log_unique (S := S h) (convex_S h).isPreconnected (L₁ := fun z =>
        l (z + 1)) (L₂ := l) (l1.continuousOn.comp (by fun_prop) fun z hz => one_mem hz)
        l1.continuousOn (fun z hz => by rw [l2 _ (one_mem hz), l2 z hz, deriv_per hd hp hz])
        (line_mem hy hyh 0) hz
    linear_combination this
  intro z hz
  rw [← h1]
  have h3 : ((1 : ℝ) : ℂ) + y * I = ((0 : ℝ) : ℂ) + y * I + 1 := by push_cast; ring
  rw [h3, ← h2 z hz]; ring

/-- Clamp a real number to the closed unit interval. -/
noncomputable def cl (x : ℝ) : ℝ := max 0 (min 1 x)
lemma cl_c : Continuous cl := by unfold cl; fun_prop
lemma cl_mem (x : ℝ) : 0 ≤ cl x ∧ cl x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma cl_id {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cl x = x := by
  rw [cl, min_eq_right hx.2, max_eq_right hx.1]

/-- the difference quotient of `R` over the vertical distance `σ s`, as an integral -/
noncomputable def dq (R : ℂ → ℂ) (y s σ τ : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, deriv R ((τ : ℂ) + ((y + cl σ * s * cl u : ℝ) : ℂ) * I)

lemma dq_mem {y s : ℝ} (hy : 0 < y) (hs : 0 < s) (hys : y + s < h) (σ τ u : ℝ) :
    (τ : ℂ) + ((y + cl σ * s * cl u : ℝ) : ℂ) * I ∈ S h :=
  by
  have a := cl_mem σ; have b := cl_mem u
  have c : cl σ * s * cl u ≤ s :=
    by
    have : cl σ * s ≤ s := mul_le_of_le_one_left hs.le a.2
    exact (mul_le_of_le_one_right (mul_nonneg a.1 hs.le) b.2).trans this
  have d : 0 ≤ cl σ * s * cl u := mul_nonneg (mul_nonneg a.1 hs.le) b.1
  exact line_mem (by linarith) (by linarith) _

lemma dq_cont (hd : DifferentiableOn ℂ R (S h)) {y s : ℝ} (hy : 0 < y) (hs : 0 < s)
    (hys : y + s < h) :
    Continuous fun p : (ℝ × ℝ) × ℝ =>
      deriv R ((p.1.2 : ℂ) + ((y + cl p.1.1 * s * cl p.2 : ℝ) : ℂ) * I) :=
  by
  refine
    (hd.deriv (isOpen_S h)).continuousOn.comp_continuous ?_ fun p => dq_mem hy hs hys _ _ _
  have := cl_c; fun_prop

lemma hd_vert (a : ℂ) (y r u : ℝ) :
    HasDerivAt (fun u : ℝ => a + ((y + r * u : ℝ) : ℂ) * I) (r * I) u :=
  by
  have h1 : HasDerivAt (fun u : ℝ => y + r * u) r u := by
    simpa using ((hasDerivAt_id' u).const_mul r).const_add y
  exact (h1.ofReal_comp.mul_const I).const_add a
lemma seg_int (hd : DifferentiableOn ℂ R (S h)) {a : ℂ} {y r : ℝ}
    (hm : ∀ u : ℝ, a + ((y + r * cl u : ℝ) : ℂ) * I ∈ S h) (hr : r ≠ 0)
    (hF : Continuous fun u : ℝ => deriv R (a + ((y + r * cl u : ℝ) : ℂ) * I)) :
    (∫ u in (0 : ℝ)..1, deriv R (a + ((y + r * cl u : ℝ) : ℂ) * I)) =
      (R (a + ((y + r : ℝ) : ℂ) * I) - R (a + y * I)) / (r * I) :=
  by
  have hwc : (r : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hr) I_ne_zero
  have hder :
    ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => R (a + ((y + r * u : ℝ) : ℂ) * I))
        (deriv R (a + ((y + r * cl u : ℝ) : ℂ) * I) * (r * I)) u :=
    fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    have hmu := hm u
    rw [cl_id hu] at hmu ⊢
    exact
      HasDerivAt.comp (h₂ := R) (h := fun u : ℝ => a + ((y + r * u : ℝ) : ℂ) * I) u
        (hd.differentiableAt ((isOpen_S h).mem_nhds hmu)).hasDerivAt (hd_vert a y r u)
  have e :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hF.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at e
  rw [eq_div_iff hwc, e, mul_one, mul_zero, add_zero]

lemma dq_cont₁ (hd : DifferentiableOn ℂ R (S h)) {y s : ℝ} (hy : 0 < y) (hs : 0 < s)
    (hys : y + s < h) (σ τ : ℝ) :
    Continuous fun u : ℝ => deriv R ((τ : ℂ) + ((y + cl σ * s * cl u : ℝ) : ℂ) * I) :=
  by
  refine
    (hd.deriv (isOpen_S h)).continuousOn.comp_continuous ?_ fun u => dq_mem hy hs hys σ τ u
  have := cl_c; fun_prop

lemma dq_eq (hd : DifferentiableOn ℂ R (S h)) {y s σ τ : ℝ} (hy : 0 < y) (hs : 0 < s)
    (hys : y + s < h) (hσ : 0 < cl σ) :
    dq R y s σ τ =
      (R (τ + ((y + cl σ * s : ℝ) : ℂ) * I) - R (τ + y * I)) / ((cl σ * s : ℝ) * I) :=
  by
  have h0 : cl σ * s ≠ 0 := (mul_pos hσ hs).ne'
  have h1 := dq_mem (h := h) hy hs hys σ τ
  have h2 := dq_cont₁ hd hy hs hys σ τ
  exact seg_int (a := (τ : ℂ)) (y := y) (r := cl σ * s) hd h1 h0 h2

lemma dq_zero {y s σ τ : ℝ} (hσ : cl σ = 0) : dq R y s σ τ = deriv R (τ + y * I) := by
  rw [dq, hσ]; simp only [zero_mul, add_zero]
  rw [intervalIntegral.integral_const]; simp

lemma dq_per (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z)
    {y s σ τ : ℝ} (hy : 0 < y) (hs : 0 < s) (hys : y + s < h) :
    dq R y s σ (τ + 1) = dq R y s σ τ :=
  by
  rw [dq, dq]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← deriv_per hd hp (dq_mem hy hs hys σ τ u)]; congr 1; push_cast; ring

lemma heights_ne (hi : ∀ z ∈ S δ, ∀ w ∈ S δ, R z = R w → ∃ n : ℤ, w = z + n) {a b y y' : ℝ}
    (k1 : 0 < y) (k2 : y < y') (k3 : y' < δ) : R (a + y' * I) - R (b + y * I) ≠ 0 :=
  fun h0 =>
  by
  obtain ⟨n, hn⟩ :=
    hi _ (line_mem (k1.trans k2) k3 a) _ (line_mem k1 (k2.trans k3) b) (sub_eq_zero.1 h0)
  have := congrArg Complex.im hn
  simp at this; linarith

/-- the first homotopy -/
lemma htpy_dq (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z)
    (hne : ∀ z ∈ S h, deriv R z ≠ 0) (hδ : δ ≤ h)
    (hi : ∀ z ∈ S δ, ∀ w ∈ S δ, R z = R w → ∃ n : ℤ, w = z + n) {y s : ℝ} (hy : 0 < y)
    (hs : 0 < s) (hys : y + s < δ) :
    FreeHtpy {0}ᶜ (fun t : ℝ => deriv R (t + y * I))
      (fun t : ℝ => (R (t + ((y + s : ℝ) : ℂ) * I) - R (t + y * I)) / (s * I)) :=
  by
  have hys' : y + s < h := by linarith
  have c0 : cl 0 = 0 := cl_id (left_mem_Icc.2 zero_le_one)
  have c1 : cl 1 = 1 := cl_id (right_mem_Icc.2 zero_le_one)
  have hc : Continuous fun p : ℝ × ℝ => dq R y s p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f :=
      fun (p : ℝ × ℝ) u => deriv R ((p.2 : ℂ) + ((y + cl p.1 * s * cl u : ℝ) : ℂ) * I))
      (dq_cont hd hy hs hys') 0 1
  refine
    ⟨fun w => dq R y s w.re w.im,
      (hc.comp (by fun_prop : Continuous fun w : ℂ => (w.re, w.im))).continuousOn,
      fun w _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · rw [mem_compl_singleton_iff]; beta_reduce
    rcases (cl_mem w.re).1.eq_or_lt with h0 | h0
    · rw [dq_zero h0.symm]; exact hne _ (line_mem hy (by linarith) _)
    · rw [dq_eq hd hy hs hys' h0]
      have b := mul_pos h0 hs
      have c : cl w.re * s ≤ s := mul_le_of_le_one_left hs.le (cl_mem w.re).2
      exact
        div_ne_zero (heights_ne hi hy (by linarith) (by linarith))
          (mul_ne_zero (by exact_mod_cast b.ne') I_ne_zero)
  · have e1 : (t * I : ℂ).re = 0 := by simp
    have e2 : (t * I : ℂ).im = t := by simp
    beta_reduce; rw [e1, e2, dq_zero c0]
  · have e1 : (1 + t * I : ℂ).re = 1 := by simp
    have e2 : (1 + t * I : ℂ).im = t := by simp
    beta_reduce; rw [e1, e2, dq_eq hd hy hs hys' (by rw [c1]; exact one_pos), c1, one_mul]
  · have e1 : (t + I : ℂ).re = (t : ℂ).re := by simp
    have e2 : (t + I : ℂ).im = (t : ℂ).im + 1 := by simp
    beta_reduce; rw [e1, e2, dq_per hd hp hy hs hys']

/-- **Hopf's argument.** The turning number is a sum of two winding numbers. -/
lemma two_point (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z)
    (hne : ∀ z ∈ S h, deriv R z ≠ 0) (hδ : δ ≤ h)
    (hi : ∀ z ∈ S δ, ∀ w ∈ S δ, R z = R w → ∃ n : ℤ, w = z + n) {y₁ y₂ : ℝ} (h1 : 0 < y₁)
    (h12 : y₁ < y₂) (h2 : y₂ < δ) :
    wind (fun t : ℝ => deriv R (t + y₁ * I)) 0 =
      wind (fun t : ℝ => R (t + y₂ * I)) (R (y₁ * I)) +
        wind (fun t : ℝ => R (t + y₁ * I)) (R (y₂ * I)) :=
  by
  set s := y₂ - y₁ with hs
  have hs0 : 0 < s := sub_pos.2 h12
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have key := htpy_dq hd hp hne hδ hi h1 hs0 (by linarith)
  rw [show y₁ + s = y₂ by rw [hs]; ring] at key
  have e1 :=
    key.wind_eq (x := 0)
      (by simp)
        -- the logarithm on the square
  obtain ⟨L, L1, L2⟩ :=
    MLC.Annul.exists_log_square (H := fun w => R (w.im + y₂ * I) - R (w.re + y₁ * I))
      (((hd.continuousOn.comp_continuous (f := fun w : ℂ => (w.im : ℂ) + y₂ * I)
              (by fun_prop) fun w => line_mem (by linarith) (by linarith) _).sub
          (hd.continuousOn.comp_continuous (f := fun w : ℂ => (w.re : ℂ) + y₁ * I)
            (by fun_prop) fun w => line_mem h1 (by linarith) _)).continuousOn)
      fun w _ => heights_ne hi h1 h12 h2
  have hIs : (s : ℂ) * I ≠ 0 := mul_ne_zero hsc I_ne_zero
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, (t + t * I : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 :=
    fun t ht => MLC.Annul.sq_mem ht ht
  have m2 : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t * I : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 :=
    fun t ht => by simpa using MLC.Annul.sq_mem (right_mem_Icc.2 zero_le_one) ht
  have m3 : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := fun t ht => by
    simpa using MLC.Annul.sq_mem ht (left_mem_Icc.2 zero_le_one)
  have e2 :=
    wind_eq (J := fun t : ℝ => (R (t + y₂ * I) - R (t + y₁ * I)) / (s * I)) (q := 0) (L :=
      fun t : ℝ => L (t + t * I) - log (s * I))
      ((L1.comp (by fun_prop) m1).sub continuousOn_const) fun t ht => by
      rw [exp_sub, exp_log hIs, L2 _ (m1 t ht), sub_zero]; simp
  have e3 :=
    wind_eq (J := fun t : ℝ => R (t + y₂ * I)) (q := R (y₁ * I)) (L := fun t : ℝ =>
      L (1 + t * I)) (L1.comp (by fun_prop) m2) fun t ht =>
      by
      rw [L2 _ (m2 t ht)]
      have : R (1 + y₁ * I) = R (y₁ * I) := by
        rw [add_comm]
        exact hp _ (by simpa using line_mem h1 (by linarith) 0)
      simp [this]
  have e4 :=
    wind_eq (J := fun t : ℝ => R (t + y₁ * I)) (q := R (y₂ * I)) (L := fun t : ℝ =>
      L t + π * I) ((L1.comp (by fun_prop) m3).add continuousOn_const) fun t ht => by
      rw [exp_add, L2 _ (m3 t ht), exp_pi_mul_I]; simp
  rw [e1]
  refine mul_left_cancel₀ two_pi_I_ne_zero ?_
  rw [mul_add, ← e2, ← e3, ← e4]
  simp only [ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero]; ring

/-- **the turning number at a full continuum** is `-1` -/
theorem turn_inner {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) (hK : IsCompact K) (hh : 0 < h)
    (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z)
    (hne : ∀ z ∈ S h, deriv R z ≠ 0) (hδ0 : 0 < δ) (hδ : δ ≤ h) (hi : ∀ z ∈ S δ, ∀ w ∈ S δ, R z =
        R w → ∃ n : ℤ, w = z + n) (hav : ∀ z ∈ S h, R z ∉ K)
    (hlow : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → R z ∈ O)
    (hw : ∀ q ∈ K, ∃ F : ℂ → ℂ, ContinuousOn F (S h) ∧ (∀ z ∈ S h, ex (F z) = R z - q)
        ∧ ∀ z ∈ S h, F (z + 1) = F z + 1) : Turn R h (-1) := by
  set y₂ := δ / 2 with hy₂
  have y20 : 0 < y₂ := by positivity
  have y2h : y₂ < h := by linarith
  have cur : ∀ {y : ℝ}, 0 < y → y < h → ContinuousOn (fun t : ℝ => R (t + y * I)) (Icc 0 1)
      ∧ (fun t : ℝ => R (t + y * I)) 0 = (fun t : ℝ => R (t + y * I)) 1 := fun {y} k1 k2 => by
    refine ⟨(hd.continuousOn.comp_continuous (f := fun t : ℝ => (t : ℂ) + y * I) (by fun_prop)
        fun t => line_mem k1 k2 t).continuousOn, ?_⟩
    beta_reduce
    rw [← hp _ (line_mem k1 k2 0)]; congr 1; push_cast; ring
  have wK : ∀ q ∈ K, wind (fun t : ℝ => R (t + y₂ * I)) q = -1 := fun q hq => by
    obtain ⟨F, f1, f2, f3⟩ := hw q hq
    have k := wind_eq (J := fun t : ℝ => R (t + y₂ * I)) (q := q) (L := fun t : ℝ => -(2 * π * I)
        * F (t + y₂ * I))
      (continuousOn_const.mul (f1.comp (by fun_prop) fun t _ => line_mem y20 y2h t))
          fun t _ => by rw [← f2 _ (line_mem y20 y2h t)]; rfl
    beta_reduce at k
    have e : ((1 : ℝ) : ℂ) + y₂ * I = ((0 : ℝ) : ℂ) + y₂ * I + 1 := by push_cast; ring
    rw [e, f3 _ (line_mem y20 y2h 0)] at k
    refine mul_left_cancel₀ two_pi_I_ne_zero ?_
    rw [← k]; ring
  -- an arc from `R (y₂ i)` to infinity
  set q := R (y₂ * I) with hq
  have hyS : ∀ {y : ℝ}, 0 < y → y < h → (y * I : ℂ) ∈ S h := fun k1 k2 => by
      simpa using line_mem k1 k2 0
  have hqK : q ∉ K := hav _ (hyS y20 y2h)
  have hΘ := X.Θ_norm q hqK
  have hΘ0 : (0 : ℝ) < ‖Θ q‖ := by linarith
  set c : ℝ → ℂ := fun s => φ (s * Θ q) with hc
  have cm : ∀ s ∈ Ici (1 : ℝ), 1 < ‖(s : ℂ) * Θ q‖ := fun s hs => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (zero_le_one.trans hs)]
    have : (1 : ℝ) ≤ s := hs
    nlinarith
  have cc : ContinuousOn c (Ici 1) := X.φ_diff.continuousOn.comp (by fun_prop) cm
  have cq : c 1 = q := by simp only [hc, ofReal_one, one_mul]; exact X.φ_Θ q hqK
  have cinf : Tendsto c atTop (Bornology.cobounded ℂ) := by
    refine X.φ_inf.comp ?_
    rw [← tendsto_norm_atTop_iff_cobounded]
    have : Tendsto (fun s : ℝ => |s| * ‖Θ q‖) atTop atTop :=
        tendsto_abs_atTop_atTop.atTop_mul_const hΘ0
    refine this.congr fun s => ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs]
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨s₁, hs₁, hs₁'⟩ : ∃ s₁ : ℝ, 1 ≤ s₁ ∧ |B| + 1 < ‖c s₁‖ :=
    ((eventually_ge_atTop 1).and ((tendsto_norm_cobounded_atTop.comp cinf).eventually_gt_atTop
        _)).exists
  have hAc : IsCompact (c '' Icc 1 s₁) := isCompact_Icc.image_of_continuousOn (cc.mono
      Icc_subset_Ici_self)
  obtain ⟨ε, hε, hεR⟩ := hlow ((c '' Icc 1 s₁)ᶜ ∩ ball 0 (|B| + 1))
      (hAc.isClosed.isOpen_compl.inter isOpen_ball) fun k hk => ⟨by
      rintro ⟨s, hs, rfl⟩; exact X.φ_notMem _ (cm s hs.1) hk, mem_ball_zero_iff.2 (by
          linarith [hB k hk, le_abs_self B])⟩
  set y₁ := min (ε / 2) (y₂ / 2) with hy₁
  have y10 : 0 < y₁ := by positivity
  have y12 : y₁ < y₂ := (min_le_right _ _).trans_lt (by linarith)
  have y1ε : y₁ < ε := (min_le_left _ _).trans_lt (by linarith)
  have cz := cur y10 (y12.trans y2h)
  have w2 : wind (fun t : ℝ => R (t + y₁ * I)) q = 0 := by
    have hon : ∀ t : ℝ, R (t + y₁ * I) ∈ (c '' Icc 1 s₁)ᶜ ∩ ball 0 (|B| + 1) := fun t => hεR _
        (line_mem y10 (y12.trans y2h) t) (by simpa using y1ε)
    rw [wind_const cz.1 cz.2 (isPreconnected_Icc.image c (cc.mono Icc_subset_Ici_self))
        (fun x hx t _ e => (hon t).1 (e ▸ hx)) ⟨1, left_mem_Icc.2 hs₁, cq⟩ ⟨s₁, right_mem_Icc.2
        hs₁, rfl⟩]
    exact MLC.Annul.wind_far cz.1 cz.2 fun t _ => (mem_ball_zero_iff.1 (hon t).2).trans hs₁'
  -- the lower point is connected to `K`
  have w1 : wind (fun t : ℝ => R (t + y₂ * I)) (R (y₁ * I)) = -1 := by
    set A : Set ℂ := (fun y : ℝ => R (y * I)) '' Ioc 0 y₁ with hA
    have hAcn : IsPreconnected A := isPreconnected_Ioc.image _ (hd.continuousOn.comp (by fun_prop)
        fun y hy => hyS hy.1 (by linarith [hy.2]))
    obtain ⟨k, hk, hkA⟩ : ∃ k ∈ K, k ∈ closure A := by
      by_contra! hcon
      obtain ⟨ε', hε', h1⟩ := hlow (closure A)ᶜ isClosed_closure.isOpen_compl hcon
      have k0 : 0 < min (ε' / 2) y₁ := by positivity
      exact h1 _ (hyS k0 (by linarith [min_le_right (ε' / 2) y₁])) (by simpa using Or.inl hε')
          (subset_closure ⟨_, ⟨k0, min_le_right _ _⟩, rfl⟩)
    have hAk : IsPreconnected (insert k A) := hAcn.subset_closure (subset_insert _ _)
        (insert_subset hkA subset_closure)
    have cz2 := cur y20 y2h
    rw [wind_const cz2.1 cz2.2 hAk ?_ (mem_insert_of_mem _ ⟨y₁, ⟨y10, le_rfl⟩, rfl⟩)
        (mem_insert _ _), wK k hk]
    rintro x (rfl | ⟨y, hy, rfl⟩) t _ e
    · exact hav _ (line_mem y20 y2h t) (e ▸ hk)
    · obtain ⟨n, hn⟩ := hi _ (line_mem y20 (by linarith) t)
        _ (by simpa using line_mem hy.1 (by linarith [hy.2]) 0) e
      have := congrArg Complex.im hn
      simp at this; linarith [hy.2]
  have := turn_of_wind hh hd hp hne y10 (y12.trans y2h)
  rwa [two_point hd hp hne hδ hi y10 y12 (by linarith), w1, w2, add_zero] at this

end MLC.CoreA
