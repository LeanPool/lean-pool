/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZYResidualSurvival
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor

/-! Exhaustion of the full finite-generator semigroup by zero, one, ...,
resolved boundary insertions, without assuming a renewal equation for a
path law or a tail bound. Reversing the convolution variable makes the
ordered-simplex volume visible. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open A62U12.Flow A62U12.Palm A62U12.Physical NormedSpace Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology
variable {Y : Type*} [Fintype Y] [DecidableEq Y]
/-- Matrix exponential of a generator over a specified elapsed time. -/
def propM (T : Mat Y) (t : ℝ) := exp (t • T)
/-- The matrix propagator is the sum of its exponential series. -/
theorem propM_hasSum (T : Mat Y) (t : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • T) ^ n) (propM T t) :=
  exp_series_hasSum_exp' (𝕂 := ℝ) (t • T)
theorem continuous_prop (T : Mat Y) : Continuous (propM T) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const T t).continuousAt
/-- Time convolution of the no-crossing propagator, insertion matrix and continuation. -/
def conv (S R : Mat Y) (f : ℝ → Mat Y) (t : ℝ) :=
  ∫ r in 0..t,propM S (t-r)*R*f r
theorem conv_cont (S R : Mat Y) {f : ℝ → Mat Y} (h : Continuous f) : Continuous (conv S R f) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
  change Continuous (fun p : ℝ×ℝ => propM S (p.1-p.2)*R*f p.2)
  exact (((continuous_prop S).comp (continuous_fst.sub continuous_snd)).mul
    continuous_const).mul (h.comp continuous_snd)
/-- Truncate the recursive propagator expansion after the specified number of layers. -/
def partialP (S R : Mat Y) : ℕ→ℝ→Mat Y
  | 0 => fun _ => 0
  | n+1 => fun t => propM S t+conv S R (partialP S R n) t
theorem partial_cont (S R : Mat Y) (n : ℕ) : Continuous (partialP S R n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (continuous_prop S).add (conv_cont S R ih)
theorem renewed (S R : Mat Y) (t : ℝ) :
    propM (S+R) t=propM S t+conv S R (propM (S+R)) t := by
  rw [propM,duhamel]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t) (fun r => propM S (t-r)*R*propM
    (S+R) r) t
  simpa [conv,propM] using h
theorem trunc_error (S R : Mat Y) (W K H : ℝ) (hk : 0 ≤ K) (_hh : 0 ≤ H)
    (Kbound : ∀ s ∈ Icc 0 W, ‖propM S s * R‖ ≤ K) (Hbound : ∀ s ∈ Icc 0 W, ‖propM (S + R) s‖ ≤ H)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 W) :
    ‖propM (S+R) t-partialP S R n t‖≤H*K^n*t^n/n.factorial := by
  induction n generalizing t with
  | zero => simpa [partialP] using Hbound t ht
  | succ n ih =>
    let P := propM (S+R)
    let B := partialP S R n
    have hC {f : ℝ → Mat Y} (hf : Continuous f) :
        Continuous (fun s => propM S (t - s) * R * f s) :=
      (((continuous_prop S).comp (continuous_const.sub continuous_id)).mul continuous_const).mul hf
    have hI {f : ℝ → Mat Y} (hf : Continuous f) :=
      (hC hf).intervalIntegrable (μ := volume) 0 t
    have eq : propM (S+R) t-partialP S R (n+1) t=∫ s in 0..t,propM S (t-s)*R*(P s-B s) := by
      rw [renewed S R t,partialP,add_sub_add_left_eq_sub]
      simp only [mul_sub];
      exact (intervalIntegral.integral_sub (hI (continuous_prop _)) (hI (partial_cont ..))).symm
    rw [eq]
    let d : ℝ := H*K^(n+1)/n.factorial
    have le : ‖∫ s in 0..t,propM S (t-s)*R*(P s-B s)‖≤∫ s in 0..t,d*s^n := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht.1
      · filter_upwards [] with s;intro hs
        have h1 : s∈Icc 0 W := ⟨hs.1.le,hs.2.trans ht.2⟩
        have h2 : t-s∈Icc 0 W := ⟨sub_nonneg.mpr hs.2,by linarith [ht.2,hs.1]⟩
        calc
          _ ≤ ‖propM S (t-s)*R‖*‖P s-B s‖ := norm_mul_le ..
          _ ≤ K*(H*K^n*s^n/n.factorial) := mul_le_mul (Kbound _ h2) (ih _ h1) (norm_nonneg _) hk
          _ = d*s^n := by dsimp [d];rw [pow_succ];ring
      · exact (continuous_const.mul (continuous_id.pow n)).intervalIntegrable ..
    apply le.trans_eq
    rw [intervalIntegral.integral_const_mul,integral_pow,Nat.factorial_succ]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,zero_pow (Nat.succ_ne_zero n),sub_zero]
    dsimp [d];field_simp
theorem all_orders (S R : Mat Y) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => partialP S R n t) atTop (𝓝 (exp (t • (S + R)))) := by
  have cK :=
    isCompact_Icc (α := ℝ) (a := 0) (b := t) |>.bddAbove_image (f := fun s => ‖propM S s * R‖)
      (((continuous_prop S).mul continuous_const).norm.continuousOn)
  have cH :=
    isCompact_Icc (α := ℝ) (a := 0) (b := t) |>.bddAbove_image (f := fun s =>
      ‖propM (S + R) s‖) ((continuous_prop _).norm.continuousOn)
  obtain ⟨K, hK⟩ := cK; obtain ⟨H, hH⟩ := cH
  have k s (hs : s ∈ Icc 0 t) : ‖propM S s * R‖ ≤ K := hK (mem_image_of_mem _ hs)
  have h s (hs : s ∈ Icc 0 t) : ‖propM (S + R) s‖ ≤ H := hH (mem_image_of_mem _ hs)
  have kt := k t ⟨ht, le_rfl⟩; have ht' := h t ⟨ht, le_rfl⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have bound (n : ℕ) :
    ‖partialP S R n t - exp (t • (S + R))‖ ≤ H * ((K * t) ^ n / n.factorial) := by
    rw [norm_sub_rev];
    have e :=
      trunc_error S R t K H ((norm_nonneg _).trans kt) ((norm_nonneg _).trans ht') k h n t
        ⟨ht, le_rfl⟩
    exact e.trans_eq (by rw [mul_pow]; ring)
  have lim : Tendsto (fun n : ℕ => H * ((K * t) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (K * t)).const_mul H
  exact squeeze_zero (fun n => norm_nonneg _) bound lim
end A62U12.Path
