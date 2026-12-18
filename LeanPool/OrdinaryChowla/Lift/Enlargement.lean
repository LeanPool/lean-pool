/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Jet
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import LeanPool.OrdinaryChowla.Lift.Correction
public import LeanPool.OrdinaryChowla.Lift.Interpolate
public import LeanPool.OrdinaryChowla.PrimeTwist.WindowExtension
public import LeanPool.OrdinaryChowla.Lift.Output
public import Mathlib.Algebra.Ring.IsFormallyReal

/-! # All derivatives of logarithmic polynomial remainders on larger intervals -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Filter Topology

/-- Deviation of a polynomial from a multiple of the logarithm based at `z`. -/
def deviation (p : ℝ[X]) (T z s : ℝ) := p.eval s - T * Real.log (s / z)

/-- Difference of the order `n + 1` derivatives of the polynomial and the logarithmic term. -/
def formal (p : ℝ[X]) (T : ℝ) (n : ℕ) (s : ℝ) :=
  (derivative^[n + 1] p).eval s - T * ((-1 : ℝ) ^ n * n.factorial / s ^ (n + 1))

variable {s z : ℝ}

theorem deviation_first (p : ℝ[X]) (T : ℝ) (hz : 0 < z) (hs : 0 < s) :
    HasDerivAt (deviation p T z) (formal p T 0 s) s := by
  have hlog : HasDerivAt (fun u => Real.log (u / z)) (1 / s) s := by
    convert ((hasDerivAt_id' s).div_const z).log (div_pos hs hz).ne' using 1
    field_simp
  simpa only [deviation, formal, Nat.zero_add, Function.iterate_one, pow_zero, Nat.factorial_zero,
    Nat.cast_one,
    one_mul, pow_one] using! ((p.hasDerivAt s).sub (hlog.const_mul T))

theorem formal_next (p : ℝ[X]) (T : ℝ) (n : ℕ) (hs : 0 < s) :
    HasDerivAt (formal p T n) (formal p T (n + 1) s) s := by
  have hpow :
      HasDerivAt (fun u : ℝ => (-1 : ℝ) ^ n * n.factorial / u ^ (n + 1))
        ((-1 : ℝ) ^ (n + 1) * (n + 1).factorial / s ^ ((n + 1) + 1)) s := by
    convert (hasDerivAt_const s ((-1 : ℝ) ^ n * n.factorial)).fun_div
      ((hasDerivAt_id' s).pow (n + 1)) (pow_ne_zero _ hs.ne') using 1
    simp only [Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
      pow_succ,
      zero_mul, zero_sub, mul_one]
    field_simp
  have h := ((derivative^[n + 1] p).hasDerivAt s).sub (hpow.const_mul T)
  unfold formal
  rw [Function.iterate_succ_apply' derivative (n + 1)]
  exact h

theorem deviation_iterate (p : ℝ[X]) (T : ℝ) (n : ℕ) (hz : 0 < z) (hs : 0 < s) :
    iteratedDeriv (n + 1) (deviation p T z) s = formal p T n s := by
  induction n generalizing s with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    exact (deviation_first p T hz hs).deriv
  | succ n ih =>
    have he : iteratedDeriv (n + 1) (deviation p T z) =ᶠ[𝓝 s] formal p T n := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact ih ht
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (formal_next p T n hs).deriv

theorem eval_formal (p : ℝ[X]) (n : ℕ) (s : ℝ) :
    (derivative^[n] p).eval s = n.factorial * (taylor s p).coeff n := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul, eval_natCast_mul,
    taylor_coeff]

theorem jet_coeff (s : ℝ) {d n : ℕ} (hd : n + 1 ≤ d) :
    (taylor s (jet s d)).coeff (n + 1) = (-1 : ℝ) ^ n / ((n + 1 : ℝ) * s ^ (n + 1)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [jet, map_add (taylor s), taylor_mul, taylor_C, taylor_pow, map_sub, taylor_X, taylor_C,
      add_sub_cancel_right, coeff_add, coeff_C_mul, coeff_X_pow]
    by_cases h : n = d
    · subst d
      have hl : (taylor s (jet s n)).natDegree ≤ n := by
        rw [natDegree_taylor]
        exact jet_degree _ _
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hl), ite_eq_left rfl, mul_one, zero_add]
    rw [ite_eq_right (show n + 1 ≠ d + 1 by omega), mul_zero, add_zero]
    exact ih (by omega)

/-- Polynomial remaining after subtracting the logarithmic value and jet at `t`. -/
def localJet (p : ℝ[X]) (T z t : ℝ) (d : ℕ) :=
  p - C (T * Real.log (t / z)) - C T * jet t d

theorem localJet_degree {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (T z t : ℝ) :
    (localJet p T z t d).natDegree ≤ d :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hp (by rw [natDegree_C]; omega)))
    ((natDegree_C_mul_le _ _).trans (jet_degree _ _)))

theorem deviation_coefficient (p : ℝ[X]) (T : ℝ) {d i : ℕ}
    (hi : i ≤ d) (hz : 0 < z) (hs : 0 < s) :
    iteratedDeriv i (deviation p T z) s =
      i.factorial * (taylor s (localJet p T z s d)).coeff i := by
  cases i with
  | zero =>
    simp [localJet, iteratedDeriv_zero, taylor_coeff_zero, deviation, jet_eval]
  | succ n =>
    rw [deviation_iterate p T n hz hs, formal, eval_formal, localJet, map_sub, map_sub, taylor_C,
      taylor_mul, taylor_C, coeff_sub, coeff_sub, coeff_C, ite_eq_right (Nat.succ_ne_zero _),
      sub_zero, coeff_C_mul, jet_coeff _ hi, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp

end

section

open Chowla.PrimeTwist.Spectrum

/-- Growth factor in extending a polynomial bound to a larger window. -/
def windowFactor (k : ℕ) (Z : ℝ) :=
  windowCost k * 3 * (((k : ℝ) + 1) * Z) ^ k + 2 * Z ^ (k + 1)

/-- Interpolation bound for controlling derivatives on an enlarged window. -/
def smoothCost (k i : ℕ) (C : ℝ) :=
  let d := max k i
  i.factorial * interpolation d * (windowFactor k (C + 1) + 2 * 2 ^ (d + 1))

variable {p : ℝ[X]} {T z h B x Y s t Z R : ℝ} {k d i : ℕ}

theorem window_pos (k : ℕ) (hz : 0 < Z) : 0 < windowFactor k Z := by
  have := windowCost_pos k
  unfold windowFactor
  positivity

theorem smooth_pos (k i : ℕ) (hR : 0 ≤ R) : 0 < smoothCost k i R := by
  have := window_pos k (by positivity : 0 < R + 1)
  have := zero_lt_one.trans_le (interpolation_ge (max k i))
  have := Nat.factorial_pos i
  unfold smoothCost
  positivity

/-- Subtracting the Taylor polynomial at the original center permits
polynomial extrapolation from the unit window. -/
theorem enlarge_error (hp : p.natDegree ≤ k)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2 * Z ≤ Y) (hx : Y ≤ x) (hb : 0 < B)
    (hT : |T| ≤ B * Y ^ (k + 1))
    (hs : ∀ t : ℝ, |t - h * x| ≤ h → |deviation p T (h * x) t| ≤ B)
    (ht : |t - h * x| ≤ Z * h) :
    |deviation p T (h * x) t| ≤ windowFactor k Z * B := by
  have hy' : 0 < Y := by linarith
  let q := p - C T * jet (h * x) k
  have hq : q.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le hp ((natDegree_C_mul_le _ _).trans (jet_degree _ _)))
  have he (u : ℝ) :
      deviation p T (h * x) u = q.eval u +
        (T * (jet (h * x) k).eval u - T * Real.log (u / (h * x))) := by
    simp only [deviation, q, eval_sub, eval_mul, eval_C]
    ring
  have hsmall (u) (hu : |u - h * x| ≤ h) : |q.eval u| ≤ 3 * B := by
    have hj := scaled_log_error k hh hy' hx zero_le_one (by linarith) hb.le hT
      (by simpa only [one_mul] using hu : |u - h * x| ≤ 1 * h)
    rw [one_pow, mul_one] at hj
    rw [eq_sub_of_add_eq (he u).symm]
    exact (abs_sub _ _).trans ((add_le_add (hs u hu) hj).trans (le_of_eq (by ring)))
  have hlarge := window_extension hq (by positivity) hh hsmall ht hz
  have hj := scaled_log_error k hh hy' hx (zero_le_one.trans hz) hy hb.le hT ht
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hlarge hj).trans
    (le_of_eq (by unfold windowFactor; ring)))

/-- Near t we may compare with a higher Taylor polynomial at t itself. -/
theorem local_eval (hh : 0 < h) (hy : 4 ≤ Y) (hz : 0 < z) (hb : 0 < B)
    (ht : h * (Y / 2) ≤ t) (hs : |s - t| ≤ h) (hT : |T| ≤ B * Y ^ (d + 1)) :
    |(localJet p T z t d).eval s - deviation p T z s| ≤ 2 * (B * 2 ^ (d + 1)) := by
  have hy0 : 0 < Y := by linarith
  have ht0 := (by positivity : 0 < h * (Y / 2)).trans_le ht
  have hs0 : 0 < s := by nlinarith [(abs_le.mp hs).1]
  have hratio : Y / 2 ≤ t / h := (le_div_iff₀ hh).mpr (by linarith)
  have ht' : h * (t / h) = t := mul_div_cancel₀ _ hh.ne'
  have hT' : |T| ≤ (B * 2 ^ (d + 1)) * (Y / 2) ^ (d + 1) := by
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hT
  have he := scaled_log_error d hh (by linarith : 0 < Y / 2) hratio zero_le_one
    (by linarith) (by positivity) hT' (by simpa only [ht', one_mul] using hs :
      |s - h * (t / h)| ≤ 1 * h)
  rw [ht', one_pow, mul_one] at he
  rw [abs_sub_comm] at he
  apply le_trans (le_of_eq _) he
  congr 1
  simp only [localJet, eval_sub, eval_C, eval_mul, deviation,
    Real.log_div ht0.ne' hz.ne', Real.log_div hs0.ne' hz.ne', Real.log_div hs0.ne' ht0.ne']
  ring

theorem abs_add_back (u v : ℝ) : |u| ≤ |u - v|+|v| := by
  simpa only [sub_add_cancel] using abs_add_le (u - v) v

/-- All derivatives admit polynomial losses on every fixed enlargement,
including orders above the original degree. -/
theorem smooth (hp : p.natDegree ≤ k) (hh : 0 < h) (hr : 0 ≤ R) (hy : 2 * (R + 2) ≤ Y)
    (hx : Y ≤ x) (hb : 0 < B) (hT : |T| ≤ B * Y ^ (k + 1))
    (hs : ∀ s : ℝ, |s - h * x| ≤ h → |deviation p T (h * x) s| ≤ B)
    (ht : |t - h * x| ≤ R * h) (i : ℕ) :
    h ^ i * |iteratedDeriv i (deviation p T (h * x)) t| ≤ smoothCost k i R * B := by
  let d := max k i
  have hj : k ≤ d := le_max_left _ _
  have hi : i ≤ d := le_max_right _ _
  have hy1 : 1 ≤ Y := by linarith
  have hY := zero_lt_one.trans_le hy1
  have hz := mul_pos hh (hY.trans_le hx)
  have h1 : h * (Y / 2) ≤ t := by nlinarith [(abs_le.mp ht).1]
  have ht0 := (by positivity : 0 < h * (Y / 2)).trans_le h1
  have hT' := hT.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy1 (Nat.succ_le_succ hj)) hb.le)
  have he (s : ℝ) (hs' : |s - t| ≤ h) : |(localJet p T (h * x) t d).eval s| ≤
      (windowFactor k (R + 1) + 2 * 2 ^ (d + 1)) * B := by
    have hl := local_eval (p := p) hh (by linarith) hz hb h1 hs' hT'
    have hs'' : |s - h * x| ≤ (R + 1) * h :=
      (abs_sub_le _ t _).trans ((add_le_add hs' ht).trans (le_of_eq (by ring)))
    have hu := enlarge_error hp hh (by linarith : 1 ≤ R + 1) (by linarith) hx hb hT hs hs''
    exact (abs_add_back _ _).trans ((add_le_add hl hu).trans (le_of_eq (by ring)))
  rw [deviation_coefficient p T hi hz ht0, abs_mul, abs_of_nonneg (Nat.cast_nonneg i.factorial)]
  have hv := translated_bound (localJet_degree (hp.trans hj) T (h * x) t) hh he hi
  exact (le_of_eq (by
    ring : h ^ i * ((i.factorial : ℝ) * |(taylor t (localJet p T (h * x) t d)).coeff i|) =
    i.factorial * (|(taylor t (localJet p T (h * x) t d)).coeff i| * h ^ i))).trans
    ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i.factorial)).trans
      (le_of_eq (by unfold smoothCost; dsimp [d]; ring)))

end

section

variable {p : ℝ[X]} {k b : ℕ} {Y x T h K : ℝ}

/-- Subtracting the rational and constant terms keeps the degree bound. -/
def resid (p : ℝ[X]) (c : ℝ) (R : ℤ[X]) (b : ℕ) : ℝ[X] :=
  p - C c - C (1 / (b : ℝ)) * integerPart R

theorem resid_degree (c : ℝ) (b : ℕ) (hp : p.natDegree ≤ k)
    {R : ℤ[X]} (hR : R.natDegree ≤ k) : (resid p c R b).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le hp (by simp)))
    ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hR)))

theorem resid_formula (p : ℝ[X]) (c : ℝ) (R : ℤ[X]) (b : ℕ) (T z s : ℝ) :
    deviation (resid p c R b) T z s =
      p.eval s - (c + (integerPart R).eval s / b + T * Real.log (s / z)) := by
  simp only [deviation, resid, eval_sub, eval_mul, eval_C]
  ring

/-- One and the same function works for every order and enlargement.
The condition on Y makes the interval stay in the positive half-line. -/
def Smooth (p : ℝ[X]) (k b : ℕ) (z h Y T K : ℝ) : Prop :=
  ∃ (c : ℝ) (R : ℤ[X]) (F : ℝ → ℝ), R.natDegree ≤ k ∧
    (∀ t : ℝ, p.eval t = c + (integerPart R).eval t / b + T * Real.log (t / z) + F t) ∧
    (∀ t : ℝ, |t - z| ≤ h → |F t| ≤ K) ∧
    (∀ t : ℝ, 0 < t → DifferentiableAt ℝ F t) ∧
    ∀ (C : ℝ) (i : ℕ) (t : ℝ), 0 ≤ C → 2 * (C + 2) ≤ Y → |t - z| ≤ C * h →
      h ^ i * |iteratedDeriv i F t| ≤ smoothCost k i C * K

theorem Approx.toSmooth (ha : Approx p k b (h * x) h T K) (hd : p.natDegree ≤ k)
    (hh : 0 < h) (hy : 0 < Y) (hx : Y ≤ x) (hk : 0 < K) (ht : |T| ≤ K * Y ^ (k + 1)) :
    Smooth p k b (h * x) h Y T K := by
  obtain ⟨c, R, hR, he⟩ := ha
  let q := resid p c R b
  have hsmall (t : ℝ) (hlt : |t - h * x| ≤ h) : |deviation q T (h * x) t| ≤ K := by
    unfold q
    rw [resid_formula]
    exact he _ hlt
  refine ⟨c, R, deviation q T (h * x), hR, ?_, hsmall, ?_, ?_⟩
  · intro t
    unfold q
    rw [resid_formula]
    ring
  · intro t ht'
    exact (deviation_first q T (mul_pos hh (hy.trans_le hx)) ht').differentiableAt
  intro C i t hC hy' hlt
  exact smooth (resid_degree c b hd hR) hh hC hy' hx hk ht hsmall hlt i

/-- First derivative bound used for the Lipschitz estimate. -/
def lipFactor (k : ℕ) := max 1 (smoothCost k 1 1)

theorem Smooth.toLocal (ha : Smooth p k b (h * x) h Y T K)
    (hh : 0 < h) (hy : 6 ≤ Y) (hx : Y ≤ x) (hk : 0 < K) :
    Local p k b (h * x) h T (lipFactor k * K) := by
  obtain ⟨c, R, F, hR, he, hsmall, hd, hs⟩ := ha
  refine ⟨c, R, F, hR, fun t ht => ⟨he t, (hsmall t ht).trans
    (le_mul_of_one_le_left hk.le (le_max_left _ _))⟩, ?_⟩
  intro u v hu hv
  let S := Set.Icc (h * x - h) (h * x + h)
  have hS (t : ℝ) : t ∈ S ↔ |t - h * x| ≤ h := by
    unfold S
    rw [Set.mem_Icc, abs_le]
    exact and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)
  have hd' (t) (ht : t ∈ S) := hd t (by nlinarith [ht.1])
  have hbound (t) (ht : t ∈ S) : ‖deriv F t‖ ≤ lipFactor k * K / h := by
    have hb := hs 1 1 t zero_le_one (by linarith) (by rw [one_mul]; exact (hS t).mp ht)
    rw [pow_one, iteratedDeriv_succ, iteratedDeriv_zero] at hb
    rw [Real.norm_eq_abs, le_div_iff₀ hh, mul_comm]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le hd' hbound (convex_Icc _ _)
    ((hS _).mpr hu) ((hS _).mpr hv)
  simpa only [Real.norm_eq_abs, div_mul_eq_mul_div] using hm

end

end Poly
end
end Chowla.Lift
