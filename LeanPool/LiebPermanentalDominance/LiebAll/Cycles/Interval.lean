/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-! # Comparing an exponential generating polynomial with the exponential

On a positive interval, tilt the polynomial by the power at the midpoint.
The resulting function is convex in log coordinates. This lets two endpoint
checks with a quadratic allowance certify the whole interval.
-/

public section

namespace LiebAll.Cycles

open Real

/-- Horner form of the exponential generating polynomial. At index zero
the coefficients multiply the monomials divided by their factorials. -/
@[expose] noncomputable def egf (p : List ℕ) (x : ℝ) (k : ℕ := 0) : ℝ :=
  match p with
  | [] => 0
  | a :: q => a + x / (k + 1 : ℝ) * egf q x (k + 1)

theorem egf_nonneg (p : List ℕ) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ egf p x k := by
  induction p generalizing k with
  | nil => exact le_rfl
  | cons a q ih =>
    exact add_nonneg (Nat.cast_nonneg a) (mul_nonneg (by positivity) (ih _))

theorem egf_mono (p : List ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    egf p x k ≤ egf p y k := by
  induction p generalizing k with
  | nil => exact le_rfl
  | cons a q ih =>
    simp only [egf]
    exact add_le_add_right (mul_le_mul (by gcongr) (ih _) (egf_nonneg q hx _)
      (div_nonneg (hx.trans hxy) (by positivity))) _

theorem egf_initial (S : ℕ) (p : List ℕ) {u x b : ℝ} (hu : 0 < u)
    (h : egf (S :: p) u ≤ S * (b * u + 1)) (hx : 0 ≤ x) (hxu : x ≤ u) :
    egf (S :: p) x ≤ S * exp (b*x) := by
  simp only [egf, Nat.cast_zero, zero_add, div_one] at h ⊢
  have hp : egf p u 1 ≤ S * b := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [h]
  have hq := (egf_mono p hx hxu 1).trans hp
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (b*x)) (Nat.cast_nonneg S))
  linarith only [mul_le_mul_of_nonneg_left hq hx]

theorem convexOn_tilt (p : List ℕ) (k : ℕ) (r : ℝ) :
    ConvexOn ℝ Set.univ (fun z => exp (-r * z) * egf p (exp z) k) := by
  induction p generalizing k r with
  | nil =>
    simp only [egf, mul_zero]
    exact convexOn_const _ convex_univ
  | cons a q ih =>
    have h : ConvexOn ℝ Set.univ (fun z => exp (-r * z)) :=
      convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ (-r))
    apply ((h.smul (Nat.cast_nonneg (α := ℝ) a)).add
      ((ih (k+1) (r-1)).smul (show (0 : ℝ) ≤ (k + 1 : ℝ)⁻¹ by positivity))).congr
    intro z _
    simp only [Pi.add_apply, smul_eq_mul, egf]
    rw [show -(r - 1) * z = -r * z + z by ring, exp_add]
    ring

/-- The difference between the identity and the affine function in log
coordinates tangent at `r` has second derivative in the tangent point bounded
by `1/u`. Here we differentiate the remainder in the evaluation point. -/
theorem tangent_error {u r t : ℝ} (hu : 0 < u) (hur : u ≤ r) (hut : u ≤ t) :
    t - r * log t ≤ r - r * log r + (t - r)^2 / (2*u) := by
  let f (x : ℝ) := (x-r)^2 / (2*u) - (x - r * log x)
  let g (x : ℝ) := (x-r) * ((x-u) / (u*x))
  have deriv (x : ℝ) (hx : u ≤ x) : HasDerivAt f (g x) x := by
    have hx' := hu.trans_le hx
    have h := ((((hasDerivAt_id' x).sub_const r).pow 2).div_const (2*u)).sub
      ((hasDerivAt_id' x).sub ((hasDerivAt_log hx'.ne').const_mul r))
    convert h using 1
    simp only [g, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  have h : f r ≤ f t := by
    rcases le_total r t with hrt | htr
    · have mono : MonotoneOn f (Set.Ici r) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici _)
        · exact fun x hx => (deriv x (hur.trans hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (deriv x (hur.trans (interior_subset hx))).hasDerivWithinAt
        intro x hx
        have hrx : r ≤ x := interior_subset hx
        have hux := hur.trans hrx
        have hx' := hu.trans_le hux
        exact mul_nonneg (sub_nonneg.mpr hrx)
          (div_nonneg (sub_nonneg.mpr hux) (by positivity))
      exact mono Set.self_mem_Ici hrt hrt
    · have anti : AntitoneOn f (Set.Icc u r) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
        · exact fun x hx => (deriv x hx.1).continuousAt.continuousWithinAt
        · exact fun x hx => (deriv x (interior_subset hx).1).hasDerivWithinAt
        intro x hx
        obtain ⟨hux,hxr⟩ := interior_subset hx
        have hx' := hu.trans_le hux
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxr)
          (div_nonneg (sub_nonneg.mpr hux) (by positivity))
      exact anti ⟨hut,htr⟩ ⟨hur,le_rfl⟩ htr
  simp only [f, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at h
  linarith only [h]

theorem egf_interval (S : ℕ) (p : List ℕ) {u v x s b d : ℝ} (hu : 0 < u)
    (hb : 0 ≤ b)
    (hs : b * ((v - u) ^ 2 / (8 * u)) ≤ s)
    (hl : egf p u ≤ S * exp (b * u - d - s)) (hr : egf p v ≤ S * exp (b * v - d - s))
    (hlx : u ≤ x) (hxr : x ≤ v) : egf p x ≤ S * exp (b*x-d) := by
  let r := (u+v)/2
  have hur : u ≤ r := by dsimp [r]; linarith only [hlx,hxr]
  have hr' := hu.trans_le hur
  have hx := hu.trans_le hlx
  have hv := hx.trans_le hxr
  have endpoint (t : ℝ) (ht : u ≤ t) (ht' : (t-r)^2 = (v-u)^2/4)
      (h : egf p t ≤ S * exp (b*t-d-s)) :
      exp (-(b*r) * log t) * egf p t ≤ S * exp (b*(r - r * log r)-d) := by
    have he := tangent_error hu hur ht
    rw [ht', show (v-u)^2/4/(2*u) = (v-u)^2/(8*u) by ring] at he
    apply le_trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    rw [mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he hb, hs])) (Nat.cast_nonneg _)
  have hc := (convexOn_tilt p 0 (b*r)).le_max_of_mem_Icc (Set.mem_univ (log u))
    (Set.mem_univ (log v)) ⟨log_le_log hu hlx, log_le_log hx hxr⟩
  simp only [exp_log hu, exp_log hx, exp_log hv] at hc
  have ht := hc.trans (max_le (endpoint u le_rfl (by dsimp [r]; ring) hl)
    (endpoint v (hlx.trans hxr) (by dsimp [r]; ring) hr))
  apply le_of_mul_le_mul_left _ (exp_pos (-(b*r) * log x))
  apply ht.trans
  rw [mul_left_comm (exp _), ← exp_add]
  have hlog := log_le_sub_one_of_pos (div_pos hx hr')
  rw [log_div hx.ne' hr'.ne'] at hlog
  have hlog' := mul_le_mul_of_nonneg_left hlog hr'.le
  rw [mul_sub r _ 1, mul_div_cancel₀ _ hr'.ne'] at hlog'
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hlog' hb])) (Nat.cast_nonneg _)

theorem egf_dilate (p : List ℕ) (k : ℕ) {u c : ℝ} (hu : 0 ≤ u) (hc : 1 ≤ c) :
    egf p (c * u) k ≤ c ^ p.length * egf p u k := by
  have hc' : 0 ≤ c := zero_le_one.trans hc
  induction p generalizing k with
  | nil => simp only [egf, mul_zero, le_refl]
  | cons a q ih =>
    simp only [egf, List.length_cons]
    calc
      _ ≤ c^(q.length + 1) * a + c*u / (k+1 : ℝ) * (c^q.length * egf q u (k+1)) := by
        apply add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hc))
        exact mul_le_mul_of_nonneg_left (ih _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem egf_tail (S : ℕ) (p : List ℕ) {u x b d : ℝ} (hu : 0 < u)
    (hn : p.length ≤ b * u) (h : egf p u ≤ S * exp (b * u - d))
    (hux : u ≤ x) : egf p x ≤ S * exp (b*x-d) := by
  have hc := (one_le_div hu).mpr hux
  have he : (x / u) ^ p.length ≤ exp (b * (x-u)) := by
    have hle : x / u ≤ exp (x / u - 1) := by
      simpa only [sub_add_cancel] using add_one_le_exp (x/u-1)
    have hpow := pow_le_pow_left₀ (zero_le_one.trans hc) hle p.length
    rw [← Real.exp_natCast_mul] at hpow
    apply hpow.trans
    apply exp_le_exp.mpr
    apply (mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hc)).trans_eq
    field_simp
  have hg := egf_dilate p 0 hu.le hc
  rw [div_mul_cancel₀ _ hu.ne'] at hg
  refine hg.trans ((mul_le_mul he h (egf_nonneg p hu.le _) (exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

end LiebAll.Cycles
