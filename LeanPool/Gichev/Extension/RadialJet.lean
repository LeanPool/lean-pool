/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.SharpSphere
public import LeanPool.Gichev.Three.FixedForms

/-!
# Radial expansions and leading terms of angular modes
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
/-- A real angular profile for each nonnegative frequency. -/
abbrev Data := ℕ → ℝ → ℝ
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

/-- Radial polynomial evaluated at the cosine and normalized by its value at one. -/
def factor (n j : ℕ) (s : ℝ) :=
  (base (n - j) j).eval (cos s) / (base (n - j) j).eval 1

/-- Radial factor of the mode of order `j` in degree `n`. -/
def rad (n j : ℕ) (s : ℝ) := sin s ^ j * factor n j s

/-- Sum of the modes of frequencies one through `n` with their radial factors. -/
def series (n : ℕ) (M : Data) (s t : ℝ) :=
  ∑ j : Fin n, rad n (j.val + 1) s * M (j.val + 1) t

/-- A family of angular waves supported on frequencies one through `n`. -/
structure Band (n : ℕ) (M : Data) : Prop where
  waves : ∀ j, Wave j (M j)
  start : ∀ t, M 0 t = 0
  stop : ∀ j > n, ∀ t, M j t = 0

/-- All lower modes vanish and the mode at `l` has coefficient `C`. -/
def Initial (M : Data) (l : ℕ) (C : ℂ) :=
  (∀ i < l, ∀ t, M i t = 0) ∧ (∀ t, M l t = piece l C (phase t))

lemma factor_origin (n j : ℕ) : factor n j 0 = 1 := by
  rw [factor, cos_zero, div_self (base_endpoint _ _)]

lemma factor_cont (n j : ℕ) : Continuous (factor n j) :=
  ((base (n - j) j).continuous.comp continuous_cos).div_const _

lemma rad_positive (n j : ℕ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < rad n j s := by
  have t := (factor_cont n j).continuousAt (x:=0)
  rw [ContinuousAt, factor_origin] at t
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds pi_pos).filter_mono nhdsWithin_le_nhds,
    (t.eventually (eventually_gt_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds] with s h u p
  exact mul_pos (pow_pos (sin_pos_of_pos_of_lt_pi h u) _) p

lemma rad_ratio (n j : ℕ) : Tendsto (fun s => rad n j s / s ^ j)
    (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => sin s / s) (𝓝[>] 0) (𝓝 1) := by
    have H := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_sin 0)
    simpa [div_eq_inv_mul, smul_eq_mul] using H.mono_left (nhdsGT_le_nhdsNE 0)
  have T := (h.pow j).mul ((factor_cont n j).continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  simpa only [one_pow, factor_origin, one_mul, rad, div_pow, div_mul_eq_mul_div] using T

lemma mode_limit (n : ℕ) (a : ℝ) (hi : i ≤ k) :
    Tendsto (fun s => rad n k s * a / s ^ i) (𝓝[>] (0 : ℝ)) (𝓝 (if k = i then a else 0)) := by
  by_cases e : k = i
  · subst k
    simpa only [ite_true, one_mul, div_mul_eq_mul_div] using (rad_ratio n i).mul_const a
  rw [ite_eq_right e]
  have h := (rad_ratio n k).mul (highPower a (lt_of_le_of_ne hi (Ne.symm e)))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have sp : 0 < s := hs
  field_simp

lemma series_limit (n : ℕ) (M : Data) (i : ℕ) (x : ℝ)
    (lo : 0 < i) (hi : i ≤ n) (van : ∀ j < i, M j x = 0) :
    Tendsto (fun s => series n M s x / s ^ i) (𝓝[>] (0 : ℝ)) (𝓝 (M i x)) := by
  let L (j : Fin n) := if j.val + 1 = i then M (j.val + 1) x else 0
  have h (j : Fin n) : Tendsto (fun s => rad n (j.val + 1) s * M (j.val + 1) x / s ^ i)
      (𝓝[>] (0 : ℝ)) (𝓝 (L j)) := by
    rcases lt_or_ge (j.val + 1) i with h|h
    · simp [van _ h, L, h.ne]
    exact mode_limit n _ h
  let j : Fin n := ⟨i - 1, by omega⟩
  have e : j.val + 1 = i := by unfold j; simp [Nat.sub_add_cancel lo]
  have sum : ∑ j : Fin n, L j = M i x := by
    rw [sum_eq_single j]
    · simp [L, e]
    · intro a _ ne
      have hh : a.val + 1 ≠ i := by omega
      simp [L, hh]
    simp
  have T := tendsto_finsetSum univ (fun j _ => h j)
  rw [sum] at T
  simpa only [series, sum_div] using T

lemma Band.first (h : Band n M) (hx : First M x i) :
    Tendsto (fun s => series n M s x / s ^ i) (𝓝[>] (0 : ℝ)) (𝓝 (M i x)) := by
  exact series_limit n M i x (Nat.pos_of_ne_zero (fun e => hx.1 (e.symm ▸ h.start x)))
    (le_of_not_gt fun e => hx.1 (h.stop _ e _)) hx.2

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
