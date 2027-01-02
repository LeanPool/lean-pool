/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SphericalBand
public import LeanPool.Gichev.Extension.CompactRays

/-!
# The top angular frequency on a nonpolar latitude
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real
namespace AngularMode
open MvPolynomial Angular.Cartesian
open Angular (Coeff mode wave q base base_endpoint radialPart)
open scoped ContDiff
variable {k l n i : ℕ} {D : ℤ} {B : ℝ} {M : Data} {x r : ℝ}

lemma rad_analytic (n j : ℕ) : ContDiff ℝ ω (rad n j) := by
  have he : ContDiff ℝ ω (fun w : ℝ => (base (n - j) j).eval (cos w)) :=
    (poly_analytic _).comp contDiff_cos
  unfold rad factor
  exact (contDiff_sin.pow _).mul (he.div_const _)

lemma meridian (n : ℕ) (M : Data) (t : ℝ) : ContDiff ℝ ω (fun s => series n M s t) := by
  unfold series
  apply ContDiff.sum
  exact fun j _ => (rad_analytic n _).mul contDiff_const

lemma latitude (h : Band n M) (s : ℝ) : ContDiff ℝ ω (series n M s) := by
  unfold series
  apply ContDiff.sum
  intro j _
  obtain ⟨b, a, _, e⟩ := h.waves (j.val + 1)
  simp_rw [e]
  unfold rot;fun_prop

lemma top_poly (j : Fin n) (hj : j.val + 1 = n) (x : ℝ) :
    (q j).eval x ≠ 0 := by
  have hn : (q j).eval 1 ≠ 0 := base_endpoint _ _
  have E := Polynomial.eq_C_of_natDegree_eq_zero (show (q j).natDegree = 0 by
    rw [q, Angular.base_degree, hj, Nat.sub_self])
  rw [E, Polynomial.eval_C] at hn ⊢
  exact hn

/-- The nonzero top Fourier coefficient survives on every nonpolar latitude. -/
lemma top_keeps (hn : 0 < n) (h : Band n M) (hi : ∃ t, M n t ≠ 0)
    {s : ℝ} (hs : sin s ≠ 0) : ∃ t, series n M s t ≠ 0 := by
  obtain ⟨A, c⟩ := coeff_rep h
  let R := radialPart 1 (sin s) (cos s) (n:=n)
  let i : Fin n := ⟨n - 1, by omega⟩
  have e : i.val + 1 = n := Nat.sub_add_cancel hn
  have ne : R i ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) (top_poly i e _)
  have pd : 0 < Angular.diagonal (A i) (A i) (i.val + 1) := by
    obtain ⟨t, ht⟩ := hi
    rw [←e, c] at ht
    have H : (A i).a ≠ 0 ∨ (A i).b ≠ 0 := by
      by_contra! h
      simp [mode, h] at ht
    simp only [Angular.diagonal, Nat.succ_ne_zero,↓reduceIte]
    apply div_pos _ (by norm_num)
    rcases H with h|h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)
  have hp : 0 < ∑ j : Fin n, R j * R j * Angular.diagonal (A j) (A j) (j.val + 1) := by
    refine sum_pos' ?_ ⟨i, mem_univ _, mul_pos (mul_self_pos.mpr ne) pd⟩
    intro j _
    apply mul_nonneg (mul_self_nonneg _)
    simp only [Angular.diagonal, Nat.succ_ne_zero,↓reduceIte]
    exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by norm_num)
  rw [←Angular.wave_product] at hp
  by_contra! h0
  have hh (t) : wave A 1 R t = 0 := (radial_sum c s t).symm.trans (h0 t)
  simp [hh, Angular.average] at hp

end AngularMode
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
