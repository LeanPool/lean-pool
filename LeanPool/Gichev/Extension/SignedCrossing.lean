/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.WaveIncrement
public import LeanPool.Gichev.Three.Transport
public import LeanPool.Gichev.Three.Rays

/-!
# The signed crossing formula for a periodic trace
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

/-- An exact crossing formula, including a crossing at the base point.
    Only the vertical coordinate needs to be continuous. -/
theorem crossing {k : ℕ} {V : ℝ → ℝ} {D : ℤ} (hk : 0 < k) (v : Loop V)
    (hw : Winds (w (sn k) V) D) :
    (D : ℝ) * 2 = - ∑ j ∈ range (2 * k), (-1 : ℝ) ^ j * sgn (V (ray k j)) := by
  let f := w (sn k) V
  have cf : Continuous f := joined_cont (by unfold sn; fun_prop) (v.1.comp (by fun_prop))
  obtain ⟨nz, a, ca, hd, ha⟩ := hw
  let b (j : ℕ) := (-1 : ℝ) ^ j * sgn (V (ray k j))
  have kn : 0 < (k : ℝ) := by exact_mod_cast hk
  have E (j : ℕ) (hj : j ≤ 2 * k) : ∀ t : I, (t : ℝ) = j / (2 * (k : ℝ)) →
      a t - a 0 = (b 0 - b j - 2*∑ i ∈ range j, b i) * (π / 2) := by
    induction j with
    | zero =>
      intro t ht
      rw [show t = 0 by ext; simpa using ht]
      simp
    | succ j ih =>
      intro t ht
      let S : I → I := fun u => ⟨((j : ℝ) + u) / (2 * k), by
        constructor
        · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1) (by positivity)
        · rw [div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ)), one_mul]
          exact (add_le_add_right u.property.2 _).trans (by exact_mod_cast hj)⟩
      have cs : Continuous S := by unfold S; fun_prop
      have ev (u : I) : (f (S u)).re = (-1 : ℝ) ^ j * sin (π * u) := by
        change sin (k * (2 * π * (((j : ℝ) + u) / (2 * k)))) = _
        rw [show k * (2 * π * (((j : ℝ) + u) / (2 * k))) = π * u + j * π by field_simp; ring,
          sin_add_nat_mul_pi]
      have h (u : I) : 0 ≤ (-1 : ℝ) ^ j * (f (S u)).re := by
        rw [ev, ←mul_assoc]
        apply mul_nonneg (mul_self_nonneg _)
        apply sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le u.property.1)
        exact (mul_le_mul_of_nonneg_left u.property.2 pi_pos.le).trans (mul_one π).le
      have E0 : (f (S 0)).im = V (ray k j) := by
        simp [f, w, S, ray]; congr 1; field_simp
      have E1 : (f (S 1)).im = V (ray k (j + 1)) := by
        simp [f, w, S, ray]; congr 1; field_simp
      have δ := wave_delta (cf.comp cs) (ca.comp cs) (fun u => nz (S u))
        (fun u => ha (S u)) j h (by simp [ev]) (by simp [ev])
      simp only [Function.comp_apply, E0, E1] at δ
      have δ' : a (S 1) - a (S 0) = -(b j + b (j + 1)) * (π / 2) := by
        rw [δ]; unfold b; rw [pow_succ]; ring
      have prev := ih (by omega) (S 0) (by simp [S])
      rw [show t = S 1 by ext; simpa [S] using ht, sum_range_succ]
      linear_combination prev + δ'
  have e : b (2 * k) = b 0 := by
    have hh : ray k (2 * k) = 2 * π := by unfold ray; push_cast; field_simp
    dsimp only [b]
    rw [hh, v.2, pow_mul]
    simp [ray]
  have h := E (2 * k) le_rfl 1 (by push_cast; rw [div_self (by positivity)])
  rw [hd, e] at h
  apply mul_right_cancel₀ pi_pos.ne'
  change (D : ℝ) * 2 * π = -(∑ i ∈ range (2 * k), b i) * π
  linear_combination h

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
