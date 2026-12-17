/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ProductLaw

/-! # Exact periodization of an unbounded integer single-site law -/

@[expose] public section

namespace C200.Entropy.Pulse

/-- Mass on the full finite residue group induced by an arbitrary unbounded integer law. -/
noncomputable def periodMass (n : ℕ) (q : ℤ → ℝ) (r : U3.G n) : ℝ :=
  ∑' k : ℤ, if (k : U3.G n) = r then q k else 0

/-- Integer representative in [0,2^n) of the corresponding native residue. -/
def rep {n : ℕ} (r : U3.G n) : ℤ := r.val

/-- The sum of the mass restricted to one residue equals its periodized mass. -/
theorem periodMass_hasSum {n : ℕ} (q : ℤ → ℝ) (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1) (r : U3.G n) :
    HasSum (fun k : ℤ => if (k : U3.G n) = r then q k else 0) (periodMass n q r) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le (f := q) _ _ norm.summable <;> intro k <;> split <;> simp [h]

theorem period_nonneg {n : ℕ} {q : ℤ → ℝ} (h : ∀ k, 0 ≤ q k) (r : U3.G n) :
    0 ≤ periodMass n q r := by
  apply tsum_nonneg; intro k; split <;> simp [h]

/-- Exact normalization after reduction modulo the complete register, without any lost Gaussian
tails. -/
theorem period_one (n : ℕ) {q : ℤ → ℝ} (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1) :
    ∑ r, periodMass n q r = 1 := by
  classical
  have hh := hasSum_sum (s := Finset.univ) (fun (r : U3.G n) _ => periodMass_hasSum q h norm r)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hh
  exact hh.unique norm

/-- The single-site characteristic of the original, unbounded digit law. -/
noncomputable def infiniteMean (q : ℤ → ℝ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, (q k : ℂ) * circlePhase (t * (k : ℝ))

/-- Real dyadic phases have the same character on every lift of the same residue. -/
theorem phase_periodic {n j : ℕ} (hj : j ≤ n) (f : ℕ → ℤ) {k k' : ℤ}
    (same : (k : U3.G n) = (k' : U3.G n)) :
    circlePhase (phase f j * (k : ℝ)) = circlePhase (phase f j * (k' : ℝ)) := by
  obtain ⟨v, hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp same
  obtain ⟨a, ha⟩ := pow_dvd_pow (2 : ℤ) hj
  have hv' : (k' : ℝ) - (k : ℝ) = (2 : ℝ) ^ n * (v : ℝ) := by exact_mod_cast hv
  have ha' : (2 : ℝ) ^ n = (2 : ℝ) ^ j * (a : ℝ) := by exact_mod_cast ha
  have e : phase f j * (k' : ℝ) = phase f j * (k : ℝ) + ((numerator f j * a * v : ℤ) : ℝ) := by
    push_cast
    rw [← phase_scaled f j, ← sub_eq_iff_eq_add']
    rw [← mul_sub, hv', ha']; ring
  rw [e, circle_add, circle_int, mul_one]

/-- The finite residue alphabet gives exactly the original Fourier factor at every genuine
native forced phase, not merely an approximation that improves with a cutoff. -/
theorem period_mean {n j : ℕ} (hj : j ≤ n) (f : ℕ → ℤ) {q : ℤ → ℝ}
    (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1) :
    siteMean (rep (n := n)) (periodMass n q) (phase f j) = infiniteMean q (phase f j) := by
  classical
  let v := fun k : ℤ => circlePhase (phase f j * (k : ℝ))
  have hs (r : U3.G n) : HasSum
      (fun k : ℤ => ((if (k : U3.G n) = r then q k else 0 : ℝ) : ℂ) * v (rep r))
      ((periodMass n q r : ℂ) * v (rep r)) :=
    (Complex.hasSum_ofReal.mpr (periodMass_hasSum q h norm r)).mul_right _
  have hh := hasSum_sum (s := Finset.univ) (fun (r : U3.G n) _ => hs r)
  have eq (k : ℤ) : (∑ r : U3.G n, ((if (k : U3.G n) = r then q k else 0 : ℝ) : ℂ) * v (rep r)) =
                           (q k : ℂ) * v k := by
    have each (r : U3.G n) : ((if (k : U3.G n) = r then q k else 0 : ℝ) : ℂ) * v (rep r) =
        if (k : U3.G n) = r then (q k : ℂ) * v k else 0 := by
      split
      · rename_i e; subst r
        have z : ((rep (k : U3.G n) : ℤ) : U3.G n) = (k : U3.G n) := by
          simp [rep]
        rw [show v (rep (k : U3.G n)) = v k from phase_periodic hj f z]
      · simp
    simp_rw [each]; simp
  simp_rw [eq] at hh
  exact hh.tsum_eq.symm

/-- Actual C200 charge law of N iid unbounded integer digits: reduce the digits modulo 2^N
with exact fiber sums, then use the original U3.Q. -/
noncomputable def registerLaw (n : ℕ) (q : ℤ → ℝ) : U3.G n → ℝ := iidCharge n rep (periodMass n q)

/-- Normalized charge law, not an arbitrary assumed binary output. -/
theorem registerLaw_one (n : ℕ) {q : ℤ → ℝ} (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1) :
    ∑ g, registerLaw n q g = 1 := iidCharge_one n _ (period_one n h norm)

/-- Exact physical product identity for any independent integer digit law. -/
theorem register_character_product (n : ℕ) {q : ℤ → ℝ} (h : ∀ k, 0 ≤ q k) (norm : HasSum q 1)
    (f : ℕ → ℤ) : (∑ g : U3.G n, (registerLaw n q g : ℂ) * groupChar f g) =
       ∏ i : Fin n, infiniteMean q (phase f (i.val + 1)) := by
  rw [registerLaw, iid_character_product]
  apply Finset.prod_congr rfl; intro i _
  exact period_mean (by omega) _ h norm
end C200.Entropy.Pulse
