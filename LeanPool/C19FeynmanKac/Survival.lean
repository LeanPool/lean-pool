/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac.Comparison

/-! # Quantitative survival under killing -/

@[expose] public section

open Matrix

namespace C19FeynmanKac

noncomputable section

/-- A spatially constant potential makes every trial row have the same
survival weight. Thus each finite-length path payoff is an exact power. -/
theorem constant_potential_path_survival (L : ℕ) [NeZero L]
    (c rate : ℝ) (n : ℕ) (x : Site L) :
    pathPayoff (transition L (fun _ => c) rate) (fun _ => 1) n x =
      (1 - c / rate) ^ n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (∑ y, transition L (fun _ => c) rate x y *
      pathPayoff (transition L (fun _ => c) rate) (fun _ => 1) n y) = _
    simp_rw [ih]
    rw [← Finset.sum_mul, transition_row_sum]
    ring

/-- The Poisson mixture of a constant trial survival factor is the
ordinary exponential decay. This is an exact identity at finite lattice
size, independent of the number of coincident periodic destinations. -/
theorem constant_potential_exact_survival (L : ℕ) [NeZero L]
    (c : ℝ) {rate : ℝ} (hrate : rate ≠ 0) (t : ℝ) (x : Site L) :
    ((NormedSpace.exp (t • generator L (fun _ => c)) *ᵥ (fun _ => 1)) x) =
      Real.exp (-t * c) := by
  have hpath := periodic_feynman_kac_path L (fun _ => c) (fun _ => 1) hrate t x
  have hscalar := poisson_uniformization_hasSum (1 - c / rate : ℝ) (t * rate)
  have hscale : (t * rate) • ((1 - c / rate : ℝ) - 1) = -t * c := by
    change (t * rate) * ((1 - c / rate) - 1) = -t * c
    rw [div_eq_mul_inv]
    calc
      _ = -(t * c) * (rate * rate⁻¹) := by ring
      _ = -t * c := by rw [mul_inv_cancel₀ hrate, mul_one]; ring
  rw [hscale, ← Real.exp_eq_exp_ℝ] at hscalar
  have hterms :
      (fun n : ℕ => poissonWeight (t * rate) n *
        pathPayoff (transition L (fun _ => c) rate) (fun _ => 1) n x) =
      (fun n : ℕ => poissonWeight (t * rate) n • (1 - c / rate : ℝ) ^ n) := by
    funext n
    rw [constant_potential_path_survival]
    rfl
  rw [hterms] at hpath
  exact hpath.unique hscalar

/-- A uniform positive floor in a nonnegative static potential forces
survival no larger than the exponential associated with that floor. -/
theorem periodic_survival_le_exp (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t c : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hfloor : ∀ x, c ≤ V x)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (x : Site L) :
    ((NormedSpace.exp (t • generator L V) *ᵥ (fun _ => 1)) x) ≤
      Real.exp (-t * c) := by
  have hconst : ∀ y : Site L, 24 / 19 + c ≤ rate := by
    intro y
    linarith [hfloor y, hV y]
  have hmono := periodic_payoff_antitone_potential L
    (fun _ => c) V (fun _ => 1) hrate ht hconst hV hfloor
    (fun _ => zero_le_one) x
  rw [constant_potential_exact_survival L c hrate.ne' t x] at hmono
  exact hmono

/-- A uniform ceiling on the static killing rate gives a matching lower
exponential survival bound. No infinite-volume limit is needed. -/
theorem periodic_survival_ge_exp (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t c : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hceiling : ∀ x, V x ≤ c)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hc : 24 / 19 + c ≤ rate)
    (x : Site L) :
    Real.exp (-t * c) ≤
      ((NormedSpace.exp (t • generator L V) *ᵥ (fun _ => 1)) x) := by
  have hmono := periodic_payoff_antitone_potential L
    V (fun _ => c) (fun _ => 1) hrate ht hV
    (fun _ => hc) hceiling (fun _ => zero_le_one) x
  rw [constant_potential_exact_survival L c hrate.ne' t x] at hmono
  exact hmono

/-- Two-sided survival control by the actual spatial potential range.
The bounds remain valid when the periodic geometry identifies neighbors. -/
theorem periodic_survival_sandwich (L : ℕ) [NeZero L]
    (V : Site L → ℝ) {rate t lo hi : ℝ}
    (hrate : 0 < rate) (ht : 0 ≤ t)
    (hlo : ∀ x, lo ≤ V x) (hhi : ∀ x, V x ≤ hi)
    (hV : ∀ x, 24 / 19 + V x ≤ rate)
    (hhiRate : 24 / 19 + hi ≤ rate)
    (x : Site L) :
    Real.exp (-t * hi) ≤
      ((NormedSpace.exp (t • generator L V) *ᵥ (fun _ => 1)) x) ∧
      ((NormedSpace.exp (t • generator L V) *ᵥ (fun _ => 1)) x) ≤
        Real.exp (-t * lo) := by
  exact ⟨periodic_survival_ge_exp L V hrate ht hhi hV hhiRate x,
    periodic_survival_le_exp L V hrate ht hlo hV x⟩

end
end C19FeynmanKac
