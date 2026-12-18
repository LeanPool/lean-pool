/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.LoopBudget

/-!
# Removing one lifted central coefficient

After dividing by the full lift power, unequal products give a rational
approximation at every vertex. The denominator separation estimate then
identifies every prescribed integer, preserving the original real error.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {d N M l : ℕ} {H U : ℝ} {z : ι → ℝ} {τ : ι → ℤ}

/-- Coefficient corrected by a vertex offset and divided by `M ^ d`. -/
def normalizedCoeff (M d : ℕ) (z : ι → ℝ) (τ : ι → ℤ) (x : ι) : ℝ :=
  (z x + τ x) / (M : ℝ) ^ d

/-- Discrepancy of the scaled endpoint coefficients from the integer edge correction. -/
def congruenceError (d : ℕ) (z : ι → ℝ) (x y : ι) (p q : ℕ) (c : ℤ) : ℝ :=
  (q : ℝ) ^ d * z x - (p : ℝ) ^ d * z y - c

/-- The vertex offsets make the corrected edge coefficient divisible by `M ^ d`. -/
def CorrectedFactor (M d : ℕ) (τ : ι → ℤ) (x y : ι) (p q : ℕ) (c : ℤ) : Prop :=
  (M : ℤ) ^ d ∣ c + (q : ℤ) ^ d * τ x - (p : ℤ) ^ d * τ y

omit [DecidableEq ι] in
theorem corrected_factor_eq {x y : ι} {p q : ℕ} {c : ℤ}
    (hc : CorrectedFactor M d τ x y p q c) (hM : 0 < (M : ℝ) ^ d) (z : ι → ℝ) :
    ∃ m : ℤ,
      (q : ℝ) ^ d * normalizedCoeff M d z τ x - (p : ℝ) ^ d * normalizedCoeff M d z τ y - m =
      congruenceError d z x y p q c / (M : ℝ) ^ d := by
  obtain ⟨m, hm⟩ := hc
  refine ⟨m, ?_⟩
  have hmr : (c : ℝ) + (q : ℝ) ^ d * τ x - (p : ℝ) ^ d * τ y = (M : ℝ) ^ d * m := by
    exact_mod_cast hm
  rw [normalizedCoeff, normalizedCoeff, congruenceError, ← mul_div_assoc, ← mul_div_assoc,
    ← sub_div, sub_eq_iff_eq_add, div_eq_iff hM.ne', add_mul, div_mul_cancel₀ _ hM.ne']
  linear_combination hmr

/-- All prescribed integers for this coefficient lift exactly. A single
rational choice per vertex works even when an edge has several labels. -/
theorem LoopBudget.clear_one (h : LoopBudget E P V N M l U H)
    (hd₀ : 0 < d) (hd : d ≤ N)
    (he : ∀ ⦃x y p q⦄, (p, q) ∈ E x y →
      ∃ c : ℤ, CorrectedFactor M d τ x y p q c ∧ |congruenceError d z x y p q c| ≤ H) :
    ∃ β : ι → ℝ, (∀ x ∈ V, |β x| ≤ residueBound l U H) ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ ⦃p q⦄, (p, q) ∈ E x y →
        ∀ c : ℤ, CorrectedFactor M d τ x y p q c → |congruenceError d z x y p q c| ≤ H →
        (q : ℝ) ^ d * β x - (p : ℝ) ^ d * β y = congruenceError d z x y p q c := by
  obtain ⟨hM, huniq, hs⟩ := h.small hd₀
  let φ := normalizedCoeff M d z τ
  let ε := H / (M : ℝ) ^ d
  have hε : 0 ≤ ε := div_nonneg h.scale hM.le
  have hφ : Phase E φ d ε := by
    intro x y p q hpq
    obtain ⟨c, hc, hbound⟩ := he hpq
    obtain ⟨m, hm⟩ := corrected_factor_eq hc hM z
    refine ⟨m, ?_⟩
    unfold φ
    rw [hm, abs_div, abs_of_pos hM]
    exact div_le_div_of_nonneg_right hbound hM.le
  have hwalk : ∀ x, ∃ a : ℚ, x ∈ V → (a.den : ℝ) ≤ loopBound l U ∧
      |φ x - (a : ℝ)| ≤ 2 * l * loopBound l U * ε := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨a, ha⟩ := rational_of_walks h.labels hφ hd₀ hε h.first (h.label_power hd)
        h.degree h.size hx
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hh => (hx hh).elim⟩
  choose a ha using hwalk
  obtain ⟨hExact, hReal⟩ := split_edges h.labels hφ hε (zero_le_one.trans h.first)
    (h.label_power hd) (fun x hx => ha x hx) hs
  refine ⟨fun x => (φ x - a x) * (M : ℝ) ^ d, ?_, ?_⟩
  · intro x hx
    rw [abs_mul, abs_of_pos hM]
    refine (mul_le_mul_of_nonneg_right (ha x hx).2 hM.le).trans (le_of_eq ?_)
    rw [mul_assoc, show ε * (M : ℝ) ^ d = H from div_mul_cancel₀ _ hM.ne']
    rfl
  · intro x hx y hy p q hpq c hc hbound
    obtain ⟨m, hm⟩ := corrected_factor_eq hc hM z
    have hm' : (q : ℝ) ^ d * φ x - (p : ℝ) ^ d * φ y - m =
        congruenceError d z x y p q c / (M : ℝ) ^ d := hm
    have ha' : |(q : ℝ) ^ d * φ x - (p : ℝ) ^ d * φ y - m| ≤ ε := by
      rw [hm', abs_div, abs_of_pos hM]
      exact div_le_div_of_nonneg_right hbound hM.le
    have hb := prescribed_integer ha' (hExact hx hy hpq)
      (by convert hReal hx hy hpq using 2; ring) huniq
    rw [← mul_assoc, ← mul_assoc ((p : ℝ) ^ d), ← sub_mul,
      show (q : ℝ) ^ d * (φ x - a x) - (p : ℝ) ^ d * (φ y - a y) =
        (q : ℝ) ^ d * φ x - (p : ℝ) ^ d * φ y - m by rw [← hb]; ring,
      hm', div_mul_cancel₀ _ hM.ne']

end Chowla.PrimeTwist.Spectrum
