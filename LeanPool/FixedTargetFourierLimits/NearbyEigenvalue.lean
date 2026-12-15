/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteSampleResidual
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! Nearby Eigenvalue for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix Polynomial Finset

namespace C153.NearbyEigenvalue

/-- A monic complex polynomial of positive degree has an actual root no farther
from a test point, in the degree-power sense, than its value at that point. -/
private theorem exists_root_power_distance_le_eval
    (p : ℂ[X]) (hp : p.Monic) (q : ℕ) (hq : 0 < q)
    (hdeg : p.natDegree = q) (T : ℂ) :
    ∃ μ : ℂ, p.IsRoot μ ∧ ‖μ - T‖ ^ q ≤ ‖p.eval T‖ := by
  have hcard : p.roots.card = q := (IsAlgClosed.card_roots_eq_natDegree (p := p)).trans hdeg
  have hne : p.roots ≠ 0 := by
    intro h
    simp [h] at hcard
    omega
  obtain ⟨μ₀, hμ₀⟩ := Multiset.exists_mem_of_ne_zero hne
  have hnonempty : p.roots.toFinset.Nonempty :=
    ⟨μ₀, Multiset.mem_toFinset.mpr hμ₀⟩
  obtain ⟨μ, hμ, hmin⟩ :=
    Finset.exists_min_image p.roots.toFinset (fun ξ : ℂ => ‖T - ξ‖₊) hnonempty
  have hminpow : ‖T - μ‖₊ ^ q ≤
      (p.roots.map fun ξ : ℂ => ‖T - ξ‖₊).prod := by
    rw [← hcard, ← Multiset.card_map (fun ξ : ℂ => ‖T - ξ‖₊) p.roots]
    apply Multiset.pow_card_le_prod
    intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.mp hx
    exact hmin ξ (Multiset.mem_toFinset.mpr hξ)
  have heval : ‖p.eval T‖₊ =
      (p.roots.map fun ξ : ℂ => ‖T - ξ‖₊).prod := by
    conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
      (IsAlgClosed.card_roots_eq_natDegree (p := p))]
    rw [Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Multiset.nnNorm_prod_map]
  have hreal : (‖T - μ‖₊ ^ q : NNReal) ≤ ‖p.eval T‖₊ := hminpow.trans heval.symm.le
  have hreal' : ‖T - μ‖ ^ q ≤ ‖p.eval T‖ := by
    exact_mod_cast hreal
  refine ⟨μ, (p.mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp hμ), ?_⟩
  simpa only [norm_sub_rev] using hreal'

/-- The DRE1 nearby-eigenvalue conclusion, explicitly conditional on its physical
sample-error and binomial coefficient premises. The witness is a genuine root of
the characteristic polynomial, with no branch labeling or eigenbasis hypothesis. -/
theorem physical_nearby_eigenvalue_of_coeff_bound {q R : ℕ} (hq : 0 < q)
    (m : C153.FiniteSampleCH.Model q R) (z T : ℂ) (e : ℝ) (he : 0 ≤ e)
    (hcoeff : ∀ n ∈ Finset.range (q + 1),
      ‖(NormedSpace.exp (m.tilted z)).charpoly.coeff n‖ ≤ (q.choose n : ℝ))
    (happrox : ∀ n ∈ Finset.range (q + 1), n ≠ 0 →
      ‖T ^ n - m.endpoint z n‖ ≤ e) :
    ∃ μ : ℂ, (NormedSpace.exp (m.tilted z)).charpoly.IsRoot μ ∧
      ‖μ - T‖ ^ q ≤ ((2 : ℝ) ^ q - 1) * e := by
  let M := NormedSpace.exp (m.tilted z)
  obtain ⟨μ, hroot, hpow⟩ := exists_root_power_distance_le_eval
    M.charpoly (Matrix.charpoly_monic M) q hq
    (by simp [Matrix.charpoly_natDegree_eq_dim]) T
  refine ⟨μ, hroot, hpow.trans ?_⟩
  simpa only [Matrix.eval_charpoly] using
    C153.FiniteSampleResidual.physical_sample_residual_of_coeff_bound
      m z T e he hcoeff happrox


end C153.NearbyEigenvalue
