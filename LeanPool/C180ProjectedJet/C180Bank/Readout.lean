/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180Bank.Haar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Exact isolated-reference power and reality of a conjugate-paired Fourier tone. -/

@[expose] public section
noncomputable section
open Finset AddMonoidAlgebra Complex
open scoped ComplexConjugate
namespace C180.Bank

theorem line_power {ι : Type*} [Fintype ι] (k : Lattice ι) (c : ℂ) (k0 : k ≠ 0) :
    average ((physical (AddMonoidHom.id _) (tone k c)) ^ 2) =
      ((2 * Complex.normSq c : ℝ) : ℂ) := by
  have e : k + k ≠ 0 := by
    intro e
    apply k0
    funext i
    have h := congrFun e i
    change k i + k i = 0 at h
    change k i = 0
    omega
  have f : -k + -k ≠ 0 := by
    rwa [←neg_add, neg_ne_zero]
  rw [←map_pow, physical_mean (AddMonoidHom.id (Lattice ι)) (fun _ _ e => e)]
  have eq : (tone k c) ^ 2 = single (k + k) (c * c) + single 0 (c * conj c) +
      single 0 (conj c * c) + single (-k + -k) (conj c * conj c) := by
    simp only [pow_two, tone, add_mul, mul_add, single_mul_single, add_neg_cancel, neg_add_cancel]
    abel
  have st (l : Lattice ι) (a : ℂ) : meanTerm (single l a) = if l = 0 then a else 0 := by
    classical
    change (single l a).coeff 0 = _
    rw [coeff_single, Finsupp.single_apply]
    simp [eq_comm]
  rw [eq]
  simp only [map_add, st, ite_eq_right e, ite_eq_right f, ite_true, zero_add, add_zero,
    Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.normSq_eq_conj_mul_self]
  ring

theorem reflected_mode {ι : Type*} [Fintype ι] (k : Lattice ι) (x : Torus ι) :
    monomial (-k) x = conj (monomial k x) := by
  change (∏ i : ι, AddCircle.fourier (-(k i)) (x i)) =
    conj (∏ i : ι, AddCircle.fourier (k i) (x i))
  simp only [map_prod, AddCircle.fourier_neg]

theorem actual_tone_real {ι : Type*} [Fintype ι] (k : Lattice ι) (c : ℂ) (x : Torus ι) :
    (physical (AddMonoidHom.id _) (tone k c) x).im = 0 := by
  unfold tone
  rw [map_add, physical_single, physical_single]
  change (c * monomial k x + conj c * monomial (-k) x).im = 0
  rw [reflected_mode, ←map_mul, two_conjugate_re]
  rfl

end C180.Bank
