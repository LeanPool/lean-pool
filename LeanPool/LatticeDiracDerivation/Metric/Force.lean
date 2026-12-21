/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Spatial

/-! # Transverse force on neighboring fields -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type} [Fintype S]

/-- Force on the two fields in the longitudinal and transverse components retained by `fields`. -/
def push (G : C19Lattice S) (r p u v : S → ℂ) : State S :=
  let j := lap G (area r p u v)
  let A := fun i => (loadR (r i) (p i) (u i) (v i) : ℂ)
  let B := fun i => (loadP (r i) (p i) (u i) (v i) : ℂ)
  fields (fun i => lap G r i - j i * star (v i) / 361 - A i * r i)
    (fun i => j i * star (u i) / 361 - B i * p i)
    (fun i => lap G u i + j i * star (p i) / 361 - A i * u i)
    (fun i => -j i * star (r i) / 361 - B i * v i)

/-- Negative real pairing of the force and a state variation, summed over lattice sites. -/
def pairing (s d : State S) :=
  ∑ i, -(c3RealPair (s.chi i) (d.chi i) + c3RealPair (s.psi i) (d.psi i))

theorem gradient (G : C19Lattice S) (r p u v : S → ℂ) (d : State S) :
    substratePotentialFirstVariation 19 (fields r p u v) d (c19Bond G) =
    pairing (push G r p u v) d := by
  unfold substratePotentialFirstVariation pairing
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp only [split_bonds, Finset.sum_add_distrib, ← Finset.sum_div, parts]
  rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [split_site]
  simp [push, fields, c3RealPair, Fin.sum_univ_succ, alter, dotC, Complex.mul_re,
    Complex.mul_im, div_eq_mul_inv]
  ring

theorem at_probe (x : S) (k : Fin 3) (f : S → C3) (z : ℂ) :
    (∑ i, c3RealPair (f i) (probe x k z i)) = dotC (f x k) z := by
  classical
  rw [Finset.sum_eq_single x]
  · unfold c3RealPair
    rw [Finset.sum_eq_single k]
    · simp [probe, dotC]
    · intro j _ hj
      simp [probe, hj]
    · simp
  · intro j _ hj
    simp [probe, hj, c3RealPair]
  · simp

theorem native (G : C19Lattice S) (r p u v : S → ℂ) :
    acceleration (fields r p u v) (c19Bond G) = push G r p u v := by
  have h (f : S → C3) (x : S) (k : Fin 3) (z : ℂ) :
      (∑ i, c3RealPair (f i) (probe x k z i)) = dotC (f x k) z := at_probe x k f z
  have zero (f : C3) : c3RealPair f 0 = 0 := by simp [c3RealPair]
  have e (z : ℂ) : (⟨dotC z 1, dotC z Complex.I⟩ : ℂ) = z := by
    apply Complex.ext <;> simp [dotC]
  unfold acceleration
  conv => rhs; rw [show push G r p u v =
    (⟨(push G r p u v).psi, (push G r p u v).chi⟩ : State S) from rfl]
  congr 1 <;> funext x i <;>
    simp only [force, gradient, pairing, Pi.zero_apply, zero, add_zero, zero_add,
      Finset.sum_neg_distrib, neg_neg, h, e]

end
end LeanMetric
