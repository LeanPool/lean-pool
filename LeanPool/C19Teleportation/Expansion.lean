/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Resolution

/-! # Contracting and rebuilding a three-spin table -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

/-- Sender indices first. The last index belongs to the receiver. -/
abbrev Triple := Fin 2 → Fin 2 → Fin 2 → ℂ

/-- Fix the receiver index before resolving the sender indices. -/
def slice (T : Triple) (k : Fin 2) : Coeff := fun i j => T i j k

/-- Attach the input column to the shared pair without conjugating either. -/
def attach (v : UniformCell2) (R : Coeff) : Triple := fun i j k => v i * R j k

/-- Unnormalized receiver column obtained by contracting two sender indices. -/
def project (z : ℂ) (T : Triple) (a : Fin 4) : UniformCell2 :=
  fun k => analyze z (slice T k) a

/-- Reassemble all three indices. -/
def assemble (z : ℂ) (U : Fin 4 → UniformCell2) : Triple :=
  fun i j k => ∑ a, bell z a i j * U a k

theorem expansion {z : ℂ} (hz : balanced z) (T : Triple) :
    assemble z (project z T) = T := by
  funext i j k
  exact congrFun (congrFun (completeness hz (slice T k)) i) j

theorem project_assemble {z : ℂ} (hz : balanced z) (U : Fin 4 → UniformCell2) :
    project z (assemble z U) = U := by
  funext a k
  exact congrFun (uniqueness hz (fun b => U b k)) a

theorem only_expansion {z : ℂ} (hz : balanced z) (T : Triple)
    (U : Fin 4 → UniformCell2) : assemble z U = T ↔ U = project z T := by
  constructor
  · intro h
    rw [← h, project_assemble hz]
  · intro h
    rw [h, expansion hz]

theorem project_energy {z : ℂ} (hz : balanced z) (T : Triple) :
    (∑ a, ∑ k, Complex.normSq (project z T a k)) =
      ∑ k, ∑ i, ∑ j, Complex.normSq (T i j k) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => energy hz (slice T k)

/-- The analysis and resource phases may be chosen independently. -/
def branch (z y : ℂ) (v : UniformCell2) : Fin 4 → UniformCell2 :=
  project z (attach v (pair y))

theorem branch_at (z y : ℂ) (v : UniformCell2) (a : Fin 4) (k : Fin 2) :
    branch z y v a k = ∑ i, ∑ j, conj (bell z a i j) * (v i * pair y j k) :=
  rfl

theorem branch_linear (z y : ℂ) (v u : UniformCell2) (c : ℂ) (a : Fin 4) :
    branch z y (c • v + u) a = c • branch z y v a + branch z y u a := by
  funext k
  simp only [branch_at, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- Each formula is evaluated from the contraction. The idle branch has
the opposite sign because the alternating real matrix squares to minus identity. -/
theorem four_columns (z y : ℂ) (v : UniformCell2) :
    branch z y v 0 = (-(conj z * y)) • v ∧
    branch z y v 1 = (conj z * y) • ![I * v 0, -I * v 1] ∧
    branch z y v 2 = (conj z * y) • ![-v 1, v 0] ∧
    branch z y v 3 = (conj z * y) • ![-I * v 1, -I * v 0] := by
  obtain ⟨a, b, c, d⟩ := tables z
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;>
    simp [branch_at, Fin.sum_univ_two, a, b, c, d, pair] <;> ring

/-- Single formula for all branch columns, with the resource phase retained. -/
theorem factor (z y : ℂ) (v : UniformCell2) (a : Fin 4) :
    branch z y v a = (if a = 0 then -(conj z * y) else conj z * y) • rotor a v := by
  obtain ⟨e, f, g, h⟩ := four_columns z y v
  obtain ⟨r, s, t, u⟩ := turns v
  fin_cases a <;> simp [e, f, g, h, r, s, t, u]

/-- The teleportation identity before any conditioning or message. -/
theorem decomposition {z : ℂ} (hz : balanced z) (y : ℂ) (v : UniformCell2)
    (i j k : Fin 2) :
    v i * pair y j k =
      ∑ a, bell z a i j *
        ((if a = 0 then -(conj z * y) else conj z * y) * rotor a v k) := by
  have h := congrFun (congrFun (congrFun (expansion hz (attach v (pair y))) i) j) k
  change (∑ a, bell z a i j * branch z y v a k) = v i * pair y j k at h
  simpa only [factor, Pi.smul_apply, smul_eq_mul] using h.symm

end C19Teleportation
