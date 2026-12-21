/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Transfer
public import LeanPool.OrdinaryChowla.Freeze.Maps
public import LeanPool.OrdinaryChowla.Freeze.Grid
public import LeanPool.OrdinaryChowla.LocalLift.Families
public import LeanPool.OrdinaryChowla.Direct.Projection
public import LeanPool.OrdinaryChowla.OrbitNet.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Time-dependent maps between native orbit problems -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e q t N M : ℕ} {U V : ℝ}
  (E : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L) (hι : ∀ j x, x ∈ E.filtration.layer j → ι x ∈ D.filtration.layer j)

/-- Coordinates of the polynomial orbit in the adapted filtration. -/
abbrev orbitCoord (a : Transport.Orbit D.filtration.realification) : Poly D :=
  D.filtration.realification.polynomialOrbitCoordinates wt a

/-- Maps of controlled distortion realizing the translated projection on orbit points. -/
def Pullback (N t M : ℕ) (a r : Transport.Orbit D.filtration.realification) : Prop :=
  ∃ φ : ℕ → E.Space → D.Space,
    (letI := D.metricSpace
     letI := E.metricSpace
     LocalLift.Distortion N t M dist dist φ) ∧
    ∀ u : Transport.Orbit E.filtration.realification, ∀ n < N,
      φ n (OrbitNet.point E.filtration.realification E.realLattice u n) =
        OrbitNet.point D.filtration.realification D.realLattice
          (a * Direct.projectOrbit E.filtration D.filtration ι hι u * r) n

theorem pullback_of_maps (a r : Transport.Orbit D.filtration.realification)
    (hN : 0 < N) (hu : U ≤ M) (hv : V ≤ M)
    (hm : Maps E D ι q U V)
    (hs : ∀ n < N, Bounded D (valAt D n (orbitCoord D a)) U)
    (hd : ∀ x < N, ∀ y < N, ∀ δ : ℝ, 0 ≤ δ → |(x : ℝ) - y| ≤ N * δ →
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      dist (valAt D x (orbitCoord D a)) (valAt D y (orbitCoord D a)) ≤ U * δ)
    (hr : D.filtration.PolynomialRationalGrid D.basis wt q (orbitCoord D r))
    (ht : ∀ n m : ℕ, n%t = m%t → (QuotientGroup.mk (valAt D n (orbitCoord D r)) : D.Space) =
      QuotientGroup.mk (valAt D m (orbitCoord D r))) :
    Pullback E D ι hι N t M a r := by
  classical
  let A := fun n => valAt D n (orbitCoord D a)
  let R := fun n => valAt D n (orbitCoord D r)
  let := D.metricSpace
  let := E.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hf (n : ℕ) : ∃ f : E.Space → D.Space,
      (∀ x y, dist (f x) (f y) ≤ V * dist x y) ∧
      ∀ z : E.RealGroup, f (QuotientGroup.mk z) =
        QuotientGroup.mk (A (n%N) * incl E D ι z * R (n%N)) :=
    hm _ _ (hs _ (Nat.mod_lt n hN)) (grid_value hr _)
  choose φ hφ hread using hf
  have he (n : ℕ) (hn : n < N) (z : E.RealGroup) :
      φ n (QuotientGroup.mk z) = QuotientGroup.mk (A n * incl E D ι z * R n) := by
    simpa only [Nat.mod_eq_of_lt hn] using hread n z
  refine ⟨φ, ?_, ?_⟩
  · intro n hn m hmn hnm x y
    let δ := |(n : ℝ) / N - (m : ℝ) / N|
    have hδ : 0 ≤ δ := abs_nonneg _
    have heq : |(n : ℝ) - m| ≤ N * δ := by
      have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      unfold δ
      rw [← sub_div, abs_div, abs_of_pos hN', mul_div_cancel₀ _ hN'.ne']
    have htime : dist (φ n x) (φ m x) ≤ U * δ := by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective x
      rw [he n hn, he m hmn]
      exact (dist_change D _ _ _ _ _ (ht n m hnm)).trans (hd _ hn _ hmn δ hδ heq)
    refine (dist_triangle _ (φ m x) _).trans ?_
    rw [mul_add]
    exact add_le_add (htime.trans (mul_le_mul_of_nonneg_right hu hδ))
      ((hφ _ x y).trans (mul_le_mul_of_nonneg_right hv dist_nonneg))
  · intro u n hn
    unfold OrbitNet.point
    rw [he n hn, map_mul, map_mul, Direct.projectOrbit_eval]
    rfl

end Chowla.Freeze
