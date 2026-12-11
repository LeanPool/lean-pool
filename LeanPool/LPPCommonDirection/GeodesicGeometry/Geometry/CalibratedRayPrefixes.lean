/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.ArrowCalibration
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.GeodesicSegments
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay
import Lean.Elab.Tactic.Omega

/-!
# Finite prefixes of calibrated rays

Every finite segment of an up-right ray can be represented as a finite path. Calibration then
makes each segment maximizing, as in Lemma 4.1(a) of arXiv:1510.00860v1 and Section 2.3 of
arXiv:1908.09040v3.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann

namespace LPP.GeodesicGeometry

/-- Encode any finite portion of an up-right ray as a finite path. This helper supplies
the finite paths to which Lemma 4.1(a) of arXiv:1510.00860v1 applies. -/
theorem exists_upRightRay_segment_path
    (π : ℕ → Lattice) (hRay : IsUpRightRay π)
    (m N : ℕ) :
    ∃ (d : ℕ × ℕ) (p : LPPDifferentiability.Path (π m) d),
      d.1 + d.2 = N ∧
      ∀ k : Fin (d.1 + d.2 + 1),
        p.vertex k = π (m + k.val) := by
  -- The ray's coordinatewise monotonicity gives its natural displacement.
  have hIndex : m ≤ m + N := by omega
  have hOrdered : π m ≤ π (m + N) := hRay.monotone hIndex
  let d : ℕ × ℕ := natDisplacement (π m) (π (m + N))
  have hDisplacement :
      π m + ((d.1 : ℤ), (d.2 : ℤ)) = π (m + N) := by
    simpa [d] using
      (add_cast_natDisplacement (π m) (π (m + N)) hOrdered)
  have hFirst : (d.1 : ℤ) = (π (m + N)).1 - (π m).1 := by
    dsimp [d, natDisplacement]
    exact Int.toNat_of_nonneg (by have := hOrdered.1; omega)
  have hSecond : (d.2 : ℤ) = (π (m + N)).2 - (π m).2 := by
    dsimp [d, natDisplacement]
    exact Int.toNat_of_nonneg (by have := hOrdered.2; omega)
  -- The absolute level identity shows that the two displacements total N.
  have hLengthCast : ((d.1 + d.2 : ℕ) : ℤ) = (N : ℤ) := by
    have hEnd := hRay.level (m + N)
    have hStart := hRay.level m
    simp only [Nat.cast_add] at hEnd
    simp only [Nat.cast_add]
    rw [hFirst, hSecond]
    omega
  have hLength : d.1 + d.2 = N := by omega
  -- The trace inherits each unit step from the ray and has the required end.
  let p : LPPDifferentiability.Path (π m) d :=
    { vertex := fun k => π (m + k.val)
      start := by simp
      finish := by
        change π (m + (d.1 + d.2)) =
          π m + ((d.1 : ℤ), (d.2 : ℤ))
        rw [hLength]
        exact hDisplacement.symm
      step := by
        intro k
        simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using
          hRay (m + k.val) }
  refine ⟨d, p, hLength, ?_⟩
  intro k
  rfl

/-- Package all rooted prefixes of a calibrated up-right ray as calibrated
finite paths. This is the prefix form of the argument in Lemma 4.1(a) of arXiv:1510.00860v1. -/
theorem exists_calibrated_upRightRay_prefixes
    (ω : Environment) (F : Lattice → Lattice → ℝ)
    (x : Lattice) (π : ℕ → Lattice)
    (hStart : π 0 = x) (hRay : IsUpRightRay π)
    (hCal : ∀ n : ℕ, F (π n) (π (n + 1)) = ω (π n)) :
    ∃ d : ℕ → ℕ × ℕ,
      (∀ n, (d n).1 + (d n).2 = n) ∧
      (∀ n, π n = x + (((d n).1 : ℤ), ((d n).2 : ℤ))) ∧
      ∃ p : (n : ℕ) → LPPDifferentiability.Path x (d n),
        (∀ n, ∀ k : Fin ((d n).1 + (d n).2 + 1),
          (p n).vertex k = π k.val) ∧
        (∀ n, ∀ k : Fin ((d n).1 + (d n).2),
          F ((p n).vertex k.castSucc) ((p n).vertex k.succ) =
            ω ((p n).vertex k.castSucc)) := by
  -- Choose the finite ray trace at every natural time, rooted at x.
  have hPrefix (n : ℕ) :
      ∃ d, ∃ p : LPPDifferentiability.Path x d,
        d.1 + d.2 = n ∧
        ∀ k : Fin (d.1 + d.2 + 1), p.vertex k = π k.val := by
    obtain ⟨d, p, hLength, hTrace⟩ :=
      exists_upRightRay_segment_path π hRay 0 n
    let p' : LPPDifferentiability.Path x d :=
      { vertex := p.vertex
        start := p.start.trans hStart
        finish := by
          rw [← hStart]
          exact p.finish
        step := p.step }
    refine ⟨d, p', hLength, ?_⟩
    intro k
    simpa only [Nat.zero_add] using hTrace k
  choose d p hLength hTrace using hPrefix
  -- Transfer the original edge calibration to each finite path edge.
  have hPathCalibration (n : ℕ) (k : Fin ((d n).1 + (d n).2)) :
      F ((p n).vertex k.castSucc) ((p n).vertex k.succ) =
        ω ((p n).vertex k.castSucc) := by
    rw [hTrace n k.castSucc, hTrace n k.succ]
    simpa only [Fin.val_castSucc, Fin.val_succ] using hCal k.val
  -- The finite endpoint identity identifies each chosen displacement.
  have hEndpoint (n : ℕ) :
      π n = x + (((d n).1 : ℤ), ((d n).2 : ℤ)) := by
    have hLast := hTrace n (Fin.last ((d n).1 + (d n).2))
    have hLast' :
        (p n).vertex (Fin.last ((d n).1 + (d n).2)) = π n := by
      simpa only [Fin.val_last, hLength n] using hLast
    exact hLast'.symm.trans (p n).finish
  exact ⟨d, hLength, hEndpoint, p, hTrace, hPathCalibration⟩

/-- Any ray calibrated by an additive recovering potential is a semi-infinite
geodesic. Each segment is represented by a finite calibrated path, as in Lemma 4.1(a) of
arXiv:1510.00860v1. -/
theorem calibrated_upRightRay_isSemiInfiniteGeodesic
    (ω : Environment) (F : Lattice → Lattice → ℝ)
    (hAdd : isAdditive F) (hRec : recoversEnvironment ω F)
    (x : Lattice) (π : ℕ → Lattice)
    (hStart : π 0 = x) (hRay : IsUpRightRay π)
    (hCal : ∀ n : ℕ, F (π n) (π (n + 1)) = ω (π n)) :
    IsSemiInfiniteGeodesic ω x π := by
  -- The start and step clauses are exactly the given ray data.
  refine ⟨hStart, hRay, ?_⟩
  intro m N hN
  -- Calibrate every edge of the finite segment trace.
  obtain ⟨d, p, hLength, hTrace⟩ :=
    exists_upRightRay_segment_path π hRay m N
  have hPathCalibration :
      ∀ k : Fin (d.1 + d.2),
        F (p.vertex k.castSucc) (p.vertex k.succ) =
          ω (p.vertex k.castSucc) := by
    intro k
    rw [hTrace k.castSucc, hTrace k.succ]
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using
      hCal (m + k.val)
  -- Lemma 4.1(a) of arXiv:1510.00860v1, via the calibrated finite path theorem, maximizes it.
  have hMaximizing :=
    calibrated_path_weight_eq_and_maximizing ω F hAdd hRec (π m) d p
      hPathCalibration
  exact ⟨d, p, hLength, hTrace, hMaximizing.2⟩

/-- Recovery calibrates every step of either selected signed cocycle path. This
is the selected-path calibration used with Lemma 4.1(a) of arXiv:1510.00860v1,
as explained after (2.14) in Section 2.3 of arXiv:1908.09040v3. -/
theorem signedCocyclePath_calibrated
    (ω : Environment) (F : Lattice → Lattice → ℝ)
    (hRec : recoversEnvironment ω F)
    (tie : Bool) (x : Lattice) :
    ∀ n : ℕ,
      F (signedCocyclePath F tie x n)
        (signedCocyclePath F tie x (n + 1)) =
          ω (signedCocyclePath F tie x n) := by
  intro n
  -- The iterate representation turns each path step into its chosen successor.
  have hNext :
      signedCocyclePath F tie x (n + 1) =
        signedCocycleSuccessor F tie (signedCocyclePath F tie x n) := by
    rw [signedCocyclePath_eq_iterate F tie x (n + 1),
      signedCocyclePath_eq_iterate F tie x n]
    simp only [Function.iterate_succ_apply']
  rw [hNext]
  exact signedCocycleSuccessor_calibrated ω F hRec tie _

end LPP.GeodesicGeometry
