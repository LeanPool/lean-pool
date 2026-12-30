/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicGeometryAgreement
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.CalibratedRayPrefixes
import Mathlib.Tactic

/-!
# The number of calibrated rays

A recovering cocycle with no ties has a unique calibrated ray from each root. If all ties lie on
one antidiagonal, there are at most two calibrated rays. This supports Theorem 4.2(a) and
Proposition 7.4(b) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability LPP.Busemann
open scoped LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem signed_path_mem_field_geodesics
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (u : Lattice)
    (tieEast : Bool) :
    GeodesicGeometry.signedCocyclePath B.val tieEast u ∈
      fieldGeodesics ω B.val u := by
  -- The signed cocycle path is a calibrated ray from the given root.
  let π := GeodesicGeometry.signedCocyclePath B.val tieEast u
  have hSemi := GeodesicGeometry.isSemiInfiniteGeodesic_signedCocyclePath
    ω B.val B.property.1 B.property.2 tieEast u
  have hCalibration := GeodesicGeometry.signedCocyclePath_calibrated
    ω B.val B.property.2 tieEast u
  have hBusemann : IsBusemannGeodesic ω B u π := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [π] using hSemi.1
    · simpa [π] using hSemi.2.1
    · simpa only [CalibratesRay, π] using hCalibration
  exact (Proof.mem_fieldGeodesics_iff ω B u π).2 hBusemann

private theorem signed_successor_eq_of_no_tie
    (ω : WeightEnvironment) (B : RecoveringCocycle ω)
    (hNoTie : ∀ x, ¬ HasTie B.val x)
    (x y : Lattice) (hStep : y = x + ((1 : ℤ), 0) ∨
      y = x + (0, (1 : ℤ))) (hCal : B.val x y = ω x) :
    y = GeodesicGeometry.signedCocycleSuccessor B.val true x := by
  rcases hStep with hEast | hNorth
  · rcases GeodesicGeometry.signedCocycleSuccessor_step B.val true x with
      hChosenEast | hChosenNorth
    · exact hEast.trans hChosenEast.symm
    · have hTie : HasTie B.val x := by
        change B.val x (x + ((1 : ℤ), 0)) = B.val x (x + (0, (1 : ℤ)))
        calc
          B.val x (x + ((1 : ℤ), 0)) = B.val x y := by rw [hEast]
          _ = ω x := hCal
          _ = B.val x (GeodesicGeometry.signedCocycleSuccessor B.val true x) :=
            (GeodesicGeometry.signedCocycleSuccessor_calibrated
              ω B.val B.property.2 true x).symm
          _ = B.val x (x + (0, (1 : ℤ))) := by rw [hChosenNorth]
      exact (hNoTie x hTie).elim
  · rcases GeodesicGeometry.signedCocycleSuccessor_step B.val true x with
      hChosenEast | hChosenNorth
    · have hTie : HasTie B.val x := by
        change B.val x (x + ((1 : ℤ), 0)) = B.val x (x + (0, (1 : ℤ)))
        calc
          B.val x (x + ((1 : ℤ), 0)) =
              B.val x (GeodesicGeometry.signedCocycleSuccessor B.val true x) := by
            rw [hChosenEast]
          _ = ω x :=
            GeodesicGeometry.signedCocycleSuccessor_calibrated
              ω B.val B.property.2 true x
          _ = B.val x y := hCal.symm
          _ = B.val x (x + (0, (1 : ℤ))) := by rw [hNorth]
      exact (hNoTie x hTie).elim
    · exact hNorth.trans hChosenNorth.symm

/-- Theorem 4.2(a): a recovering field without ties has exactly one calibrated ray from each
root. -/
private theorem exists_unique_field_geodesic_of_no_ties
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (u : Lattice)
    (hNoTie : ∀ x, ¬ HasTie B.val x) :
    ∃! π, π ∈ fieldGeodesics ω B.val u := by
  classical
  let π := GeodesicGeometry.signedCocyclePath B.val true u
  have hMember : π ∈ fieldGeodesics ω B.val u := by
    simpa [π] using signed_path_mem_field_geodesics ω B u true
  refine ⟨π, hMember, ?_⟩
  intro ψ hψ
  -- A calibrated step must follow the unique non-tied successor.
  rcases (Proof.mem_fieldGeodesics_iff ω B u ψ).1 hψ with
    ⟨hStart, hRay, hCal⟩
  let s : Lattice → Lattice := GeodesicGeometry.signedCocycleSuccessor B.val true
  have hNext (n : ℕ) : ψ (n + 1) = s (ψ n) := by
    exact signed_successor_eq_of_no_tie ω B hNoTie (ψ n) (ψ (n + 1))
      (hRay n) (hCal n)
  have hIter : ∀ n : ℕ, ψ n = s^[n] u := by
    intro n
    induction n with
    | zero => simp [hStart]
    | succ n ih =>
        calc
          ψ (n + 1) = s (ψ n) := hNext n
          _ = s (s^[n] u) := congrArg s ih
          _ = s^[n + 1] u := by simp only [Function.iterate_succ_apply']
  funext n
  calc
    ψ n = s^[n] u := hIter n
    _ = GeodesicGeometry.signedCocyclePath B.val true u n := by
      exact (GeodesicGeometry.signedCocyclePath_eq_iterate B.val true u n).symm

/-- Theorem 4.2(a): without ties, the calibrated rays and both signed selections form the same
singleton. -/
theorem field_geodesics_eq_singleton_of_no_ties
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (u : Lattice)
    (hNoTie : ∀ x, ¬ HasTie B.val x) :
    GeodesicGeometry.signedCocyclePath B.val true u =
        GeodesicGeometry.signedCocyclePath B.val false u ∧
      fieldGeodesics ω B.val u =
        {GeodesicGeometry.signedCocyclePath B.val false u} := by
  classical
  have hUnique := exists_unique_field_geodesic_of_no_ties ω B u hNoTie
  rcases hUnique with ⟨π, _hπ, hUnique⟩
  have hRight := signed_path_mem_field_geodesics ω B u true
  have hChosen : GeodesicGeometry.signedCocyclePath B.val true u = π :=
    hUnique _ hRight
  have hLeft := signed_path_mem_field_geodesics ω B u false
  have hPaths : GeodesicGeometry.signedCocyclePath B.val true u =
      GeodesicGeometry.signedCocyclePath B.val false u := by
    calc
      GeodesicGeometry.signedCocyclePath B.val true u = π := hChosen
      _ = GeodesicGeometry.signedCocyclePath B.val false u :=
        (hUnique _ hLeft).symm
  refine ⟨hPaths, ?_⟩
  ext π
  constructor
  · intro hπ
    have hEq := hUnique π hπ
    have hEqTrue : π = GeodesicGeometry.signedCocyclePath B.val true u :=
      hEq.trans hChosen.symm
    simp only [Set.mem_singleton_iff]
    exact hEqTrue.trans hPaths
  · intro hπ
    have hEq : π = GeodesicGeometry.signedCocyclePath B.val false u :=
      Set.mem_singleton_iff.mp hπ
    rw [hEq]
    exact hLeft

private theorem exists_first_divergence_after
    {π ψ : ℕ → Lattice} (hNe : π ≠ ψ) (N : ℕ)
    (hEqual : ∀ m, m ≤ N → π m = ψ m) :
    ∃ n, N ≤ n ∧ π n = ψ n ∧ π (n + 1) ≠ ψ (n + 1) := by
  classical
  have hExists : ∃ m, π m ≠ ψ m := by
    by_contra h
    push Not at h
    exact hNe (funext h)
  let m := Nat.find hExists
  have hAt : π m ≠ ψ m := Nat.find_spec hExists
  have hAfter : N < m := by
    by_contra h
    have hmN : m ≤ N := by omega
    exact hAt (hEqual m hmN)
  let n := m - 1
  have hBefore : π n = ψ n := by
    by_contra hneq
    have hMin := Nat.find_min hExists (show n < m by dsimp [n]; omega)
    exact hMin hneq
  have hNext : n + 1 = m := by dsimp [n]; omega
  refine ⟨n, ?_, hBefore, ?_⟩
  · dsimp [n]
    omega
  · rw [hNext]
    exact hAt

private theorem tie_at_diverging_successors
    (B : LatticeField) (ω : WeightEnvironment)
    {π ψ : ℕ → Lattice} (hπRay : IsUpRightRay π)
    (hψRay : IsUpRightRay ψ) (hπCal : CalibratesRay ω B π)
    (hψCal : CalibratesRay ω B ψ) (n : ℕ)
    (hSame : π n = ψ n) (hDifferent : π (n + 1) ≠ ψ (n + 1)) :
    HasTie B (π n) := by
  have hψCal' := hψCal n
  rw [← hSame] at hψCal'
  have hEqualWeights :
      B (π n) (π (n + 1)) = B (π n) (ψ (n + 1)) :=
    (hπCal n).trans hψCal'.symm
  rcases hπRay n with hπEast | hπNorth
  · rcases hψRay n with hψEast | hψNorth
    · exact (hDifferent (by rw [hπEast, hψEast, hSame])).elim
    · have hψNorth' := hψNorth
      rw [← hSame] at hψNorth'
      change B (π n) (π n + ((1 : ℤ), 0)) =
        B (π n) (π n + (0, (1 : ℤ)))
      rw [hπEast, hψNorth'] at hEqualWeights
      exact hEqualWeights
  · rcases hψRay n with hψEast | hψNorth
    · have hψEast' := hψEast
      rw [← hSame] at hψEast'
      change B (π n) (π n + ((1 : ℤ), 0)) =
        B (π n) (π n + (0, (1 : ℤ)))
      rw [hπNorth, hψEast'] at hEqualWeights
      exact hEqualWeights.symm
    · exact (hDifferent (by rw [hπNorth, hψNorth, hSame])).elim

private theorem later_divergence_contradicts_tie_level
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (u x : Lattice)
    (hTieLevel : ∀ x y, HasTie B.val x → HasTie B.val y →
      antidiagonalLevel x = antidiagonalLevel y)
    {π ρ : ℕ → Lattice} (hStart : π 0 = u)
    (hπRay : IsUpRightRay π) (hρRay : IsUpRightRay ρ)
    (hπCal : CalibratesRay ω B.val π) (hρCal : CalibratesRay ω B.val ρ)
    (hNe : π ≠ ρ) (k : ℕ) (hEqual : ∀ m, m ≤ k → π m = ρ m)
    (hTieX : HasTie B.val x)
    (hEarlier : antidiagonalLevel x < (u.1 + u.2) + (k : ℤ)) : False := by
  -- The repeated pair must diverge at or beyond its common prefix.
  obtain ⟨j, hkj, hSame, hDifferent⟩ :=
    exists_first_divergence_after hNe k hEqual
  have hTieY := tie_at_diverging_successors B.val ω hπRay hρRay hπCal hρCal j
    hSame hDifferent
  -- Its later tie contradicts the single antidiagonal shared by all ties.
  have hLevelY : antidiagonalLevel (π j) = (u.1 + u.2) + (j : ℤ) := by
    simpa only [antidiagonalLevel, hStart] using hπRay.level j
  have hLater : antidiagonalLevel x < antidiagonalLevel (π j) := by
    rw [hLevelY]
    exact hEarlier.trans_le (add_le_add_right (show (k : ℤ) ≤ (j : ℤ) by exact_mod_cast hkj) _)
  exact (ne_of_lt hLater) (hTieLevel x (π j) hTieX hTieY)

private theorem no_three_distinct_field_geodesics
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (u : Lattice)
    (hTieLevel : ∀ x y, HasTie B.val x → HasTie B.val y →
      antidiagonalLevel x = antidiagonalLevel y)
    {π₁ π₂ π₃ : ℕ → Lattice}
    (hπ₁ : π₁ ∈ fieldGeodesics ω B.val u)
    (hπ₂ : π₂ ∈ fieldGeodesics ω B.val u)
    (hπ₃ : π₃ ∈ fieldGeodesics ω B.val u)
    (hNe₁₂ : π₁ ≠ π₂) (hNe₁₃ : π₁ ≠ π₃) (hNe₂₃ : π₂ ≠ π₃) : False := by
  classical
  -- Each calibrated path starts at the root and follows recovering edges.
  rcases (Proof.mem_fieldGeodesics_iff ω B u π₁).1 hπ₁ with
    ⟨hStart₁, hRay₁, hCal₁⟩
  rcases (Proof.mem_fieldGeodesics_iff ω B u π₂).1 hπ₂ with
    ⟨hStart₂, hRay₂, hCal₂⟩
  rcases (Proof.mem_fieldGeodesics_iff ω B u π₃).1 hπ₃ with
    ⟨hStart₃, hRay₃, hCal₃⟩
  -- Find the first level at which the three paths do not all agree.
  have hFirstExists : ∃ k, ¬ (π₁ k = π₂ k ∧ π₁ k = π₃ k) := by
    by_contra h
    push Not at h
    exact hNe₁₂ (funext fun k => (h k).1)
  let k := Nat.find hFirstExists
  have hFirstDifferent :
      ¬ (π₁ k = π₂ k ∧ π₁ k = π₃ k) := by
    change ¬ (π₁ (Nat.find hFirstExists) = π₂ (Nat.find hFirstExists) ∧
      π₁ (Nat.find hFirstExists) = π₃ (Nat.find hFirstExists))
    exact Nat.find_spec hFirstExists
  have hCommonStart : π₁ 0 = π₂ 0 ∧ π₁ 0 = π₃ 0 := by
    exact ⟨hStart₁.trans hStart₂.symm, hStart₁.trans hStart₃.symm⟩
  have hkPos : 0 < k := by
    dsimp [k]
    by_contra hk
    have hkZero : Nat.find hFirstExists = 0 := by omega
    have hAtZero := Nat.find_spec hFirstExists
    rw [hkZero] at hAtZero
    exact hAtZero hCommonStart
  let n := k - 1
  have hPrev : π₁ n = π₂ n ∧ π₁ n = π₃ n := by
    have hBefore := Nat.find_min hFirstExists (show n < k by dsimp [n]; omega)
    by_contra hNotCommon
    exact hBefore hNotCommon
  have hCommonBefore (m : ℕ) (hm : m < k) :
      π₁ m = π₂ m ∧ π₁ m = π₃ m := by
    have hBefore := Nat.find_min hFirstExists hm
    by_contra hNotCommon
    exact hBefore hNotCommon
  have hNextIndex : n + 1 = k := by dsimp [n]; omega
  have hNextDifferent :
      ¬ (π₁ (n + 1) = π₂ (n + 1) ∧ π₁ (n + 1) = π₃ (n + 1)) := by
    rw [hNextIndex]
    exact hFirstDifferent
  let x := π₁ n
  have hStep₁ := hRay₁ n
  have hStep₂ : π₂ (n + 1) = x + ((1 : ℤ), 0) ∨
      π₂ (n + 1) = x + (0, (1 : ℤ)) := by
    have hRaw := hRay₂ n
    rw [← hPrev.1] at hRaw
    simpa [x] using hRaw
  have hStep₃ : π₃ (n + 1) = x + ((1 : ℤ), 0) ∨
      π₃ (n + 1) = x + (0, (1 : ℤ)) := by
    have hRaw := hRay₃ n
    rw [← hPrev.2] at hRaw
    simpa [x] using hRaw
  -- Three choices among two successors force a repeated branch and a split.
  have hSplit :
      (π₁ (n + 1) = π₂ (n + 1) ∧ π₁ (n + 1) ≠ π₃ (n + 1)) ∨
      (π₁ (n + 1) = π₃ (n + 1) ∧ π₁ (n + 1) ≠ π₂ (n + 1)) ∨
      (π₂ (n + 1) = π₃ (n + 1) ∧ π₂ (n + 1) ≠ π₁ (n + 1)) := by
    by_cases h₁₂ : π₁ (n + 1) = π₂ (n + 1)
    · by_cases h₁₃ : π₁ (n + 1) = π₃ (n + 1)
      · exact (hNextDifferent ⟨h₁₂, h₁₃⟩).elim
      · exact Or.inl ⟨h₁₂, h₁₃⟩
    · by_cases h₁₃ : π₁ (n + 1) = π₃ (n + 1)
      · exact Or.inr (Or.inl ⟨h₁₃, h₁₂⟩)
      · have h₂₃ : π₂ (n + 1) = π₃ (n + 1) := by
          rcases hStep₁ with h₁East | h₁North
          · have h₂North : π₂ (n + 1) = x + (0, (1 : ℤ)) := by
              rcases hStep₂ with h₂East | h₂North
              · exact (h₁₂ (h₁East.trans h₂East.symm)).elim
              · exact h₂North
            have h₃North : π₃ (n + 1) = x + (0, (1 : ℤ)) := by
              rcases hStep₃ with h₃East | h₃North
              · exact (h₁₃ (h₁East.trans h₃East.symm)).elim
              · exact h₃North
            exact h₂North.trans h₃North.symm
          · have h₂East : π₂ (n + 1) = x + ((1 : ℤ), 0) := by
              rcases hStep₂ with h₂East | h₂North
              · exact h₂East
              · exact (h₁₂ (h₁North.trans h₂North.symm)).elim
            have h₃East : π₃ (n + 1) = x + ((1 : ℤ), 0) := by
              rcases hStep₃ with h₃East | h₃North
              · exact h₃East
              · exact (h₁₃ (h₁North.trans h₃North.symm)).elim
            exact h₂East.trans h₃East.symm
        exact Or.inr (Or.inr ⟨h₂₃, fun h => h₁₂ h.symm⟩)
  have hEarlier : antidiagonalLevel x < (u.1 + u.2) + (k : ℤ) := by
    have hLevel : antidiagonalLevel x = (u.1 + u.2) + (n : ℤ) := by
      simpa only [x, antidiagonalLevel, hStart₁] using hRay₁.level n
    rw [hLevel]
    have hnk : (n : ℤ) < (k : ℤ) := by dsimp [n]; omega
    omega
  -- The singleton branch creates the first tie; the repeated pair must split later.
  rcases hSplit with h₁₂ | h₁₃ | h₂₃
  · have hTieX := tie_at_diverging_successors B.val ω hRay₁ hRay₃ hCal₁ hCal₃ n
      hPrev.2 h₁₂.2
    have hEqualUntil : ∀ m, m ≤ k → π₁ m = π₂ m := by
      intro m hm
      by_cases hlt : m < k
      · exact (hCommonBefore m hlt).1
      · have : m = k := by omega
        subst m
        rw [← hNextIndex]
        exact h₁₂.1
    exact later_divergence_contradicts_tie_level ω B u x hTieLevel
      hStart₁ hRay₁ hRay₂ hCal₁ hCal₂ hNe₁₂ k hEqualUntil hTieX hEarlier
  · have hTieX := tie_at_diverging_successors B.val ω hRay₁ hRay₂ hCal₁ hCal₂ n
      hPrev.1 h₁₃.2
    have hEqualUntil : ∀ m, m ≤ k → π₁ m = π₃ m := by
      intro m hm
      by_cases hlt : m < k
      · exact (hCommonBefore m hlt).2
      · have : m = k := by omega
        subst m
        rw [← hNextIndex]
        exact h₁₃.1
    exact later_divergence_contradicts_tie_level ω B u x hTieLevel
      hStart₁ hRay₁ hRay₃ hCal₁ hCal₃ hNe₁₃ k hEqualUntil hTieX hEarlier
  · have hTieX := tie_at_diverging_successors B.val ω hRay₁ hRay₂ hCal₁ hCal₂ n
      hPrev.1 (fun h => h₂₃.2 h.symm)
    have hEqualUntil : ∀ m, m ≤ k → π₂ m = π₃ m := by
      intro m hm
      by_cases hlt : m < k
      · exact (hCommonBefore m hlt).1.symm.trans (hCommonBefore m hlt).2
      · have : m = k := by omega
        subst m
        rw [← hNextIndex]
        exact h₂₃.1
    exact later_divergence_contradicts_tie_level ω B u x hTieLevel
      hStart₂ hRay₂ hRay₃ hCal₂ hCal₃ hNe₂₃ k hEqualUntil hTieX hEarlier

/-- Proposition 7.4(b): calibration and a single tie level permit at most two rays from each
root. -/
theorem field_geodesics_at_most_two_of_one_tie_level
    (ω : WeightEnvironment) (B : RecoveringCocycle ω) (u : Lattice)
    (hTieLevel : ∀ x y, HasTie B.val x → HasTie B.val y →
      antidiagonalLevel x = antidiagonalLevel y) :
    HasAtMostTwo (fieldGeodesics ω B.val u) := by
  classical
  -- One signed path ensures the set is nonempty.
  let π₁ := GeodesicGeometry.signedCocyclePath B.val true u
  have hπ₁ : π₁ ∈ fieldGeodesics ω B.val u := by
    simpa [π₁] using signed_path_mem_field_geodesics ω B u true
  by_cases hOnly : ∀ π, π ∈ fieldGeodesics ω B.val u → π = π₁
  · refine ⟨π₁, π₁, ?_⟩
    intro π hπ
    simp [hOnly π hπ]
  · push Not at hOnly
    obtain ⟨π₂, hπ₂, hNe₂₁⟩ := hOnly
    have hNe₁₂ : π₁ ≠ π₂ := fun h => hNe₂₁ h.symm
    refine ⟨π₁, π₂, ?_⟩
    intro π hπ
    by_cases hEq₁ : π = π₁
    · simp [hEq₁]
    · by_cases hEq₂ : π = π₂
      · simp [hEq₂]
      · exact (no_three_distinct_field_geodesics ω B u hTieLevel
          hπ₁ hπ₂ hπ hNe₁₂ (fun h => hEq₁ h.symm) (fun h => hEq₂ h.symm)).elim

end LPP.NoThreeGeodesics
