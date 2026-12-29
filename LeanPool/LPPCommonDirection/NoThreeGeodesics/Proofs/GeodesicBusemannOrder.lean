/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemann
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PassageCrossing
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.OrderClosed

/-!
# Order of Busemann functions in a common face

Busemann functions of geodesic rays directed into the same gradient face are comparable in
southeast order. The proof uses finite passage crossing inequalities on a common subsequence, as
in Lemma 6.1 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

private theorem passage_difference_tendsto_on_subsequence
    (ω : WeightEnvironment) (γ : ℕ → Lattice) (C : LatticeField)
    (hLimits : hasPassageDifferenceLimits ω γ C)
    (hEscape : Tendsto (fun n => (γ n).1) atTop atTop ∧
      Tendsto (fun n => (γ n).2) atTop atTop)
    (k : ℕ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (x y : Lattice) :
    Tendsto (fun n =>
      lastPassage ω x (natDisplacement x (γ (k + φ n))) -
      lastPassage ω y (natDisplacement y (γ (k + φ n))))
      atTop (𝓝 (C x y)) := by
  -- Start after both sites are below the ray, then retain the full ray limit.
  have hIndex : Tendsto (fun n : ℕ => k + n) atTop atTop := by
    have hmono : (fun n : ℕ => n) ≤ᶠ[atTop] (fun n => k + n) :=
      Filter.Eventually.of_forall fun n => Nat.le_add_left n k
    exact tendsto_atTop_mono' atTop hmono tendsto_id
  have hFirst := hEscape.1.comp hIndex
  have hSecond := hEscape.2.comp hIndex
  have hReach : ∀ᶠ n in atTop, x ≤ γ (k + n) ∧ y ≤ γ (k + n) := by
    filter_upwards [hFirst.eventually_ge_atTop x.1,
      hFirst.eventually_ge_atTop y.1,
      hSecond.eventually_ge_atTop x.2,
      hSecond.eventually_ge_atTop y.2] with n hx₁ hy₁ hx₂ hy₂
    exact ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  obtain ⟨m, hm⟩ := hReach.exists
  have hTail := hLimits x y (k + m) hm.1 hm.2
  let f : ℕ → ℝ := fun n =>
    lastPassage ω x (natDisplacement x (γ (k + n))) -
    lastPassage ω y (natDisplacement y (γ (k + n)))
  have hTail' : Tendsto (fun n => f (m + n)) atTop (𝓝 (C x y)) := by
    simpa only [f, Nat.add_assoc] using hTail
  -- A strictly increasing subsequence remains cofinal after deleting a finite prefix.
  have hφTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let q : ℕ → ℕ := fun n => φ n - m
  have hq : Tendsto q atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hφTop.eventually_ge_atTop (b + m)] with n hn
    dsimp [q]
    omega
  have hIndexEq : (fun n => f (m + q n)) =ᶠ[atTop] (fun n => f (φ n)) := by
    filter_upwards [hφTop.eventually_ge_atTop m] with n hn
    congr 1
    dsimp [q]
    omega
  exact Tendsto.congr' hIndexEq (hTail'.comp hq)

private theorem cocycle_order_of_frequent_left
    (ω : WeightEnvironment) (γ γ' : ℕ → Lattice)
    (A A' : LatticeField)
    (hLimits : hasPassageDifferenceLimits ω γ A)
    (hLimits' : hasPassageDifferenceLimits ω γ' A')
    (hEscape : Tendsto (fun n => (γ n).1) atTop atTop ∧
      Tendsto (fun n => (γ n).2) atTop atTop)
    (hEscape' : Tendsto (fun n => (γ' n).1) atTop atTop ∧
      Tendsto (fun n => (γ' n).2) atTop atTop)
    (k k' : ℕ)
    (hLevel : ∀ n, antidiagonalLevel (γ (k + n)) =
      antidiagonalLevel (γ' (k' + n)))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hFirst : ∀ n, (γ (k + φ n)).1 ≤ (γ' (k' + φ n)).1) :
    cocycleSoutheastLE A A' := by
  -- Restrict both passage limits to the same ordered endpoint subsequence.
  have hIndex : Tendsto (fun n : ℕ => k + n) atTop atTop := by
    have hmono : (fun n : ℕ => n) ≤ᶠ[atTop] (fun n => k + n) :=
      Filter.Eventually.of_forall fun n => Nat.le_add_left n k
    exact tendsto_atTop_mono' atTop hmono tendsto_id
  have hIndex' : Tendsto (fun n : ℕ => k' + n) atTop atTop := by
    have hmono : (fun n : ℕ => n) ≤ᶠ[atTop] (fun n => k' + n) :=
      Filter.Eventually.of_forall fun n => Nat.le_add_left n k'
    exact tendsto_atTop_mono' atTop hmono tendsto_id
  have hFirst₁ : Tendsto (fun n => (γ (k + φ n)).1) atTop atTop :=
    hEscape.1.comp (hIndex.comp hφ.tendsto_atTop)
  have hSecond₁ : Tendsto (fun n => (γ (k + φ n)).2) atTop atTop :=
    hEscape.2.comp (hIndex.comp hφ.tendsto_atTop)
  have hFirst₂ : Tendsto (fun n => (γ' (k' + φ n)).1) atTop atTop :=
    hEscape'.1.comp (hIndex'.comp hφ.tendsto_atTop)
  have hSecond₂ : Tendsto (fun n => (γ' (k' + φ n)).2) atTop atTop :=
    hEscape'.2.comp (hIndex'.comp hφ.tendsto_atTop)
  apply (cocycleSoutheastLE_iff A A').2
  intro x
  constructor
  · -- East crossing reverses the finite passage-increment order.
    have hEast : Tendsto (fun n =>
        lastPassage ω x (natDisplacement x (γ (k + φ n))) -
        lastPassage ω (x + e₁)
          (natDisplacement (x + e₁) (γ (k + φ n))))
        atTop (𝓝 (A x (x + e₁))) :=
      passage_difference_tendsto_on_subsequence ω γ A hLimits hEscape k φ hφ x (x + e₁)
    have hEast' : Tendsto (fun n =>
        lastPassage ω x (natDisplacement x (γ' (k' + φ n))) -
        lastPassage ω (x + e₁)
          (natDisplacement (x + e₁) (γ' (k' + φ n))))
        atTop (𝓝 (A' x (x + e₁))) :=
      passage_difference_tendsto_on_subsequence ω γ' A' hLimits' hEscape' k' φ hφ x (x + e₁)
    have hReach : ∀ᶠ n in atTop, x + e₁ ≤ γ (k + φ n) := by
      filter_upwards [hFirst₁.eventually_ge_atTop (x + e₁).1,
        hSecond₁.eventually_ge_atTop (x + e₁).2] with n hn₁ hn₂
      exact ⟨hn₁, hn₂⟩
    have hReach' : ∀ᶠ n in atTop, x + e₁ ≤ γ' (k' + φ n) := by
      filter_upwards [hFirst₂.eventually_ge_atTop (x + e₁).1,
        hSecond₂.eventually_ge_atTop (x + e₁).2] with n hn₁ hn₂
      exact ⟨hn₁, hn₂⟩
    have hFinite : ∀ᶠ n in atTop,
        lastPassage ω x (natDisplacement x (γ' (k' + φ n))) -
          lastPassage ω (x + e₁)
            (natDisplacement (x + e₁) (γ' (k' + φ n))) ≤
        lastPassage ω x (natDisplacement x (γ (k + φ n))) -
          lastPassage ω (x + e₁)
            (natDisplacement (x + e₁) (γ (k + φ n))) := by
      filter_upwards [hReach, hReach'] with n hn hn'
      have hFirstOrder := hFirst n
      have hSameLevel := hLevel (φ n)
      have hSecondOrder : (γ' (k' + φ n)).2 ≤ (γ (k + φ n)).2 := by
        dsimp [antidiagonalLevel] at hSameLevel
        omega
      have hCross := Proof.lastPassage_crossing_east ω x
        (γ (k + φ n)) (γ' (k' + φ n))
        ⟨hFirstOrder, hSecondOrder⟩ hn hn'
      have hStep : x ≤ x + e₁ := by
        constructor <;> simp [latticeEast]
      have hxv : x ≤ γ (k + φ n) := le_trans hStep hn
      have hxv' : x ≤ γ' (k' + φ n) := le_trans hStep hn'
      simpa [natDisplacement, reachablePassageDifference, orderedPassage,
        hxv, hxv', hn, hn'] using hCross
    exact le_of_tendsto_of_tendsto hEast' hEast hFinite
  · -- North crossing preserves the finite passage-increment order.
    have hNorth : Tendsto (fun n =>
        lastPassage ω x (natDisplacement x (γ (k + φ n))) -
        lastPassage ω (x + e₂)
          (natDisplacement (x + e₂) (γ (k + φ n))))
        atTop (𝓝 (A x (x + e₂))) :=
      passage_difference_tendsto_on_subsequence ω γ A hLimits hEscape k φ hφ x (x + e₂)
    have hNorth' : Tendsto (fun n =>
        lastPassage ω x (natDisplacement x (γ' (k' + φ n))) -
        lastPassage ω (x + e₂)
          (natDisplacement (x + e₂) (γ' (k' + φ n))))
        atTop (𝓝 (A' x (x + e₂))) :=
      passage_difference_tendsto_on_subsequence ω γ' A' hLimits' hEscape' k' φ hφ x (x + e₂)
    have hReach : ∀ᶠ n in atTop, x + e₂ ≤ γ (k + φ n) := by
      filter_upwards [hFirst₁.eventually_ge_atTop (x + e₂).1,
        hSecond₁.eventually_ge_atTop (x + e₂).2] with n hn₁ hn₂
      exact ⟨hn₁, hn₂⟩
    have hReach' : ∀ᶠ n in atTop, x + e₂ ≤ γ' (k' + φ n) := by
      filter_upwards [hFirst₂.eventually_ge_atTop (x + e₂).1,
        hSecond₂.eventually_ge_atTop (x + e₂).2] with n hn₁ hn₂
      exact ⟨hn₁, hn₂⟩
    have hFinite : ∀ᶠ n in atTop,
        lastPassage ω x (natDisplacement x (γ (k + φ n))) -
          lastPassage ω (x + e₂)
            (natDisplacement (x + e₂) (γ (k + φ n))) ≤
        lastPassage ω x (natDisplacement x (γ' (k' + φ n))) -
          lastPassage ω (x + e₂)
            (natDisplacement (x + e₂) (γ' (k' + φ n))) := by
      filter_upwards [hReach, hReach'] with n hn hn'
      have hFirstOrder := hFirst n
      have hSameLevel := hLevel (φ n)
      have hSecondOrder : (γ' (k' + φ n)).2 ≤ (γ (k + φ n)).2 := by
        dsimp [antidiagonalLevel] at hSameLevel
        omega
      have hCross := Proof.lastPassage_crossing_north ω x
        (γ (k + φ n)) (γ' (k' + φ n))
        ⟨hFirstOrder, hSecondOrder⟩ hn hn'
      have hStep : x ≤ x + e₂ := by
        constructor <;> simp [latticeNorth]
      have hxv : x ≤ γ (k + φ n) := le_trans hStep hn
      have hxv' : x ≤ γ' (k' + φ n) := le_trans hStep hn'
      simpa [natDisplacement, reachablePassageDifference, orderedPassage,
        hxv, hxv', hn, hn'] using hCross
    exact le_of_tendsto_of_tendsto hNorth hNorth' hFinite

/--
Lemma 6.1: Busemann fields of rays directed into one gradient face are comparable, even when the
rays have different roots.
-/
theorem Proof.geodesic_busemann_total_order
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ω : GeodesicBusemannEnvironment μ hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos))
    (ξ : Direction) (π π' : GeodesicBusemannRay ω.val)
    (hdir : IsFaceDirected g ξ π.val)
    (hdir' : IsFaceDirected g ξ π'.val) :
    cocycleSoutheastLE A[ω, π] A[ω, π'] ∨
      cocycleSoutheastLE A[ω, π'] A[ω, π] := by
  classical
  -- Recover each A_π field and its passage limits from the characterization.
  have hMoment := has_absolute_moment_above_two_of_part_moments μ hneg hpos
  have hLimitπ : hasPassageDifferenceLimits ω.val π.val A[ω, π] :=
    (LPP.NoThreeGeodesics.Proof.geodesicBusemann_characterization μ hμ hMoment ω π).1.1
  have hLimitπ' : hasPassageDifferenceLimits ω.val π'.val A[ω, π'] :=
    (LPP.NoThreeGeodesics.Proof.geodesicBusemann_characterization μ hμ hMoment ω π').1.1
  let γ := π.val
  let γ' := π'.val
  have hDomain := π.property
  have hDomain' := π'.property
  change γ ∈ geodesicBusemannDomain ω.val at hDomain
  change γ' ∈ geodesicBusemannDomain ω.val at hDomain'
  rcases hDomain with ⟨hGeo, _hEscape₁, _hEscape₂⟩
  rcases hDomain' with ⟨hGeo', _hEscape₁', _hEscape₂'⟩
  have hGeoData := hGeo
  have hGeoData' := hGeo'
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω.val (γ 0) γ at hGeoData
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω.val (γ' 0) γ' at hGeoData'
  rcases hGeoData with ⟨hStart, hRay, _hSegments⟩
  rcases hGeoData' with ⟨hStart', hRay', _hSegments'⟩
  have hdirRay : IsFaceDirectedRay g ξ γ := by
    change GeodesicGeometry.IsDirectedInto γ (Subtype.val '' 𝒰[g, ξ])
    exact hdir
  have hdirRay' : IsFaceDirectedRay g ξ γ' := by
    change GeodesicGeometry.IsDirectedInto γ' (Subtype.val '' 𝒰[g, ξ])
    exact hdir'
  -- Compactness of the common interior face sends both coordinates to infinity.
  have hEscape := faceDirectedRay_coordinates_tendsto μ hμ hMoment g hShape ξ
    (γ 0) γ hStart hRay hdirRay
  have hEscape' := faceDirectedRay_coordinates_tendsto μ hμ hMoment g hShape ξ
    (γ' 0) γ' hStart' hRay' hdirRay'
  -- Shift each ray to the same absolute antidiagonal levels.
  let level := antidiagonalLevel (γ 0)
  let level' := antidiagonalLevel (γ' 0)
  let top := max level level'
  let k : ℕ := (top - level).toNat
  let k' : ℕ := (top - level').toNat
  have hTop : level ≤ top := le_max_left _ _
  have hTop' : level' ≤ top := le_max_right _ _
  have hk : (k : ℤ) = top - level := by
    dsimp [k]
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hTop)
  have hk' : (k' : ℤ) = top - level' := by
    dsimp [k']
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hTop')
  have hLevel : ∀ n, antidiagonalLevel (γ (k + n)) =
      antidiagonalLevel (γ' (k' + n)) := by
    intro n
    have hγ := Proof.semiInfiniteGeodesic_level ω.val (γ 0) γ hGeo (k + n)
    have hγ' := Proof.semiInfiniteGeodesic_level ω.val (γ' 0) γ' hGeo' (k' + n)
    calc
      antidiagonalLevel (γ (k + n)) = level + ((k + n : ℕ) : ℤ) := by
        simpa only [level] using hγ
      _ = top + n := by rw [Nat.cast_add, hk]; omega
      _ = level' + ((k' + n : ℕ) : ℤ) := by rw [Nat.cast_add, hk']; omega
      _ = antidiagonalLevel (γ' (k' + n)) := by
        simpa only [level'] using hγ'.symm
  -- One endpoint comparison holds infinitely often; choose its subsequence once.
  let P : Set ℕ := {n | (γ (k + n)).1 ≤ (γ' (k' + n)).1}
  by_cases hInf : P.Infinite
  · obtain ⟨φ, hφ, hP⟩ := Nat.exists_strictMono_subsequence
      (P := fun n => n ∈ P) (by
        intro N
        obtain ⟨n, hn, hgt⟩ := hInf.exists_gt N
        exact ⟨n, hgt, hn⟩)
    have hOrder : ∀ n, (γ (k + φ n)).1 ≤ (γ' (k' + φ n)).1 := by
      intro n
      exact hP n
    exact Or.inl (cocycle_order_of_frequent_left ω.val γ γ'
      A[ω, π] A[ω, π'] hLimitπ hLimitπ' hEscape hEscape' k k'
      hLevel φ hφ hOrder)
  · -- If the first comparison is finite, the reverse comparison is infinite.
    have hFinite : P.Finite := by
      by_contra h
      exact hInf h
    obtain ⟨N, hN⟩ := hFinite.bddAbove
    let Q : Set ℕ := {n | (γ' (k' + n)).1 ≤ (γ (k + n)).1}
    have hInfQ : Q.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro N'
      let n := max N N' + 1
      have hnN : N < n := by dsimp [n]; omega
      have hnN' : N' < n := by dsimp [n]; omega
      have hnP : ¬ n ∈ P := by
        intro hn
        have hbound := hN hn
        dsimp [n] at hnN
        omega
      have hnQ : n ∈ Q := by
        dsimp [Q, P] at hnP ⊢
        exact le_of_lt (not_le.mp hnP)
      exact ⟨n, hnQ, hnN'⟩
    obtain ⟨φ, hφ, hQ⟩ := Nat.exists_strictMono_subsequence
      (P := fun n => n ∈ Q) (by
        intro N'
        obtain ⟨n, hn, hgt⟩ := hInfQ.exists_gt N'
        exact ⟨n, hgt, hn⟩)
    have hOrder : ∀ n, (γ' (k' + φ n)).1 ≤ (γ (k + φ n)).1 := by
      intro n
      exact hQ n
    exact Or.inr (cocycle_order_of_frequent_left ω.val γ' γ
      A[ω, π'] A[ω, π] hLimitπ' hLimitπ hEscape' hEscape k' k
      (fun n => (hLevel n).symm) φ hφ hOrder)

end LPP.NoThreeGeodesics
