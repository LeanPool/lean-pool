/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.GeodesicBusemannProcess
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionCoordinate
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic

/-!
# Interior limits of calibrating directions

Directions calibrating longer and longer prefixes have a monotone subsequence with a fixed
branch sign. If the first prefix contains both step types, the axis limits keep the limiting
direction in the interior. This supports Theorem 4.1 of *Geodesics with a common direction in
the planar corner growth model*.

The subsequence is used in `eq:Pm`.
-/

@[expose] public section

open Filter MeasureTheory LPPDifferentiability LPPStatements
open scoped Topology

namespace LPP.NoThreeGeodesics

/-- Given progressively calibrated initial segments whose first prefix contains both step types,
there is a constant-sign, monotone subsequence of parameter directions with an interior
limit. This is the subsequence and axis-exclusion step in `eq:Pm` and Step 2 of Section 6.3. -/
theorem exists_monotone_calibrating_subsequence
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : DifferentiableShape} (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (Q : GeodesicBusemannProcess μ g hμ hmoment)
    (ω : WeightEnvironment) (hω : ω ∈ Q.event)
    (π : ℕ → Lattice) (m₀ : ℕ)
    (hEast : ∃ k < m₀, π (k + 1) = π k + e₁)
    (hNorth : ∃ k < m₀, π (k + 1) = π k + e₂)
    (ξ : ℕ → Direction) (sign : ℕ → Bool)
    (hcal : ∀ m, m₀ ≤ m → ∀ k < m,
      (if sign m then Q.plus (ξ m) ω else Q.minus (ξ m) ω)
        (π k) (π (k + 1)) = ω (π k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : Bool, ∃ s : ℝ,
      (∀ n, sign (m₀ + φ n) = b) ∧
      (Monotone (fun n => directionCoordinate (ξ (m₀ + φ n))) ∨
        Antitone (fun n => directionCoordinate (ξ (m₀ + φ n)))) ∧
      Tendsto (fun n => directionCoordinate (ξ (m₀ + φ n))) atTop (𝓝 s) ∧
      0 < s ∧ s < 1 ∧
      (∀ n k, k < m₀ + φ n →
        (if b then Q.plus (ξ (m₀ + φ n)) ω else Q.minus (ξ (m₀ + φ n)) ω)
          (π k) (π (k + 1)) = ω (π k)) := by
  classical
  -- First keep one of the two branch signs on an infinite subsequence.
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber (fun n => sign (m₀ + n))
  obtain ⟨φ₁, hφ₁, hsign⟩ := Nat.exists_strictMono_subsequence
    (P := fun n => sign (m₀ + n) = b) (by
      intro N
      obtain ⟨n, hn, hgt⟩ := (Set.infinite_coe_iff.1 hb).exists_gt N
      exact ⟨n, hgt, hn⟩)
  let coordinate : ℕ → ℝ := fun n =>
    directionCoordinate (ξ (m₀ + φ₁ n))
  -- The library's infinite Erdős–Szekeres theorem gives both orientations.
  obtain ⟨φ₂, hDirection⟩ :=
    exists_increasing_or_nonincreasing_subseq (fun a b : ℝ => a < b) coordinate
  have hφ₂ : StrictMono φ₂ := φ₂.strictMono
  have hmono :
      Monotone (fun n => coordinate (φ₂ n)) ∨
        Antitone (fun n => coordinate (φ₂ n)) := by
    rcases hDirection with hIncreasing | hNonincreasing
    · left
      intro a b hab
      by_cases heq : a = b
      · subst b
        exact le_rfl
      · have hlt : a < b := lt_of_le_of_ne hab heq
        exact le_of_lt (hIncreasing a b hlt)
    · right
      intro a b hab
      by_cases heq : a = b
      · subst b
        exact le_rfl
      · have hlt : a < b := lt_of_le_of_ne hab heq
        exact le_of_not_gt (hNonincreasing a b hlt)
  let monotoneCoordinate : ℕ → ℝ := fun n => coordinate (φ₂ n)
  have hcoordinate_mem (n : ℕ) : monotoneCoordinate n ∈ Set.Icc 0 1 := by
    constructor
    · have hpos := (ξ (m₀ + φ₁ (φ₂ n))).property.1
      exact_mod_cast hpos.le
    · have hpos := (ξ (m₀ + φ₁ (φ₂ n))).property.2.1
      have hsum := (ξ (m₀ + φ₁ (φ₂ n))).property.2.2
      dsimp [monotoneCoordinate, coordinate, directionCoordinate]
      have hsecond : 0 < ((ξ (m₀ + φ₁ (φ₂ n))).val.2 : ℝ) := by
        exact_mod_cast hpos
      linarith
  -- Compactness supplies the limiting first coordinate in the closed unit interval.
  obtain ⟨s, hsIcc, θ, hθ, hcompact⟩ := isCompact_Icc.tendsto_subseq
    (x := monotoneCoordinate) (s := Set.Icc (0 : ℝ) 1) hcoordinate_mem
  let φ : ℕ → ℕ := fun n => φ₁ (φ₂ (θ n))
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hθ)
  have hsignFinal (n : ℕ) : sign (m₀ + φ n) = b := by
    exact hsign (φ₂ (θ n))
  have hcoord : Tendsto (fun n => directionCoordinate (ξ (m₀ + φ n)))
      atTop (𝓝 s) := by
    simpa [φ, monotoneCoordinate, coordinate, Function.comp_def] using hcompact
  have hmonoFinal :
      Monotone (fun n => directionCoordinate (ξ (m₀ + φ n))) ∨
        Antitone (fun n => directionCoordinate (ξ (m₀ + φ n))) := by
    rcases hmono with hm | ha
    · left
      intro i j hij
      exact hm (hθ.monotone hij)
    · right
      intro i j hij
      exact ha (hθ.monotone hij)
  -- The two fixed prefix edges contradict the corresponding axial limits.
  have hspos : 0 < s := by
    by_contra hnot
    have hs0 : s = 0 := by linarith [hsIcc.1]
    rcases hEast with ⟨k, hk, hstep⟩
    have hcalEast (n : ℕ) :
        (if b then Q.plus (ξ (m₀ + φ n)) ω else Q.minus (ξ (m₀ + φ n)) ω)
          (π k) (π k + e₁) = ω (π k) := by
      have h := hcal (m₀ + φ n) (by omega) k (by omega)
      rw [hsignFinal n] at h
      simpa [hstep] using h
    have haxis := (Q.axes_on_event ω hω (π k) b).2.2.2
    have hindex : Tendsto (fun n => ξ (m₀ + φ n)) atTop
        (comap (fun ζ : Direction => (ζ.val.1 : ℝ)) (𝓝 0)) := by
      apply tendsto_comap_iff.2
      simpa [directionCoordinate, Function.comp_def, hs0] using hcoord
    have hdiverge : Tendsto
        (fun n =>
          (if b then Q.plus (ξ (m₀ + φ n)) ω else Q.minus (ξ (m₀ + φ n)) ω)
            (π k) (π k + e₁)) atTop atTop := by
      exact haxis.comp hindex
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_atTop.1 hdiverge) (ω (π k) + 1))
    have hle := hN N le_rfl
    rw [hcalEast N] at hle
    linarith
  have hslt : s < 1 := by
    by_contra hnot
    have hs1 : s = 1 := by linarith [hsIcc.2]
    rcases hNorth with ⟨k, hk, hstep⟩
    have hcalNorth (n : ℕ) :
        (if b then Q.plus (ξ (m₀ + φ n)) ω else Q.minus (ξ (m₀ + φ n)) ω)
          (π k) (π k + e₂) = ω (π k) := by
      have h := hcal (m₀ + φ n) (by omega) k (by omega)
      rw [hsignFinal n] at h
      simpa [hstep] using h
    have haxis := (Q.axes_on_event ω hω (π k) b).2.1
    have hindex : Tendsto (fun n => ξ (m₀ + φ n)) atTop
        (comap (fun ζ : Direction => (ζ.val.1 : ℝ)) (𝓝 1)) := by
      apply tendsto_comap_iff.2
      simpa [directionCoordinate, Function.comp_def, hs1] using hcoord
    have hdiverge : Tendsto
        (fun n =>
          (if b then Q.plus (ξ (m₀ + φ n)) ω else Q.minus (ξ (m₀ + φ n)) ω)
            (π k) (π k + e₂)) atTop atTop := by
      exact haxis.comp hindex
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_atTop.1 hdiverge) (ω (π k) + 1))
    have hle := hN N le_rfl
    rw [hcalNorth N] at hle
    linarith
  have hcalFinal (n k : ℕ) (hk : k < m₀ + φ n) :
      (if b then Q.plus (ξ (m₀ + φ n)) ω else Q.minus (ξ (m₀ + φ n)) ω)
        (π k) (π (k + 1)) = ω (π k) := by
    have h := hcal (m₀ + φ n) (by omega) k hk
    rw [hsignFinal n] at h
    exact h
  exact ⟨φ, hφ, b, s, hsignFinal, hmonoFinal, hcoord, hspos, hslt, hcalFinal⟩

end LPP.NoThreeGeodesics
