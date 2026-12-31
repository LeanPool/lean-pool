/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemann

/-!
# Measurable Busemann functions of rays

Finite-target passage differences define a measurable field for each environment and ray, with
value zero when the limit does not exist. On the geodesic-ray domain this field equals A_π in
Theorem 3.5(g) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

private theorem measurable_finiteTargetDifference_comp
    {α : Type*} [MeasurableSpace α]
    (ω : α → WeightEnvironment) (π : α → (ℕ → Lattice))
    (hω : Measurable ω) (hπ : Measurable π) (x y : Lattice) (n : ℕ) :
    Measurable (fun a => finiteTargetDifference (ω a) (π a) x y n) := by
  -- Evaluate the countable target coordinate after taking a measurable product.
  have hPair : Measurable
      (fun a : α => ((ω a, π a n) : WeightEnvironment × Lattice)) := by
    exact hω.prodMk ((measurable_pi_apply n).comp hπ)
  have hJoint : Measurable
      (fun p : WeightEnvironment × Lattice =>
        finiteTargetDifference p.1 (fun _ => p.2) x y n) := by
    apply measurable_from_prod_countable_left
    intro v
    simpa using measurable_finiteTargetDifference (fun _ => v) x y n
  have hEq : (fun a => finiteTargetDifference (ω a) (π a) x y n) =
      fun a => finiteTargetDifference (ω a) (fun _ => π a n) x y n := by
    funext a
    rfl
  rw [hEq]
  exact hJoint.comp hPair

private theorem geodesicBusemannVersion_eq_limitOrZero
    (ω : WeightEnvironment) (π : ℕ → Lattice) (x y : Lattice) :
    geodesicBusemannVersion ω π x y =
      limitOrZero (fun n => finiteTargetDifference ω π x y n) := by
  classical
  unfold geodesicBusemannVersion limitOrZero
  by_cases h : ∃ r : ℝ,
      Tendsto (finiteTargetDifference ω π x y) atTop (𝓝 r)
  · rcases h with ⟨r, hr⟩
    have hExists : ∃ r : ℝ,
        Tendsto (finiteTargetDifference ω π x y) atTop (𝓝 r) := ⟨r, hr⟩
    calc
      (if ∃ a : ℝ, Tendsto (finiteTargetDifference ω π x y) atTop (𝓝 a) then
          limUnder atTop (finiteTargetDifference ω π x y) else 0) = r := by
        simp [hExists, hr.limUnder_eq]
      _ = limitOrZero (fun n => finiteTargetDifference ω π x y n) :=
        (limitOrZero_eq_of_tendsto _ _ hr).symm
  · simp [h]

/--
The passage-limit field in `eq:Api`, set to zero when the limit fails to exist, is measurable
for any measurable choice of environment and ray.
-/
theorem Proof.measurable_geodesicBusemannVersion
    {α : Type*} [MeasurableSpace α]
    (ω : α → WeightEnvironment) (π : α → (ℕ → Lattice))
    (hω : Measurable ω) (hπ : Measurable π) (x y : Lattice) :
    Measurable (fun a => geodesicBusemannVersion (ω a) (π a) x y) := by
  -- The finite-target values form a measurable sequence, including zero defaults.
  have hFinite (n : ℕ) :
      Measurable (fun a => finiteTargetDifference (ω a) (π a) x y n) :=
    measurable_finiteTargetDifference_comp ω π hω hπ x y n
  have hLimit : Measurable (fun a => limitOrZero
      (fun n => finiteTargetDifference (ω a) (π a) x y n)) :=
    measurable_limitOrZero
      (fun n a => finiteTargetDifference (ω a) (π a) x y n) hFinite
  -- Replace the unique-limit definition by the measurable defaulted limit.
  have hEq : (fun a => geodesicBusemannVersion (ω a) (π a) x y) =
      fun a => limitOrZero
        (fun n => finiteTargetDifference (ω a) (π a) x y n) := by
    funext a
    exact geodesicBusemannVersion_eq_limitOrZero (ω a) (π a) x y
  rw [hEq]
  exact hLimit

/--
For a geodesic ray that escapes in both coordinates, the measurable passage-limit field equals
`A[ω, π]` in `eq:Api`.
-/
theorem Proof.geodesicBusemannVersion_eq
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (ω : GeodesicBusemannEnvironment μ hμ hmoment)
    (π : GeodesicBusemannRay ω.val) :
    geodesicBusemannVersion ω.val π.val = A[ω, π] := by
  classical
  -- The characterization of A_π gives passage limits for every pair of lattice sites.
  have hCharacterization := Proof.geodesicBusemann_characterization μ hμ hmoment ω π
  have hLimits := hCharacterization.1.1
  ext x y
  have hReachEventually : ∀ᶠ n : ℕ in atTop,
      x ≤ π.val n ∧ y ≤ π.val n := by
    filter_upwards
      [(tendsto_atTop.1 π.property.2.1 x.1), (tendsto_atTop.1 π.property.2.1 y.1),
        (tendsto_atTop.1 π.property.2.2 x.2), (tendsto_atTop.1 π.property.2.2 y.2)]
      with n hxx hxy hyx hyy
    exact ⟨⟨hxx, hyx⟩, ⟨hxy, hyy⟩⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hReachEventually
  have hReach (n : ℕ) : x ≤ π.val (N + n) ∧ y ≤ π.val (N + n) := by
    apply hN (N + n)
    exact Nat.le_add_right N n
  have hTail : Tendsto
      (fun n : ℕ => finiteTargetDifference ω.val π.val x y (N + n))
      atTop (𝓝 ((A[ω, π]) x y)) := by
    have hPassage := hLimits x y N (hReach 0).1 (hReach 0).2
    -- The default is inactive after the chosen reachable target index.
    have hEq : (fun n : ℕ => finiteTargetDifference ω.val π.val x y (N + n)) =
        fun n => lastPassage ω.val x (natDisplacement x (π.val (N + n))) -
          lastPassage ω.val y (natDisplacement y (π.val (N + n))) := by
      funext n
      simp [finiteTargetDifference, hReach n]
    rw [hEq]
    exact hPassage
  have hTail' : Tendsto
      (fun n : ℕ => finiteTargetDifference ω.val π.val x y (n + N))
      atTop (𝓝 ((A[ω, π]) x y)) := by
    simpa only [Nat.add_comm] using hTail
  have hFull : Tendsto (finiteTargetDifference ω.val π.val x y)
      atTop (𝓝 ((A[ω, π]) x y)) :=
    (tendsto_add_atTop_iff_nat N).mp hTail'
  rw [geodesicBusemannVersion_eq_limitOrZero]
  exact limitOrZero_eq_of_tendsto _ _ hFull

end LPP.NoThreeGeodesics
