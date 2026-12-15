/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.RingTheory.Finiteness.Prod
public import LeanPool.TopologyByExample.Theorems.PuncturedLoops
public import LeanPool.TopologyByExample.Operators.WedgeAt
public import LeanPool.TopologyByExample.Spaces.CWManifoldLandmarks
public import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.CWComplexOperators
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples2
public import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris

/-!
# Compact connected CW-complex landmarks: products with `S¹`, bounded 2-manifolds, and stick spaces

This file provides three families of results for the compact connected CW-complexes study:

1. **Homology of `Circle × Y`**: consequences of the Mayer–Vietoris Künneth splitting
   `singularHomologyCircleProdSuccEquiv` for rational acyclicity, torsion-free integral homology,
   finitely generated integral homology, and vanishing Euler characteristic, instantiated for
   `Circle × ThreeSphere` (`S¹ × S³`) and `Circle × RealProjectiveThreeSpace` (`S¹ × ℝP³`).
2. **Closed square (`unitInterval × unitInterval`) and closed annulus (`Circle × unitInterval`)**:
   Brouwer fixed-point property, non-homogeneity (via `HasNullHomotopicPuncturedLoops`), failure of
   topological group structure, non-1-dimensionality, and finitely many homeomorphism orbits.
3. **Stick attachment `CWStick X x₀` (`X ∨ [0, 1]`) and three landmark spaces**:
   a general CW-complex, homotopy-equivalence, cut-point fixed-point, and orbit-finiteness theory
   for attaching a closed interval `[0, 1]` at a basepoint `x₀ : X`, instantiated with complete
   28-property profiles for `TorusStick` (`T² ∨ [0, 1]`), `ThreeSphereStick` (`S³ ∨ [0, 1]`), and
   `RP3Stick` (`ℝP³ ∨ [0, 1]`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function Metric
open TopologyByExample.CWComplexes TopologyByExample.CWManifolds
open TopologyByExample.OpenProblems.Solutions.TbeOp4583
open scoped unitInterval HSpaces

universe u

namespace TopologyByExample

/-! ### Part 1: Homology of `Circle × Y` via Mayer–Vietoris -/

section CircleProdHomology

/-- For any commutative ring `R` and path-connected space `Y`,
`H_0(Circle × Y; R) ≃ₗ[R] H_0(Y; R)`. -/
def singularHomologyCircleProdZeroEquiv (R : Type) [CommRing R]
    (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y] :
    SingularHomology R (Circle × Y) 0 ≃ₗ[R] SingularHomology R Y 0 :=
  haveI : PathConnectedSpace (EuclSphere 1) := euclSphere_pathConnected 0
  haveI : PathConnectedSpace Circle :=
    pathConnectedSpace_of_homotopyEquiv circleHomeomorphEuclSphereOne.toHomotopyEquiv
  (pathConnectedSingularHomologyZeroEquiv (X := Circle × Y) R).trans
    (pathConnectedSingularHomologyZeroEquiv (X := Y) R).symm

/-- `Circle × Y` is never rationally acyclic, for any space `Y`. -/
theorem circleProd_not_rationallyAcyclic (Y : Type) [TopologicalSpace Y] :
    ¬RationallyAcyclicSpace (Circle × Y) := by
  intro hR
  have : PathConnectedSpace (Circle × Y) := hR.pathConnected
  have : PathConnectedSpace Y :=
    (Prod.snd_surjective (α := Circle)).pathConnectedSpace continuous_snd
  have hsub1 : Subsingleton (SingularHomology ℚ (Circle × Y) 1) := hR.vanish 1 le_rfl
  let e : SingularHomology ℚ (Circle × Y) 1 ≃ₗ[ℚ]
      SingularHomology ℚ Y 1 × SingularHomology ℚ Y 0 :=
    singularHomologyCircleProdSuccEquiv ℚ Y 0
  have hsubP : Subsingleton (SingularHomology ℚ Y 1 × SingularHomology ℚ Y 0) :=
    e.symm.toEquiv.subsingleton
  have hsub0 : Subsingleton (SingularHomology ℚ Y 0) :=
    ⟨fun a b ↦ congrArg Prod.snd (@Subsingleton.elim _ hsubP (0, a) (0, b))⟩
  have hsubQ : Subsingleton ℚ :=
    (pathConnectedSingularHomologyZeroEquiv (X := Y) ℚ).symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- If `Y` is path-connected with torsion-free integral homology, then `Circle × Y` has
torsion-free integral homology. -/
theorem circleProd_torsionFreeHomology (Y : Type) [TopologicalSpace Y]
    [PathConnectedSpace Y] [hTF : TorsionFreeHomologySpace Y] :
    TorsionFreeHomologySpace (Circle × Y) := by
  refine ⟨fun n x k hk hkx ↦ ?_⟩
  cases n with
  | zero =>
    let e := singularHomologyCircleProdZeroEquiv ℤ Y
    apply e.injective
    rw [map_zero]
    have h0 : k • e x = 0 := by rw [← map_nsmul, hkx, map_zero]
    exact hTF.out 0 (e x) k hk h0
  | succ m =>
    let e := singularHomologyCircleProdSuccEquiv ℤ Y m
    apply e.injective
    rw [map_zero]
    have h0 : k • e x = 0 := by rw [← map_nsmul, hkx, map_zero]
    have h1 : (e x).1 = 0 := hTF.out (m + 1) (e x).1 k hk (congrArg Prod.fst h0)
    have h2 : (e x).2 = 0 := hTF.out m (e x).2 k hk (congrArg Prod.snd h0)
    exact Prod.ext h1 h2

/-- Helper: if `P ≃ₗ[R] M × N` with both `M` and `N` finitely generated, then `P` is finitely
generated (avoids the `ℤ`-module instance diamond on `M × N`). -/
private lemma module_finite_of_linearEquiv_prod {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    [Module.Finite R M] [Module.Finite R N] (e : (M × N) ≃ₗ[R] P) : Module.Finite R P :=
  Module.Finite.equiv e

/-- If `Y` is path-connected with finitely generated integral homology, then `Circle × Y` has
finitely generated integral homology. -/
theorem circleProd_finitelyGeneratedHomology (Y : Type) [TopologicalSpace Y]
    [PathConnectedSpace Y] [hFG : FinitelyGeneratedHomologySpace Y] :
    FinitelyGeneratedHomologySpace (Circle × Y) := by
  obtain ⟨N, hvan⟩ := hFG.bounded
  refine ⟨⟨N + 1, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : Subsingleton (SingularHomology ℤ Y (m + 1)) := hvan (m + 1) (by omega)
    have : Subsingleton (SingularHomology ℤ Y m) := hvan m (by omega)
    exact (singularHomologyCircleProdSuccEquiv ℤ Y m).toEquiv.subsingleton
  · cases n with
    | zero =>
      have := hFG.fg 0
      exact Module.Finite.equiv (singularHomologyCircleProdZeroEquiv ℤ Y).symm
    | succ m =>
      have := hFG.fg (m + 1)
      have := hFG.fg m
      exact module_finite_of_linearEquiv_prod (singularHomologyCircleProdSuccEquiv ℤ Y m).symm

/-- If `Y` is path-connected with bounded finite-dimensional rational homology, then
`Circle × Y` has Euler characteristic zero (the alternating sum telescopes via
`β_{n+1}(S¹ × Y) = β_{n+1}(Y) + β_n(Y)`). -/
theorem circleProd_eulerCharacteristicZero (Y : Type) [TopologicalSpace Y]
    [PathConnectedSpace Y] {N : ℕ}
    (hvan : ∀ n : ℕ, N ≤ n → Subsingleton (SingularHomology ℚ Y n))
    (hfin : ∀ n : ℕ, Module.Finite ℚ (SingularHomology ℚ Y n)) :
    EulerCharacteristicZeroSpace (Circle × Y) := by
  refine ⟨N + 1, fun n hn ↦ ?_, fun n ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : Subsingleton (SingularHomology ℚ Y (m + 1)) := hvan (m + 1) (by omega)
    have : Subsingleton (SingularHomology ℚ Y m) := hvan m (by omega)
    exact (singularHomologyCircleProdSuccEquiv ℚ Y m).toEquiv.subsingleton
  · cases n with
    | zero =>
      have := hfin 0
      exact Module.Finite.equiv (singularHomologyCircleProdZeroEquiv ℚ Y).symm
    | succ m =>
      have := hfin (m + 1)
      have := hfin m
      exact Module.Finite.equiv (singularHomologyCircleProdSuccEquiv ℚ Y m).symm
  · have hfr0 : Module.finrank ℚ (SingularHomology ℚ (Circle × Y) 0) =
        Module.finrank ℚ (SingularHomology ℚ Y 0) :=
      (singularHomologyCircleProdZeroEquiv ℚ Y).finrank_eq
    have hfrSucc : ∀ m : ℕ, Module.finrank ℚ (SingularHomology ℚ (Circle × Y) (m + 1)) =
        Module.finrank ℚ (SingularHomology ℚ Y (m + 1)) +
          Module.finrank ℚ (SingularHomology ℚ Y m) := fun m ↦ by
      have := hfin (m + 1)
      have := hfin m
      rw [(singularHomologyCircleProdSuccEquiv ℚ Y m).finrank_eq, Module.finrank_prod]
    have htelescope : ∀ k : ℕ,
        ∑ n ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ n * (Module.finrank ℚ (SingularHomology ℚ (Circle × Y) n) : ℤ) =
        (-1 : ℤ) ^ k * (Module.finrank ℚ (SingularHomology ℚ Y k) : ℤ) := by
      intro k
      induction k with
      | zero => simp [hfr0]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, hfrSucc k]
        push_cast
        rw [pow_succ]
        ring
    rw [htelescope N]
    have : Subsingleton (SingularHomology ℚ Y N) := hvan N le_rfl
    rw [Module.finrank_zero_of_subsingleton]
    simp

/-- If `Y` is path-connected and has Euler characteristic zero, then `Circle × Y` has Euler
characteristic zero. -/
theorem circleProd_eulerCharacteristicZero_of_eulerCharacteristicZero (Y : Type)
    [TopologicalSpace Y] [PathConnectedSpace Y] [hE : EulerCharacteristicZeroSpace Y] :
    EulerCharacteristicZeroSpace (Circle × Y) := by
  obtain ⟨N, hvan, hfin, _⟩ := hE.out
  exact circleProd_eulerCharacteristicZero Y hvan hfin

/-- `Circle × ThreeSphere` (`S¹ × S³`) is not rationally acyclic. -/
theorem circleCrossThreeSphere_not_rationallyAcyclic :
    ¬RationallyAcyclicSpace (Circle × ThreeSphere) :=
  circleProd_not_rationallyAcyclic ThreeSphere

/-- `Circle × ThreeSphere` (`S¹ × S³`) has torsion-free integral homology. -/
theorem circleCrossThreeSphere_torsionFreeHomology :
    TorsionFreeHomologySpace (Circle × ThreeSphere) := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  have : TorsionFreeHomologySpace ThreeSphere := threeSphere_torsionFreeHomology
  exact circleProd_torsionFreeHomology ThreeSphere

/-- `Circle × ThreeSphere` (`S¹ × S³`) has finitely generated integral homology. -/
theorem circleCrossThreeSphere_finitelyGeneratedHomology :
    FinitelyGeneratedHomologySpace (Circle × ThreeSphere) := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  have : FinitelyGeneratedHomologySpace ThreeSphere := threeSphere_finitelyGeneratedHomology
  exact circleProd_finitelyGeneratedHomology ThreeSphere

/-- `Circle × ThreeSphere` (`S¹ × S³`) has Euler characteristic zero. -/
theorem circleCrossThreeSphere_eulerCharacteristicZero :
    EulerCharacteristicZeroSpace (Circle × ThreeSphere) := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  have : EulerCharacteristicZeroSpace ThreeSphere := threeSphere_eulerCharacteristicZero
  exact circleProd_eulerCharacteristicZero_of_eulerCharacteristicZero ThreeSphere

/-- `Circle × RealProjectiveThreeSpace` (`S¹ × ℝP³`) is not rationally acyclic. -/
theorem circleCrossRP3_not_rationallyAcyclic :
    ¬RationallyAcyclicSpace (Circle × RealProjectiveThreeSpace) :=
  circleProd_not_rationallyAcyclic RealProjectiveThreeSpace

/-- `Circle × RealProjectiveThreeSpace` (`S¹ × ℝP³`) has finitely generated integral homology. -/
theorem circleCrossRP3_finitelyGeneratedHomology :
    FinitelyGeneratedHomologySpace (Circle × RealProjectiveThreeSpace) := by
  have : PathConnectedSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_pathConnectedSpace
  have : FinitelyGeneratedHomologySpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_finitelyGeneratedHomology
  exact circleProd_finitelyGeneratedHomology RealProjectiveThreeSpace

/-- `Circle × RealProjectiveThreeSpace` (`S¹ × ℝP³`) has Euler characteristic zero. -/
theorem circleCrossRP3_eulerCharacteristicZero :
    EulerCharacteristicZeroSpace (Circle × RealProjectiveThreeSpace) := by
  have : PathConnectedSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_pathConnectedSpace
  have : EulerCharacteristicZeroSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_eulerCharacteristicZero
  exact circleProd_eulerCharacteristicZero_of_eulerCharacteristicZero RealProjectiveThreeSpace

end CircleProdHomology

/-! ### Part 2: Closed square (`unitInterval × unitInterval`) and closed annulus (`Circle × I`) -/

section IntervalAndSquareHelpers

/-- Reflection `t ↦ 1 - t` as an autohomeomorphism of `unitInterval`. -/
def flipUnitInterval : I ≃ₜ I where
  toFun t := ⟨1 - t.val, by linarith [t.property.2], by linarith [t.property.1]⟩
  invFun t := ⟨1 - t.val, by linarith [t.property.2], by linarith [t.property.1]⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := Subtype.ext (by simp)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

@[simp]
lemma flipUnitInterval_zero : flipUnitInterval (0 : I) = 1 := by ext; norm_num [flipUnitInterval]

@[simp]
lemma flipUnitInterval_one : flipUnitInterval (1 : I) = 0 := by ext; norm_num [flipUnitInterval]

/-- Piecewise-linear endpoint-fixing autohomeomorphism of `unitInterval` mapping `1/2 ↦ r` for
any interior point `r ∈ (0, 1)`. -/
def intervalMidHomeo (r : Ioo (0 : ℝ) 1) : I ≃ₜ I := by
  have hr0 : 0 < r.val := r.property.1
  have hr1 : r.val < 1 := r.property.2
  let f : ℝ → ℝ := fun t ↦
    if t ≤ 1 / 2 then (2 * r.val) * t else r.val + (2 * (1 - r.val)) * (t - 1 / 2)
  let g : ℝ → ℝ := fun t ↦
    if t ≤ r.val then t / (2 * r.val) else 1 / 2 + (t - r.val) / (2 * (1 - r.val))
  have hf_mem : ∀ t : I, f t.val ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    by_cases ht : t.val ≤ 1 / 2
    · simp only [f, ht, ↓reduceIte]
      exact ⟨by nlinarith [t.property.1], by nlinarith⟩
    · simp only [f, ht, ↓reduceIte]
      exact ⟨by nlinarith, by nlinarith [t.property.2]⟩
  have hg_mem : ∀ t : I, g t.val ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    by_cases ht : t.val ≤ r.val
    · simp only [g, ht, ↓reduceIte]
      refine ⟨div_nonneg t.property.1 (by linarith), ?_⟩
      rw [div_le_iff₀ (by linarith)]; linarith
    · simp only [g, ht, ↓reduceIte]
      refine ⟨by
        have := div_nonneg (sub_nonneg.2 (not_le.1 ht).le) (by linarith : (0 : ℝ) ≤ 2 * (1 - r.val))
        linarith, ?_⟩
      have : (t.val - r.val) / (2 * (1 - r.val)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith [t.property.2]
      linarith
  have hcf : Continuous f := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
    rw [ht]; ring
  have hcg : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
    rw [ht]; field_simp [hr0.ne']; ring
  exact
    { toFun := fun t ↦ ⟨f t.val, hf_mem t⟩
      invFun := fun t ↦ ⟨g t.val, hg_mem t⟩
      left_inv := fun t ↦ Subtype.ext (by
        dsimp only
        by_cases ht : t.val ≤ 1 / 2
        · have hft : f t.val ≤ r.val := by simp only [f, ht, ↓reduceIte]; nlinarith
          have hg1 : g (f t.val) = f t.val / (2 * r.val) := ite_eq_left hft
          have hf1 : f t.val = (2 * r.val) * t.val := ite_eq_left ht
          rw [hg1, hf1]; field_simp [hr0.ne']
        · have hft : ¬(f t.val ≤ r.val) := by
            simp only [f, ht, ↓reduceIte]; push Not at ht ⊢; nlinarith
          have hg1 : g (f t.val) = 1 / 2 + (f t.val - r.val) / (2 * (1 - r.val)) :=
            ite_eq_right hft
          have hf1 : f t.val = r.val + (2 * (1 - r.val)) * (t.val - 1 / 2) := ite_eq_right ht
          have h1r : (1 - r.val) ≠ 0 := by linarith
          rw [hg1, hf1]; field_simp [h1r]; ring)
      right_inv := fun t ↦ Subtype.ext (by
        dsimp only
        by_cases ht : t.val ≤ r.val
        · have hgt : g t.val ≤ 1 / 2 := by
            simp only [g, ht, ↓reduceIte]; rw [div_le_iff₀ (by linarith)]; linarith
          have hf1 : f (g t.val) = (2 * r.val) * g t.val := ite_eq_left hgt
          have hg1 : g t.val = t.val / (2 * r.val) := ite_eq_left ht
          rw [hf1, hg1]; field_simp [hr0.ne']
        · have hgt : ¬(g t.val ≤ 1 / 2) := by
            simp only [g, ht, ↓reduceIte]; push Not at ht ⊢
            have : 0 < (t.val - r.val) / (2 * (1 - r.val)) :=
              div_pos (by linarith) (by linarith)
            linarith
          have hf1 : f (g t.val) = r.val + (2 * (1 - r.val)) * (g t.val - 1 / 2) :=
            ite_eq_right hgt
          have hg1 : g t.val = 1 / 2 + (t.val - r.val) / (2 * (1 - r.val)) := ite_eq_right ht
          have h1r : (1 - r.val) ≠ 0 := by linarith
          rw [hf1, hg1]; field_simp [h1r]; ring)
      continuous_toFun := (hcf.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hcg.comp continuous_subtype_val).subtype_mk _ }

@[simp]
lemma intervalMidHomeo_zero (r : Ioo (0 : ℝ) 1) : intervalMidHomeo r 0 = 0 := by
  ext; simp [intervalMidHomeo]

@[simp]
lemma intervalMidHomeo_one (r : Ioo (0 : ℝ) 1) : intervalMidHomeo r 1 = 1 := by
  ext
  change (if (1 : ℝ) ≤ 1 / 2 then (2 * r.val) * 1 else r.val + (2 * (1 - r.val)) * (1 - 1 / 2)) = 1
  rw [ite_eq_right (by norm_num)]; ring

/-- `intervalMidHomeo r` sends `1 / 2` to `r`. -/
lemma intervalMidHomeo_half (r : Ioo (0 : ℝ) 1) :
    intervalMidHomeo r ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨r.val, r.property.1.le, r.property.2.le⟩ := by
  ext
  change (if (1 / 2 : ℝ) ≤ 1 / 2 then (2 * r.val) * (1 / 2) else _) = r.val
  rw [ite_eq_left le_rfl]; ring

/-- Homeomorphism between `ℝ` and the open interval `(0, 1)`, sending `0 ↦ 1/2`. -/
private def realHomeomorphIoo : ℝ ≃ₜ Ioo (0 : ℝ) 1 := by
  have hmem : ∀ t : ℝ, (1 + t / (1 + |t|)) / 2 ∈ Ioo (0 : ℝ) 1 := fun t ↦ by
    have hpos : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have hlt1 : |t| / (1 + |t|) < 1 := (div_lt_one hpos).mpr (by linarith)
    have hdiv : |t / (1 + |t|)| < 1 := by rwa [abs_div, abs_of_pos hpos]
    rcases abs_lt.mp hdiv with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  exact
    { toFun := fun t ↦ ⟨(1 + t / (1 + |t|)) / 2, hmem t⟩
      invFun := fun u ↦ (2 * u.val - 1) / (1 - |2 * u.val - 1|)
      left_inv := fun t ↦ by
        have hpos : 0 < 1 + |t| := by linarith [abs_nonneg t]
        have h1 : 2 * ((1 + t / (1 + |t|)) / 2) - 1 = t / (1 + |t|) := by ring
        dsimp only
        rw [h1, abs_div, abs_of_pos hpos]
        have hden : 1 - |t| / (1 + |t|) = 1 / (1 + |t|) := by field_simp [hpos.ne']; ring
        rw [hden]
        field_simp [hpos.ne']
      right_inv := fun u ↦ by
        apply Subtype.ext
        set s : ℝ := 2 * u.val - 1
        have hs_lt : |s| < 1 := abs_lt.mpr ⟨by linarith [u.property.1], by linarith [u.property.2]⟩
        have hden : 0 < 1 - |s| := by linarith
        have habs : |s / (1 - |s|)| = |s| / (1 - |s|) := by rw [abs_div, abs_of_pos hden]
        have hsum : 1 + |s / (1 - |s|)| = 1 / (1 - |s|) := by
          rw [habs]; field_simp [hden.ne']; ring
        dsimp only
        change (1 + (s / (1 - |s|)) / (1 + |s / (1 - |s|)|)) / 2 = u.val
        rw [hsum]
        have hsimp : (s / (1 - |s|)) / (1 / (1 - |s|)) = s := by field_simp [hden.ne']
        rw [hsimp]
        dsimp only [s]; ring
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.add (continuous_id.div (continuous_const.add continuous_abs)
          fun t ↦ by change 1 + |t| ≠ 0; linarith [abs_nonneg t])).div_const 2) hmem
      continuous_invFun :=
        ((continuous_const.mul continuous_subtype_val).sub continuous_const).div
          (continuous_const.sub
            ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs)
          fun u ↦ by
            have h : |2 * u.val - 1| < 1 :=
              abs_lt.mpr ⟨by linarith [u.property.1], by linarith [u.property.2]⟩
            linarith }

/-- The inclusion `Ioo (0 : ℝ) 1 → I` is an open embedding. -/
private lemma isOpenEmbedding_iooToI :
    IsOpenEmbedding (fun u : Ioo (0 : ℝ) 1 ↦ (⟨u.val, u.property.1.le, u.property.2.le⟩ : I)) := by
  let f : Ioo (0 : ℝ) 1 → I := fun u ↦ ⟨u.val, u.property.1.le, u.property.2.le⟩
  have hrange : range f = {t : I | 0 < t.val ∧ t.val < 1} := by
    ext t
    simp only [mem_range, mem_ofPred_eq, f]
    constructor
    · rintro ⟨u, rfl⟩; exact u.property
    · rintro ⟨h0, h1⟩; exact ⟨⟨t.val, h0, h1⟩, rfl⟩
  have hind : IsInducing f :=
    IsInducing.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsInducing.subtypeVal
  refine ⟨⟨hind, fun a b h ↦ Subtype.ext (congrArg (Subtype.val : I → ℝ) h)⟩, ?_⟩
  rw [hrange]
  exact (isOpen_Ioi.preimage continuous_subtype_val).inter
    (isOpen_Iio.preimage continuous_subtype_val)

/-- The inclusion `Set.Ico (0 : ℝ) 1 → I` is an open embedding. -/
private lemma isOpenEmbedding_icoToI :
    IsOpenEmbedding (fun y : Set.Ico (0 : ℝ) 1 ↦ (⟨y.val, y.property.1, y.property.2.le⟩ : I)) := by
  let f : Set.Ico (0 : ℝ) 1 → I := fun y ↦ ⟨y.val, y.property.1, y.property.2.le⟩
  have hrange : range f = {t : I | t.val < 1} := by
    ext t
    simp only [mem_range, mem_ofPred_eq, f]
    constructor
    · rintro ⟨y, rfl⟩; exact y.property.2
    · intro h1; exact ⟨⟨t.val, t.property.1, h1⟩, rfl⟩
  have hind : IsInducing f :=
    IsInducing.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsInducing.subtypeVal
  refine ⟨⟨hind, fun a b h ↦ Subtype.ext (congrArg (Subtype.val : I → ℝ) h)⟩, ?_⟩
  rw [hrange]
  exact isOpen_Iio.preimage continuous_subtype_val

end IntervalAndSquareHelpers

section ClosedSquareLandmarks

/-- Homeomorphism between `unitInterval × unitInterval` and `Fin 2 → unitInterval`. -/
def unitIntervalSqHomeomorphFin2 : (I × I) ≃ₜ (Fin 2 → I) where
  toFun p i := Fin.cases p.1 (fun _ ↦ p.2) i
  invFun f := (f 0, f 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1)

/-- The closed square `unitInterval × unitInterval` has the fixed-point property (Brouwer). -/
theorem unitInterval_sq_fixedPointProperty : FixedPointProperty (I × I) :=
  (Homeomorph.fixedPointProperty_iff unitIntervalSqHomeomorphFin2).mpr
    (PolishSpaces.fixedPointProperty_fin_unitInterval 2)

/-- The closed square `unitInterval × unitInterval` is not homogeneous (boundary points satisfy
`HasNullHomotopicPuncturedLoops` while interior points do not). -/
theorem unitInterval_sq_not_homogeneous : ¬HomogeneousSpace (I × I) := by
  intro hhom
  let φ₁ : ℝ → I := fun t ↦
    ⟨(realHomeomorphIoo t).val, (realHomeomorphIoo t).property.1.le,
      (realHomeomorphIoo t).property.2.le⟩
  let φ₂ : Set.Ico (0 : ℝ) 1 → I := fun y ↦ ⟨y.val, y.property.1, y.property.2.le⟩
  have hφ₁ : IsOpenEmbedding φ₁ := isOpenEmbedding_iooToI.comp realHomeomorphIoo.isOpenEmbedding
  have hφ₂ : IsOpenEmbedding φ₂ := isOpenEmbedding_icoToI
  let φ : ℝ × Set.Ico (0 : ℝ) 1 → I × I := Prod.map φ₁ φ₂
  have hφ : IsOpenEmbedding φ := hφ₁.prodMap hφ₂
  let q0 : ℝ × Set.Ico (0 : ℝ) 1 := (0, ⟨0, le_rfl, zero_lt_one⟩)
  let q1 : ℝ × Set.Ico (0 : ℝ) 1 := (0, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hbdy : HasNullHomotopicPuncturedLoops (I × I) (φ q0) :=
    (hasNullHomotopicPuncturedLoops_iff_of_isOpenEmbedding hφ q0).mp
      (closedHalfPlane_boundary_loops 0)
  have hint : ¬HasNullHomotopicPuncturedLoops (I × I) (φ q1) := fun h ↦
    closedHalfPlane_interior_not_loops 0 ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num)
      ((hasNullHomotopicPuncturedLoops_iff_of_isOpenEmbedding hφ q1).mpr h)
  obtain ⟨e, he⟩ := hhom.out (φ q0) (φ q1)
  exact hint (he ▸ hasNullHomotopicPuncturedLoops_of_homeomorph e hbdy)

/-- The closed square `unitInterval × unitInterval` does not admit a topological group structure. -/
theorem unitInterval_sq_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure (I × I) := by
  intro ⟨hgrp, htop⟩
  let _ : Group (I × I) := hgrp
  have _ : IsTopologicalGroup (I × I) := htop
  exact unitInterval_sq_not_homogeneous (topologicalGroup_homogeneous (I × I))

/-- The closed square `unitInterval × unitInterval` has finitely many homeomorphism orbits
(at most three representatives: interior `(1/2, 1/2)`, corner `(0, 0)`, and edge midpoint
`(1/2, 0)`). -/
theorem unitInterval_sq_finitelyManyOrbits : FinitelyManyOrbitsSpace (I × I) := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨{(half, half), ((0 : I), (0 : I)), (half, (0 : I))},
    ((finite_singleton _).insert _).insert _, fun ⟨x, y⟩ ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨(0, 0), by simp, Homeomorph.refl _, rfl⟩
    · by_cases hy1 : y = 1
      · subst hy1
        refine ⟨(0, 0), by simp, (Homeomorph.refl I).prodCongr flipUnitInterval, ?_⟩
        ext <;> simp
      · have hy : y.val ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne y.property.1 (fun h ↦ hy0 (Subtype.ext h.symm)),
           lt_of_le_of_ne y.property.2 (fun h ↦ hy1 (Subtype.ext h))⟩
        refine ⟨(half, 0), by simp,
          ((intervalMidHomeo ⟨y.val, hy⟩).prodCongr (Homeomorph.refl I)).trans
            (Homeomorph.prodComm I I), ?_⟩
        ext
        · simp
        · change (intervalMidHomeo ⟨y.val, hy⟩ half).val = y.val
          rw [intervalMidHomeo_half]
  · by_cases hx1 : x = 1
    · subst hx1
      by_cases hy0 : y = 0
      · subst hy0
        refine ⟨(0, 0), by simp, flipUnitInterval.prodCongr (Homeomorph.refl I), ?_⟩
        ext <;> simp
      · by_cases hy1 : y = 1
        · subst hy1
          refine ⟨(0, 0), by simp, flipUnitInterval.prodCongr flipUnitInterval, ?_⟩
          ext <;> simp
        · have hy : y.val ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne y.property.1 (fun h ↦ hy0 (Subtype.ext h.symm)),
             lt_of_le_of_ne y.property.2 (fun h ↦ hy1 (Subtype.ext h))⟩
          refine ⟨(half, 0), by simp,
            (((intervalMidHomeo ⟨y.val, hy⟩).prodCongr (Homeomorph.refl I)).trans
              (Homeomorph.prodComm I I)).trans (flipUnitInterval.prodCongr (Homeomorph.refl I)), ?_⟩
          ext
          · simp
          · change (intervalMidHomeo ⟨y.val, hy⟩ half).val = y.val
            rw [intervalMidHomeo_half]
    · have hx : x.val ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne x.property.1 (fun h ↦ hx0 (Subtype.ext h.symm)),
         lt_of_le_of_ne x.property.2 (fun h ↦ hx1 (Subtype.ext h))⟩
      by_cases hy0 : y = 0
      · subst hy0
        refine ⟨(half, 0), by simp,
          (intervalMidHomeo ⟨x.val, hx⟩).prodCongr (Homeomorph.refl I), ?_⟩
        ext
        · change (intervalMidHomeo ⟨x.val, hx⟩ half).val = x.val
          rw [intervalMidHomeo_half]
        · simp
      · by_cases hy1 : y = 1
        · subst hy1
          refine ⟨(half, 0), by simp, (intervalMidHomeo ⟨x.val, hx⟩).prodCongr flipUnitInterval, ?_⟩
          ext
          · change (intervalMidHomeo ⟨x.val, hx⟩ half).val = x.val
            rw [intervalMidHomeo_half]
          · simp
        · have hy : y.val ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne y.property.1 (fun h ↦ hy0 (Subtype.ext h.symm)),
             lt_of_le_of_ne y.property.2 (fun h ↦ hy1 (Subtype.ext h))⟩
          refine ⟨(half, half), by simp,
            (intervalMidHomeo ⟨x.val, hx⟩).prodCongr (intervalMidHomeo ⟨y.val, hy⟩), ?_⟩
          ext
          · change (intervalMidHomeo ⟨x.val, hx⟩ half).val = x.val
            rw [intervalMidHomeo_half]
          · change (intervalMidHomeo ⟨y.val, hy⟩ half).val = y.val
            rw [intervalMidHomeo_half]

end ClosedSquareLandmarks

section ClosedAnnulusLandmarks

/-- The closed annulus `Circle × unitInterval` does not have dimension at most `1` (it contains a
closed embedded copy of `unitInterval × unitInterval`). -/
theorem circle_prod_unitInterval_not_dimAtMostOne : ¬DimAtMostOneSpace (Circle × I) := by
  intro hdim
  let f : I × I → Circle × I := fun p ↦ (Circle.exp (p.1 : ℝ), p.2)
  have hf_cont : Continuous f :=
    (Circle.exp.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hf_inj : Function.Injective f := fun p q hpq ↦ by
    rcases Prod.mk.inj hpq with ⟨h1, h2⟩
    have h1' : (p.1 : ℝ) = (q.1 : ℝ) :=
      Circle.exp_injOn_Icc (by linarith [Real.two_le_pi]) p.1.property q.1.property h1
    exact Prod.ext (Subtype.ext h1') h2
  have hf_emb : IsClosedEmbedding f := hf_cont.isClosedEmbedding hf_inj
  exact PolishSpaces.not_dimAtMostOneSpace_unitInterval_sq
    (PolishSpaces.dimAtMostOneSpace_of_isClosedEmbedding hf_emb)

/-- The closed annulus `Circle × unitInterval` is not homogeneous (boundary points satisfy
`HasNullHomotopicPuncturedLoops` while interior points do not). -/
theorem circle_prod_unitInterval_not_homogeneous : ¬HomogeneousSpace (Circle × I) := by
  intro hhom
  obtain ⟨eCirc⟩ := Circle.nonempty_onePoint_real_homeomorph
  have hφ₁ : IsOpenEmbedding (fun t : ℝ ↦ eCirc (OnePoint.some t)) :=
    eCirc.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hφ₂ : IsOpenEmbedding
      (fun y : Set.Ico (0 : ℝ) 1 ↦ (⟨y.val, y.property.1, y.property.2.le⟩ : I)) :=
    isOpenEmbedding_icoToI
  let φ : ℝ × Set.Ico (0 : ℝ) 1 → Circle × I :=
    Prod.map (fun t : ℝ ↦ eCirc (OnePoint.some t))
      (fun y : Set.Ico (0 : ℝ) 1 ↦ ⟨y.val, y.property.1, y.property.2.le⟩)
  have hφ : IsOpenEmbedding φ := hφ₁.prodMap hφ₂
  let q0 : ℝ × Set.Ico (0 : ℝ) 1 := (0, ⟨0, le_rfl, zero_lt_one⟩)
  let q1 : ℝ × Set.Ico (0 : ℝ) 1 := (0, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hbdy : HasNullHomotopicPuncturedLoops (Circle × I) (φ q0) :=
    (hasNullHomotopicPuncturedLoops_iff_of_isOpenEmbedding hφ q0).mp
      (closedHalfPlane_boundary_loops 0)
  have hint : ¬HasNullHomotopicPuncturedLoops (Circle × I) (φ q1) := fun h ↦
    closedHalfPlane_interior_not_loops 0 ⟨1 / 2, by norm_num, by norm_num⟩ (by norm_num)
      ((hasNullHomotopicPuncturedLoops_iff_of_isOpenEmbedding hφ q1).mpr h)
  obtain ⟨e, he⟩ := hhom.out (φ q0) (φ q1)
  exact hint (he ▸ hasNullHomotopicPuncturedLoops_of_homeomorph e hbdy)

/-- The closed annulus `Circle × unitInterval` does not admit a topological group structure. -/
theorem circle_prod_unitInterval_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure (Circle × I) := by
  intro ⟨hgrp, htop⟩
  let _ : Group (Circle × I) := hgrp
  have _ : IsTopologicalGroup (Circle × I) := htop
  exact circle_prod_unitInterval_not_homogeneous (topologicalGroup_homogeneous (Circle × I))

/-- The closed annulus `Circle × unitInterval` has finitely many homeomorphism orbits (2 orbits:
boundary `Circle × {0, 1}` and interior `Circle × (0, 1)`). -/
theorem circle_prod_unitInterval_finitelyManyOrbits : FinitelyManyOrbitsSpace (Circle × I) := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨{((1 : Circle), (0 : I)), ((1 : Circle), half)},
    (finite_singleton _).insert _, fun ⟨z, t⟩ ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨(1, 0), by simp, (Homeomorph.mulLeft z).prodCongr (Homeomorph.refl I), ?_⟩
    simp
  · by_cases ht1 : t = 1
    · subst ht1
      refine ⟨(1, 0), by simp, (Homeomorph.mulLeft z).prodCongr flipUnitInterval, ?_⟩
      simp
    · have ht : t.val ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm)),
         lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))⟩
      refine ⟨(1, half), by simp,
        (Homeomorph.mulLeft z).prodCongr (intervalMidHomeo ⟨t.val, ht⟩), ?_⟩
      apply Prod.ext
      · simp
      · apply Subtype.ext
        change (intervalMidHomeo ⟨t.val, ht⟩ half).val = t.val
        rw [intervalMidHomeo_half]

end ClosedAnnulusLandmarks

/-! ### Part 3: Generic stick-attachment `CWStick X x₀` (`X ∨ [0, 1]`) -/

/-- Attaching a closed interval `[0, 1]` to a space `X` at a basepoint `x₀ : X` (`X ∨ [0, 1]`),
implemented as `WedgeAt X unitInterval x₀ 0`. -/
abbrev CWStick (X : Type u) (x₀ : X) : Type u := WedgeAt X I x₀ 0

section CWStickTheory

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The tip `inr 1` of the attached stick in `CWStick X x₀`. -/
def cwStickTip : CWStick X x₀ := WedgeAt.inr 1

/-- The midpoint `inr (1/2)` of the attached stick in `CWStick X x₀`. -/
def cwStickMid : CWStick X x₀ := WedgeAt.inr ⟨1 / 2, by norm_num, by norm_num⟩

/-- `CWStick X x₀` is Hausdorff whenever `X` is Hausdorff. -/
theorem cwStick_t2Space [T2Space X] : T2Space (CWStick X x₀) :=
  (WedgeAt.t2Space_iff isClosed_singleton isClosed_singleton).mpr ⟨inferInstance, inferInstance⟩

/-- `CWStick X x₀` is compact whenever `X` is compact. -/
theorem cwStick_compactSpace [CompactSpace X] : CompactSpace (CWStick X x₀) := by
  rw [← isCompact_univ_iff, ← WedgeAt.range_inl_union_range_inr]
  exact (isCompact_range WedgeAt.continuous_inl).union (isCompact_range WedgeAt.continuous_inr)

/-- `CWStick X x₀` is path-connected whenever `X` is path-connected. -/
theorem cwStick_pathConnectedSpace [PathConnectedSpace X] :
    PathConnectedSpace (CWStick X x₀) := by
  have hI : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  have hpp : PathPreconnectedSpace (CWStick X x₀) :=
    (WedgeAt.pathPreconnectedSpace_iff (x₀ := x₀) (y₀ := (0 : I))).mpr
      ⟨⟨PathConnectedSpace.joined⟩, ⟨hI.joined⟩⟩
  exact ⟨⟨WedgeAt.glue⟩, hpp.joined⟩

/-- `CWStick X x₀` is connected whenever `X` is connected. -/
theorem cwStick_connectedSpace [PreconnectedSpace X] : ConnectedSpace (CWStick X x₀) := by
  have : PreconnectedSpace (CWStick X x₀) :=
    (WedgeAt.preconnectedSpace_iff (x₀ := x₀) (y₀ := (0 : I))).mpr ⟨inferInstance, inferInstance⟩
  exact ⟨⟨WedgeAt.glue⟩⟩

omit [TopologicalSpace X] in
/-- `CWStick X x₀` is always nontrivial (since `glue ≠ inr 1`). -/
theorem cwStick_nontrivial : Nontrivial (CWStick X x₀) :=
  WedgeAt.nontrivial_of_right

omit [TopologicalSpace X] in
/-- `CWStick X x₀` is never a subsingleton. -/
theorem cwStick_not_subsingleton : ¬Subsingleton (CWStick X x₀) :=
  have := cwStick_nontrivial (X := X) (x₀ := x₀); not_subsingleton (CWStick X x₀)

/-- Reindexing the basepoint of `CWStick` along a homeomorphism `φ : X ≃ₜ Y`. -/
def cwStickHomeomorphOfHomeomorph {Y : Type u} [TopologicalSpace Y] (φ : X ≃ₜ Y) (x₀ : X) :
    CWStick X x₀ ≃ₜ CWStick Y (φ x₀) where
  toFun := WedgeAt.paste (WedgeAt.inl ∘ φ) WedgeAt.inr
  invFun := WedgeAt.paste (WedgeAt.inl ∘ φ.symm) WedgeAt.inr
  left_inv z := by
    cases z with
    | glue => simp [WedgeAt.paste]
    | left x =>
      have hne : φ x.val ≠ φ x₀ := fun h ↦ x.property (φ.injective h)
      simp only [WedgeAt.paste, comp_apply, WedgeAt.inl_of_ne hne, φ.symm_apply_apply]
      exact WedgeAt.inl_of_ne x.property
    | right t =>
      simp only [WedgeAt.paste, WedgeAt.inr_of_ne t.property]
  right_inv z := by
    cases z with
    | glue => simp [WedgeAt.paste]
    | left y =>
      have hne : φ.symm y.val ≠ x₀ := fun h ↦ y.property (by rw [← φ.apply_symm_apply y.val, h])
      simp only [WedgeAt.paste, comp_apply, WedgeAt.inl_of_ne hne, φ.apply_symm_apply]
      exact WedgeAt.inl_of_ne y.property
    | right t =>
      simp only [WedgeAt.paste, WedgeAt.inr_of_ne t.property]
  continuous_toFun :=
    WedgeAt.continuous_paste (WedgeAt.continuous_inl.comp φ.continuous) WedgeAt.continuous_inr
      (by simp)
  continuous_invFun :=
    WedgeAt.continuous_paste (WedgeAt.continuous_inl.comp φ.symm.continuous) WedgeAt.continuous_inr
      (by simp)

/-- Every nonempty CW-complex has at least one `0`-cell. -/
private lemma cwComplex_exists_zeroCell (cwX : Topology.CWComplex (Set.univ : Set X))
    (x : X) : Nonempty (cwX.cell 0) := by
  have hx : x ∈ ⋃ (n : ℕ) (i : cwX.cell n), cwX.map n i '' Metric.closedBall 0 1 := by
    rw [cwX.union']; trivial
  simp only [mem_iUnion] at hx
  obtain ⟨n, i, _⟩ := hx
  suffices ∀ k : ℕ, cwX.cell k → Nonempty (cwX.cell 0) from this n i
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    intro j
    cases n with
    | zero => exact ⟨j⟩
    | succ m =>
      obtain ⟨J, hJ⟩ := cwX.mapsTo' (m + 1) j
      let v : Fin (m + 1) → ℝ := fun k ↦ if k = 0 then 1 else 0
      have hv : v ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro k; by_cases hk : k = 0 <;> simp [v, hk]
        · have h0 := norm_le_pi_norm v 0
          simpa [v] using h0
      have hmem := hJ hv
      simp only [mem_iUnion, exists_prop] at hmem
      obtain ⟨r, hrlt, j', _, _⟩ := hmem
      exact ih r hrlt j'

private def cwStickLiftCell (cwX : Topology.CWComplex (Set.univ : Set X)) (x₀ : X)
    (n : ℕ) (i : cwX.cell n) : PartialEquiv (Fin n → ℝ) (CWStick X x₀) :=
  { toFun := fun v ↦ WedgeAt.inl (cwX.map n i v)
    invFun := fun z ↦ (cwX.map n i).symm (WedgeAt.retractLeft z)
    source := Metric.ball 0 1
    target := WedgeAt.inl '' (cwX.map n i).target
    map_source' := fun v hv ↦
      ⟨cwX.map n i v, (cwX.map n i).map_source (by rwa [cwX.source_eq]), rfl⟩
    map_target' := fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := hz
      rw [WedgeAt.retractLeft_inl]
      have := (cwX.map n i).map_target hx
      rwa [cwX.source_eq] at this
    left_inv' := fun v hv ↦ by
      rw [WedgeAt.retractLeft_inl]
      exact (cwX.map n i).left_inv (by rwa [cwX.source_eq])
    right_inv' := fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := hz
      rw [WedgeAt.retractLeft_inl, (cwX.map n i).right_inv hx] }

private def cwStickTipMap (X : Type u) (x₀ : X) : PartialEquiv (Fin 0 → ℝ) (CWStick X x₀) :=
  { toFun := fun _ ↦ WedgeAt.inr 1
    invFun := fun _ ↦ Fin.elim0
    source := Metric.ball 0 1
    target := {WedgeAt.inr 1}
    map_source' := fun _ _ ↦ rfl
    map_target' := fun _ _ ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have : ‖(Fin.elim0 : Fin 0 → ℝ)‖ = 0 := by simp [Pi.norm_def]
      linarith
    left_inv' := fun v _ ↦ by ext i; exact i.elim0
    right_inv' := fun _ hx ↦ hx.symm }

private def cwStickStickMap (X : Type u) (x₀ : X) : PartialEquiv (Fin 1 → ℝ) (CWStick X x₀) :=
  { toFun := fun v ↦ WedgeAt.inr (unitIntervalCell1 v)
    invFun := fun z _ ↦
      2 * ((WedgeAt.retractRight (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) z : I) : ℝ) - 1
    source := Metric.ball 0 1
    target := WedgeAt.inr '' {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
    map_source' := fun v hv ↦ by
      have h1 : |v 0| < 1 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_lt (mem_ball_zero_iff.mp hv)
      rcases abs_lt.mp h1 with ⟨hl, hr⟩
      refine ⟨unitIntervalCell1 v, ?_, rfl⟩
      change 0 < (unitIntervalCell1 v : ℝ) ∧ (unitIntervalCell1 v : ℝ) < 1
      rw [unitIntervalCell1_apply_of_mem (Metric.ball_subset_closedBall hv)]
      exact ⟨by linarith, by linarith⟩
    map_target' := fun z hz ↦ by
      obtain ⟨t, ht, rfl⟩ := hz
      rw [WedgeAt.retractRight_inr, mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      intro k; fin_cases k
      rw [Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    left_inv' := fun v hv ↦ by
      ext k; fin_cases k
      rw [WedgeAt.retractRight_inr]
      change 2 * (unitIntervalCell1 v : ℝ) - 1 = v 0
      rw [unitIntervalCell1_apply_of_mem (Metric.ball_subset_closedBall hv)]; ring
    right_inv' := fun z hz ↦ by
      obtain ⟨t, ht, rfl⟩ := hz
      rw [WedgeAt.retractRight_inr]
      congr 1
      apply Subtype.ext
      have hv : (fun _ : Fin 1 ↦ 2 * (t : ℝ) - 1) ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro k; fin_cases k
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [unitIntervalCell1_apply_of_mem hv]; ring }

private lemma cwStickStickMap_image_closedBall (X : Type u) (x₀ : X) :
    cwStickStickMap X x₀ '' Metric.closedBall 0 1 =
      range (WedgeAt.inr (X := X) (x₀ := x₀) (y₀ := (0 : I))) := by
  ext z
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨v, _, rfl⟩; exact ⟨unitIntervalCell1 v, rfl⟩
  · rintro ⟨t, rfl⟩
    let v : Fin 1 → ℝ := fun _ ↦ 2 * (t : ℝ) - 1
    have hv : v ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k; fin_cases k
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    refine ⟨v, hv, ?_⟩
    change WedgeAt.inr (unitIntervalCell1 v) = WedgeAt.inr t
    congr 1; apply Subtype.ext
    rw [unitIntervalCell1_apply_of_mem hv]; dsimp [v]; ring

private lemma cwStickLiftCell_disj_tip (cwX : Topology.CWComplex (Set.univ : Set X)) (x₀ : X)
    (n : ℕ) (i : cwX.cell n) :
    Disjoint (cwStickLiftCell cwX x₀ n i '' Metric.ball 0 1)
      (cwStickTipMap X x₀ '' Metric.ball 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨v, _, rfl⟩ ⟨_, _, heq⟩
  exact one_ne_zero (WedgeAt.inl_eq_inr_iff.mp heq.symm).2

private lemma cwStickLiftCell_disj_stick (cwX : Topology.CWComplex (Set.univ : Set X)) (x₀ : X)
    (n : ℕ) (i : cwX.cell n) :
    Disjoint (cwStickLiftCell cwX x₀ n i '' Metric.ball 0 1)
      (cwStickStickMap X x₀ '' Metric.ball 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨v₁, _, rfl⟩ ⟨v₂, hv₂, heq⟩
  have h0 := (WedgeAt.inl_eq_inr_iff.mp heq.symm).2
  obtain ⟨t, ht, htEq⟩ := (cwStickStickMap X x₀).map_source hv₂
  have hteq : t = 0 := WedgeAt.inr_injective
    (htEq.trans (show cwStickStickMap X x₀ v₂ = WedgeAt.inr 0 from congrArg WedgeAt.inr h0))
  rw [hteq] at ht; exact lt_irrefl (0 : ℝ) ht.1

private lemma cwStickTipMap_disj_stick (X : Type u) (x₀ : X) :
    Disjoint (cwStickTipMap X x₀ '' Metric.ball 0 1)
      (cwStickStickMap X x₀ '' Metric.ball 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨_, _, rfl⟩ ⟨v₂, hv₂, heq⟩
  obtain ⟨t, ht, htEq⟩ := (cwStickStickMap X x₀).map_source hv₂
  have hteq : t = 1 := WedgeAt.inr_injective (htEq.trans heq)
  rw [hteq] at ht; exact lt_irrefl (1 : ℝ) ht.2

private lemma cwStickLiftCell_disj_lift (cwX : Topology.CWComplex (Set.univ : Set X)) (x₀ : X)
    (n₁ : ℕ) (i₁ : cwX.cell n₁) (n₂ : ℕ) (i₂ : cwX.cell n₂)
    (hne : (⟨n₁, i₁⟩ : Σ n, cwX.cell n) ≠ ⟨n₂, i₂⟩) :
    Disjoint (cwStickLiftCell cwX x₀ n₁ i₁ '' Metric.ball 0 1)
      (cwStickLiftCell cwX x₀ n₂ i₂ '' Metric.ball 0 1) := by
  have hd := cwX.pairwiseDisjoint' (Set.mem_univ ⟨n₁, i₁⟩) (Set.mem_univ ⟨n₂, i₂⟩) hne
  rw [disjoint_left]
  rintro _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, heq⟩
  exact disjoint_left.mp hd ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, WedgeAt.inl_injective heq⟩

private abbrev cwStickCell (cwX : Topology.CWComplex (Set.univ : Set X)) : ℕ → Type u
  | 0 => cwX.cell 0 ⊕ PUnit.{u + 1}
  | 1 => cwX.cell 1 ⊕ PUnit.{u + 1}
  | n + 2 => cwX.cell (n + 2)

private def cwStickMapCell (cwX : Topology.CWComplex (Set.univ : Set X)) (x₀ : X) :
    (n : ℕ) → cwStickCell cwX n → PartialEquiv (Fin n → ℝ) (CWStick X x₀)
  | 0, Sum.inl i => cwStickLiftCell cwX x₀ 0 i
  | 0, Sum.inr _ => cwStickTipMap X x₀
  | 1, Sum.inl i => cwStickLiftCell cwX x₀ 1 i
  | 1, Sum.inr _ => cwStickStickMap X x₀
  | n + 2, i => cwStickLiftCell cwX x₀ (n + 2) i

private lemma cwStickMapCell_pairwiseDisjoint (cwX : Topology.CWComplex (Set.univ : Set X))
    (x₀ : X) :
    (Set.univ : Set (Σ n, cwStickCell cwX n)).PairwiseDisjoint
      (fun x ↦ cwStickMapCell cwX x₀ x.1 x.2 '' Metric.ball 0 1) := by
  rintro ⟨n₁, c₁⟩ _ ⟨n₂, c₂⟩ _ hne
  dsimp only [Function.onFun]
  match n₁, c₁, n₂, c₂ with
  | 0, Sum.inl i₁, 0, Sum.inl i₂ =>
    exact cwStickLiftCell_disj_lift cwX x₀ 0 i₁ 0 i₂ (fun h ↦ hne (by
      have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj h).2
      subst hi; rfl))
  | 0, Sum.inl i₁, 0, Sum.inr _ => exact cwStickLiftCell_disj_tip cwX x₀ 0 i₁
  | 0, Sum.inr _, 0, Sum.inl i₂ => exact (cwStickLiftCell_disj_tip cwX x₀ 0 i₂).symm
  | 0, Sum.inr _, 0, Sum.inr _ => exact (hne rfl).elim
  | 0, Sum.inl i₁, 1, Sum.inl i₂ => exact cwStickLiftCell_disj_lift cwX x₀ 0 i₁ 1 i₂ (by simp)
  | 0, Sum.inl i₁, 1, Sum.inr _ => exact cwStickLiftCell_disj_stick cwX x₀ 0 i₁
  | 0, Sum.inr _, 1, Sum.inl i₂ => exact (cwStickLiftCell_disj_tip cwX x₀ 1 i₂).symm
  | 0, Sum.inr _, 1, Sum.inr _ => exact cwStickTipMap_disj_stick X x₀
  | 0, Sum.inl i₁, n₂ + 2, i₂ =>
    exact cwStickLiftCell_disj_lift cwX x₀ 0 i₁ (n₂ + 2) i₂ (by simp)
  | 0, Sum.inr _, n₂ + 2, i₂ => exact (cwStickLiftCell_disj_tip cwX x₀ (n₂ + 2) i₂).symm
  | 1, Sum.inl i₁, 0, Sum.inl i₂ => exact cwStickLiftCell_disj_lift cwX x₀ 1 i₁ 0 i₂ (by simp)
  | 1, Sum.inl i₁, 0, Sum.inr _ => exact cwStickLiftCell_disj_tip cwX x₀ 1 i₁
  | 1, Sum.inr _, 0, Sum.inl i₂ => exact (cwStickLiftCell_disj_stick cwX x₀ 0 i₂).symm
  | 1, Sum.inr _, 0, Sum.inr _ => exact (cwStickTipMap_disj_stick X x₀).symm
  | 1, Sum.inl i₁, 1, Sum.inl i₂ =>
    exact cwStickLiftCell_disj_lift cwX x₀ 1 i₁ 1 i₂ (fun h ↦ hne (by
      have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj h).2
      subst hi; rfl))
  | 1, Sum.inl i₁, 1, Sum.inr _ => exact cwStickLiftCell_disj_stick cwX x₀ 1 i₁
  | 1, Sum.inr _, 1, Sum.inl i₂ => exact (cwStickLiftCell_disj_stick cwX x₀ 1 i₂).symm
  | 1, Sum.inr _, 1, Sum.inr _ => exact (hne rfl).elim
  | 1, Sum.inl i₁, n₂ + 2, i₂ =>
    exact cwStickLiftCell_disj_lift cwX x₀ 1 i₁ (n₂ + 2) i₂ (by simp)
  | 1, Sum.inr _, n₂ + 2, i₂ => exact (cwStickLiftCell_disj_stick cwX x₀ (n₂ + 2) i₂).symm
  | n₁ + 2, i₁, 0, Sum.inl i₂ =>
    exact cwStickLiftCell_disj_lift cwX x₀ (n₁ + 2) i₁ 0 i₂ (by simp)
  | n₁ + 2, i₁, 0, Sum.inr _ => exact cwStickLiftCell_disj_tip cwX x₀ (n₁ + 2) i₁
  | n₁ + 2, i₁, 1, Sum.inl i₂ =>
    exact cwStickLiftCell_disj_lift cwX x₀ (n₁ + 2) i₁ 1 i₂ (by simp)
  | n₁ + 2, i₁, 1, Sum.inr _ => exact cwStickLiftCell_disj_stick cwX x₀ (n₁ + 2) i₁
  | n₁ + 2, i₁, n₂ + 2, i₂ =>
    exact cwStickLiftCell_disj_lift cwX x₀ (n₁ + 2) i₁ (n₂ + 2) i₂ (fun h ↦ hne (by
      rcases Sigma.mk.inj_iff.mp h with ⟨hn, hi⟩
      have h12 : n₁ = n₂ := by omega
      subst h12
      have hi' : i₁ = i₂ := eq_of_heq hi
      subst hi'; rfl))

/-- Attaching a stick at a `0`-cell `cwX.map 0 i₀ 0` of a CW-complex yields a CW-complex. -/
theorem cwStick_cwComplexSpace_of_zeroCell [T2Space X]
    (cwX : Topology.CWComplex (Set.univ : Set X)) (i₀ : cwX.cell 0) :
    CWComplexSpace (CWStick X (cwX.map 0 i₀ 0)) := by
  classical
  let x₀ : X := cwX.map 0 i₀ 0
  have : T2Space (CWStick X x₀) := cwStick_t2Space
  refine ⟨inferInstance, ⟨?_⟩⟩
  let hinjX : ∀ (n : ℕ) (i : cwX.cell n), cwStickCell cwX n := fun n i ↦ match n with
    | 0 => Sum.inl i
    | 1 => Sum.inl i
    | _ + 2 => i
  have hmap_injX : ∀ (n : ℕ) (i : cwX.cell n),
      cwStickMapCell cwX x₀ n (hinjX n i) = cwStickLiftCell cwX x₀ n i := fun n i ↦ by
    match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  have hcont_lift : ∀ (n : ℕ) (i : cwX.cell n),
      ContinuousOn (cwStickLiftCell cwX x₀ n i) (Metric.closedBall 0 1) :=
    fun n i ↦ WedgeAt.continuous_inl.comp_continuousOn (cwX.continuousOn n i)
  have hcont_lift_symm : ∀ (n : ℕ) (i : cwX.cell n),
      ContinuousOn (cwStickLiftCell cwX x₀ n i).symm (cwStickLiftCell cwX x₀ n i).target :=
    fun n i ↦ (cwX.continuousOn_symm n i).comp WedgeAt.continuous_retractLeft.continuousOn
      fun z hz ↦ by
        obtain ⟨x, hx, rfl⟩ := hz
        rwa [WedgeAt.retractLeft_inl]
  have hcont_stick : ContinuousOn (cwStickStickMap X x₀) (Metric.closedBall 0 1) :=
    (WedgeAt.continuous_inr.comp ((continuous_const.max (continuous_const.min
      (((continuous_apply 0).add continuous_const).div_const 2))).subtype_mk _)).continuousOn
  have hcont_stick_symm :
      ContinuousOn (cwStickStickMap X x₀).symm (cwStickStickMap X x₀).target :=
    (continuous_pi fun _ ↦
      (continuous_const.mul (continuous_subtype_val.comp WedgeAt.continuous_retractRight)).sub
        continuous_const).continuousOn
  have hmaps_lift : ∀ (n : ℕ) (i : cwX.cell n),
      ∃ K : Π m, Finset (cwStickCell cwX m),
        MapsTo (cwStickLiftCell cwX x₀ n i) (Metric.sphere 0 1)
          (⋃ (m < n) (j ∈ K m), cwStickMapCell cwX x₀ m j '' Metric.closedBall 0 1) := by
    intro n i
    obtain ⟨J, hJ⟩ := cwX.mapsTo' n i
    refine ⟨fun m ↦ (J m).image (hinjX m), fun v hv ↦ ?_⟩
    have hmem := hJ hv
    simp only [mem_iUnion, exists_prop] at hmem ⊢
    obtain ⟨m, hmn, j, hj, w, hw, hwm⟩ := hmem
    refine ⟨m, hmn, hinjX m j, Finset.mem_image_of_mem _ hj, ?_⟩
    rw [hmap_injX]
    exact ⟨w, hw, congrArg WedgeAt.inl hwm⟩
  exact Topology.CWComplex.mk
    (cell := cwStickCell cwX)
    (map := cwStickMapCell cwX x₀)
    (source_eq := fun n c ↦ by
      match n, c with
      | 0, Sum.inl _ => rfl
      | 0, Sum.inr _ => rfl
      | 1, Sum.inl _ => rfl
      | 1, Sum.inr _ => rfl
      | _ + 2, _ => rfl)
    (continuousOn := fun n c ↦ by
      match n, c with
      | 0, Sum.inl i => exact hcont_lift 0 i
      | 0, Sum.inr _ => exact continuousOn_const
      | 1, Sum.inl i => exact hcont_lift 1 i
      | 1, Sum.inr _ => exact hcont_stick
      | n + 2, i => exact hcont_lift (n + 2) i)
    (continuousOn_symm := fun n c ↦ by
      match n, c with
      | 0, Sum.inl i => exact hcont_lift_symm 0 i
      | 0, Sum.inr _ => exact continuousOn_const
      | 1, Sum.inl i => exact hcont_lift_symm 1 i
      | 1, Sum.inr _ => exact hcont_stick_symm
      | n + 2, i => exact hcont_lift_symm (n + 2) i)
    (pairwiseDisjoint' := cwStickMapCell_pairwiseDisjoint cwX x₀)
    (mapsTo' := fun n c ↦ by
      match n, c with
      | 0, Sum.inl i => exact hmaps_lift 0 i
      | 0, Sum.inr _ =>
        refine ⟨fun _ ↦ ∅, fun v hv ↦ ?_⟩
        rw [Metric.mem_sphere, dist_zero_right] at hv
        have : ‖v‖ = 0 := by simp [Pi.norm_def]
        linarith
      | 1, Sum.inl i => exact hmaps_lift 1 i
      | 1, Sum.inr _ =>
        let J : (m : ℕ) → Finset (cwStickCell cwX m)
          | 0 => {Sum.inl i₀, Sum.inr PUnit.unit}
          | _ + 1 => ∅
        refine ⟨J, fun v hv ↦ ?_⟩
        have hv1 := mem_sphere_zero_iff_norm.mp hv
        have h1 : |v 0| = 1 := le_antisymm
          (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v 0).trans_eq hv1)
          (by
            rw [← hv1]
            exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k ↦ by
              fin_cases k; simp [Real.norm_eq_abs])
        have hmem : v ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1 := Metric.sphere_subset_closedBall hv
        refine Set.mem_iUnion₂.mpr ⟨0, Nat.zero_lt_one, ?_⟩
        rcases (abs_eq zero_le_one).mp h1 with hpos | hneg
        · refine Set.mem_iUnion₂.mpr
            ⟨Sum.inr PUnit.unit, by simp [J], ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
          change WedgeAt.inr 1 = WedgeAt.inr (unitIntervalCell1 v)
          congr 1; apply Subtype.ext
          change (1 : ℝ) = (unitIntervalCell1 v : ℝ)
          rw [unitIntervalCell1_apply_of_mem hmem, hpos]; norm_num
        · refine Set.mem_iUnion₂.mpr
            ⟨Sum.inl i₀, by simp [J], ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
          change WedgeAt.inl x₀ = WedgeAt.inr (unitIntervalCell1 v)
          rw [WedgeAt.inl_base, ← WedgeAt.inr_base (X := X) (x₀ := x₀) (y₀ := (0 : I))]
          congr 1; apply Subtype.ext
          change (0 : ℝ) = (unitIntervalCell1 v : ℝ)
          rw [unitIntervalCell1_apply_of_mem hmem, hneg]; norm_num
      | n + 2, i => exact hmaps_lift (n + 2) i)
    (closed' := fun A _ hA ↦ by
      rw [WedgeAt.isClosed_iff]
      constructor
      · refine cwX.closed' (WedgeAt.inl ⁻¹' A) (Set.subset_univ _) fun n i ↦ ?_
        have hEq : (WedgeAt.inl ⁻¹' A) ∩ cwX.map n i '' Metric.closedBall 0 1 =
            WedgeAt.inl ⁻¹' (A ∩ cwStickMapCell cwX x₀ n (hinjX n i) '' Metric.closedBall 0 1) := by
          ext x
          rw [hmap_injX]
          simp only [mem_inter_iff, mem_preimage, mem_image, cwStickLiftCell]
          constructor
          · rintro ⟨hxA, v, hv, rfl⟩; exact ⟨hxA, v, hv, rfl⟩
          · rintro ⟨hxA, v, hv, heq⟩; exact ⟨hxA, v, hv, WedgeAt.inl_injective heq⟩
        rw [hEq]
        exact (hA n (hinjX n i)).preimage WedgeAt.continuous_inl
      · have hEq : WedgeAt.inr ⁻¹' A =
            WedgeAt.inr ⁻¹'
              (A ∩ cwStickMapCell cwX x₀ 1 (Sum.inr PUnit.unit) '' Metric.closedBall 0 1) := by
          change WedgeAt.inr ⁻¹' A =
            WedgeAt.inr ⁻¹' (A ∩ cwStickStickMap X x₀ '' Metric.closedBall 0 1)
          rw [cwStickStickMap_image_closedBall]
          ext t; simp
        rw [hEq]
        exact (hA 1 (Sum.inr PUnit.unit)).preimage WedgeAt.continuous_inr)
    (union' := by
      ext z
      simp only [mem_iUnion, mem_univ, iff_true]
      cases z with
      | glue =>
        refine ⟨1, Sum.inr PUnit.unit, ?_⟩
        change WedgeAt.glue ∈ cwStickStickMap X x₀ '' Metric.closedBall 0 1
        rw [cwStickStickMap_image_closedBall]; exact ⟨0, WedgeAt.inr_base⟩
      | left x =>
        have hx : x.val ∈ ⋃ (n : ℕ) (i : cwX.cell n), cwX.map n i '' Metric.closedBall 0 1 := by
          rw [cwX.union']; trivial
        simp only [mem_iUnion] at hx
        obtain ⟨n, i, v, hv, hxv⟩ := hx
        refine ⟨n, hinjX n i, ?_⟩
        rw [hmap_injX]
        exact ⟨v, hv, by
          change WedgeAt.inl (cwX.map n i v) = WedgeAt.left x
          rw [hxv, WedgeAt.inl_of_ne x.property]⟩
      | right t =>
        refine ⟨1, Sum.inr PUnit.unit, ?_⟩
        change WedgeAt.right t ∈ cwStickStickMap X x₀ '' Metric.closedBall 0 1
        rw [cwStickStickMap_image_closedBall]; exact ⟨t.val, WedgeAt.inr_of_ne t.property⟩)

/-- Attaching a stick at any basepoint `x₀` of a homogeneous CW-complex `X` yields a CW-complex. -/
theorem cwStick_cwComplexSpace [hCW : CWComplexSpace X] [hH : HomogeneousSpace X] :
    CWComplexSpace (CWStick X x₀) := by
  have : T2Space X := hCW.t2
  obtain ⟨cwX⟩ := hCW.cw
  obtain ⟨i₀⟩ := cwComplex_exists_zeroCell cwX x₀
  obtain ⟨φ, hφ⟩ := hH.out (cwX.map 0 i₀ 0) x₀
  have : CWComplexSpace (CWStick X (cwX.map 0 i₀ 0)) := cwStick_cwComplexSpace_of_zeroCell cwX i₀
  have e : CWStick X (cwX.map 0 i₀ 0) ≃ₜ CWStick X x₀ :=
    hφ ▸ cwStickHomeomorphOfHomeomorph φ (cwX.map 0 i₀ 0)
  exact cwComplexSpace_of_homeomorph e

/-- If `X` does not have covering dimension at most `1`, then neither does `CWStick X x₀`. -/
theorem cwStick_not_dimAtMostOne (h : ¬DimAtMostOneSpace X) :
    ¬DimAtMostOneSpace (CWStick X x₀) := fun _ ↦
  h (PolishSpaces.dimAtMostOneSpace_of_isClosedEmbedding
    (WedgeAt.isClosedEmbedding_inl (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) isClosed_singleton))

/-- The strong deformation retraction homotopy `H : I × CWStick X x₀ → CWStick X x₀` from
`inl ∘ retractLeft` (`t = 0`) to `id` (`t = 1`), fixing `inl x` for every `x : X`. -/
def cwStickRetractHomotopy [T1Space X] :
    ContinuousMap.HomotopyRel
      ((⟨WedgeAt.inl, WedgeAt.continuous_inl⟩ : C(X, CWStick X x₀)).comp
        ⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩)
      (ContinuousMap.id (CWStick X x₀))
      (range (WedgeAt.inl (X := X) (Y := I) (x₀ := x₀) (y₀ := 0))) where
  toFun p := WedgeAt.paste WedgeAt.inl (fun s : I ↦ WedgeAt.inr (p.1 * s)) p.2
  continuous_toFun := by
    let S₁ : Set (I × CWStick X x₀) :=
      Set.univ ×ˢ range (WedgeAt.inl (X := X) (Y := I) (x₀ := x₀) (y₀ := 0))
    let S₂ : Set (I × CWStick X x₀) :=
      Set.univ ×ˢ range (WedgeAt.inr (X := X) (Y := I) (x₀ := x₀) (y₀ := 0))
    have hS₁ : IsClosed S₁ :=
      isClosed_univ.prod (WedgeAt.isClosedEmbedding_inl isClosed_singleton).isClosed_range
    have hS₂ : IsClosed S₂ :=
      isClosed_univ.prod (WedgeAt.isClosedEmbedding_inr isClosed_singleton).isClosed_range
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext ⟨t, z⟩
      simp only [S₁, S₂, mem_union, mem_prod, mem_univ, true_and, iff_true]
      have hz : z ∈ range (WedgeAt.inl (X := X) (Y := I) (x₀ := x₀) (y₀ := 0)) ∪
          range (WedgeAt.inr (X := X) (Y := I) (x₀ := x₀) (y₀ := 0)) := by
        rw [WedgeAt.range_inl_union_range_inr]; trivial
      exact hz
    let F : I × CWStick X x₀ → CWStick X x₀ :=
      fun p ↦ WedgeAt.paste (X := X) (Y := I) (x₀ := x₀) (y₀ := 0)
        WedgeAt.inl (fun s : I ↦ WedgeAt.inr (p.1 * s)) p.2
    have h1 : ContinuousOn F S₁ := by
      refine continuous_snd.continuousOn.congr ?_
      rintro ⟨t, _⟩ ⟨_, x, rfl⟩
      simp [F]
    have h2 : ContinuousOn F S₂ := by
      have hc : Continuous (fun p : I × CWStick X x₀ ↦
          WedgeAt.inr (X := X) (x₀ := x₀) (y₀ := (0 : I)) (p.1 * WedgeAt.retractRight p.2)) :=
        WedgeAt.continuous_inr.comp
          (continuous_fst.mul (WedgeAt.continuous_retractRight.comp continuous_snd))
      refine hc.continuousOn.congr ?_
      rintro ⟨t, _⟩ ⟨_, s, rfl⟩
      dsimp only [F]
      rw [WedgeAt.retractRight_inr]
      exact WedgeAt.paste_inr (X := X) (Y := I) (x₀ := x₀) (y₀ := 0)
        WedgeAt.inl (fun s : I ↦ WedgeAt.inr (t * s)) (by simp) s
    change Continuous F
    rw [← continuousOn_univ, ← hcov]
    exact h1.union_of_isClosed h2 hS₁ hS₂
  map_zero_left z := by
    cases z with
    | glue => simp [WedgeAt.paste, WedgeAt.retractLeft]
    | left x => simp [WedgeAt.paste, WedgeAt.retractLeft, WedgeAt.inl_of_ne x.property]
    | right s => simp [WedgeAt.paste, WedgeAt.retractLeft]
  map_one_left z := by
    cases z with
    | glue => simp [WedgeAt.paste]
    | left x => simp [WedgeAt.paste, WedgeAt.inl_of_ne x.property]
    | right s => simp [WedgeAt.paste, WedgeAt.inr_of_ne s.property]
  prop' t z hz := by
    obtain ⟨x, rfl⟩ := hz
    simp

/-- `CWStick X x₀` is homotopy equivalent to `X` (contracting the stick onto `x₀`). -/
def cwStickHomotopyEquiv [T1Space X] :
    ContinuousMap.HomotopyEquiv (CWStick X x₀) X where
  toFun := ⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩
  invFun := ⟨WedgeAt.inl, WedgeAt.continuous_inl⟩
  left_inv := ⟨(cwStickRetractHomotopy (X := X) (x₀ := x₀)).toHomotopy⟩
  right_inv := by
    have hcomp :
        (⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩ : C(CWStick X x₀, X)).comp
          ⟨WedgeAt.inl, WedgeAt.continuous_inl⟩ = ContinuousMap.id X :=
      ContinuousMap.ext WedgeAt.retractLeft_inl
    rw [hcomp]

/-- `CWStick X x₀` is contractible iff `X` is contractible. -/
theorem cwStick_contractible_iff [T1Space X] :
    ContractibleSpace (CWStick X x₀) ↔ ContractibleSpace X :=
  (cwStickHomotopyEquiv (X := X) (x₀ := x₀)).contractibleSpace_iff

/-- `CWStick X x₀` is simply connected iff `X` is simply connected. -/
theorem cwStick_simplyConnected_iff [T1Space X] :
    SimplyConnectedSpace (CWStick X x₀) ↔ SimplyConnectedSpace X :=
  (cwStickHomotopyEquiv (X := X) (x₀ := x₀)).simplyConnectedSpace_iff

/-- `π₁(CWStick X x₀, inl x) ≃* π₁(X, x)` for every `x : X`. -/
def cwStickFundamentalGroupMulEquiv [T1Space X] (x : X) :
    FundamentalGroup (CWStick X x₀) (WedgeAt.inl x) ≃* FundamentalGroup X x where
  toFun := FundamentalGroup.mapOfEq ⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩
    (WedgeAt.retractLeft_inl x)
  invFun := FundamentalGroup.mapOfEq ⟨WedgeAt.inl, WedgeAt.continuous_inl⟩ rfl
  left_inv g := by
    let r : C(CWStick X x₀, X) := ⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩
    let i : C(X, CWStick X x₀) := ⟨WedgeAt.inl, WedgeAt.continuous_inl⟩
    have h1 := FundamentalGroup.mapOfEq_apply r (WedgeAt.retractLeft_inl x) g
    have h2 := FundamentalGroup.mapOfEq_apply i rfl
      (FundamentalGroup.mapOfEq r (WedgeAt.retractLeft_inl x) g)
    change FundamentalGroup.mapOfEq i rfl
      (FundamentalGroup.mapOfEq r (WedgeAt.retractLeft_inl x) g) = g
    rw [h2, h1]
    rcases g with ⟨p⟩
    refine Quotient.inductionOn p fun γ ↦ ?_
    apply congrArg CategoryTheory.End.of
    apply Quotient.sound
    let H := cwStickRetractHomotopy (X := X) (x₀ := x₀)
    refine ⟨{
      toContinuousMap := ⟨fun q ↦ H (q.1, γ q.2),
        H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩
      map_zero_left := fun t ↦ H.map_zero_left (γ t)
      map_one_left := fun t ↦ H.map_one_left (γ t)
      prop' := fun s t ht ↦ by
        rcases ht with rfl | rfl
        · change H (s, γ 0) = WedgeAt.inl (WedgeAt.retractLeft (γ 0))
          rw [γ.source, WedgeAt.retractLeft_inl]
          exact (H.prop' s (WedgeAt.inl x) ⟨x, rfl⟩).trans (by simp)
        · change H (s, γ 1) = WedgeAt.inl (WedgeAt.retractLeft (γ 1))
          rw [γ.target, WedgeAt.retractLeft_inl]
          exact (H.prop' s (WedgeAt.inl x) ⟨x, rfl⟩).trans (by simp) }⟩
  right_inv g := by
    let r : C(CWStick X x₀, X) := ⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩
    let i : C(X, CWStick X x₀) := ⟨WedgeAt.inl, WedgeAt.continuous_inl⟩
    have h1 := FundamentalGroup.mapOfEq_apply i rfl g
    have h2 := FundamentalGroup.mapOfEq_apply r (WedgeAt.retractLeft_inl x)
      (FundamentalGroup.mapOfEq i rfl g)
    change FundamentalGroup.mapOfEq r (WedgeAt.retractLeft_inl x)
      (FundamentalGroup.mapOfEq i rfl g) = g
    rw [h2, h1]
    rcases g with ⟨p⟩
    refine Quotient.inductionOn p fun γ ↦ ?_
    apply congrArg CategoryTheory.End.of
    apply Quotient.sound
    exact ⟨(Path.Homotopy.refl γ).cast (by ext t; exact (WedgeAt.retractLeft_inl (γ t)).symm) rfl⟩
  map_mul' a b := map_mul (FundamentalGroup.mapOfEq _ _) a b

/-- For path-connected `T₁` `X`, `π₁(CWStick X x₀, z) ≃* π₁(X, x₀)` at every basepoint `z`. -/
def cwStickFundamentalGroupMulEquivAt [T1Space X] [PathConnectedSpace X] (z : CWStick X x₀) :
    FundamentalGroup (CWStick X x₀) z ≃* FundamentalGroup X x₀ :=
  have : PathConnectedSpace (CWStick X x₀) := cwStick_pathConnectedSpace
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z (WedgeAt.inl x₀)).trans
    (cwStickFundamentalGroupMulEquiv x₀)

/-- `CWStick X x₀` has abelian fundamental group iff `X` does (for path-connected `T₁` `X`). -/
theorem cwStick_abelianFundamentalGroup_iff [T1Space X] [PathConnectedSpace X] :
    AbelianFundamentalGroupSpace (CWStick X x₀) ↔ AbelianFundamentalGroupSpace X := by
  constructor
  · intro h
    refine ⟨fun x a b ↦ ?_⟩
    let e := cwStickFundamentalGroupMulEquiv (X := X) (x₀ := x₀) x
    apply e.symm.injective
    rw [map_mul, map_mul]
    exact h.out (WedgeAt.inl x) (e.symm a) (e.symm b)
  · intro h
    refine ⟨fun z a b ↦ ?_⟩
    let e := cwStickFundamentalGroupMulEquivAt (X := X) (x₀ := x₀) z
    apply e.injective
    rw [map_mul, map_mul]
    exact h.out x₀ (e a) (e b)

/-- `CWStick X x₀` has finite fundamental group iff `X` does (for path-connected `T₁` `X`). -/
theorem cwStick_finiteFundamentalGroup_iff [T1Space X] [PathConnectedSpace X] :
    FiniteFundamentalGroupSpace (CWStick X x₀) ↔ FiniteFundamentalGroupSpace X := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_⟩
    have := h.out (WedgeAt.inl x)
    exact Finite.of_equiv _ (cwStickFundamentalGroupMulEquiv (X := X) (x₀ := x₀) x).toEquiv
  · intro h
    refine ⟨fun z ↦ ?_⟩
    have := h.out x₀
    exact Finite.of_equiv _ (cwStickFundamentalGroupMulEquivAt (X := X) (x₀ := x₀) z).symm.toEquiv

/-- `CWStick X x₀` has finitely generated fundamental group iff `X` does (for path-connected `T₁`
`X`). -/
theorem cwStick_finitelyGeneratedFundamentalGroup_iff [T1Space X] [PathConnectedSpace X] :
    FinitelyGeneratedFundamentalGroupSpace (CWStick X x₀) ↔
      FinitelyGeneratedFundamentalGroupSpace X := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_⟩
    have := h.out (WedgeAt.inl x)
    let e := cwStickFundamentalGroupMulEquiv (X := X) (x₀ := x₀) x
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  · intro h
    refine ⟨fun z ↦ ?_⟩
    have := h.out x₀
    let e := (cwStickFundamentalGroupMulEquivAt (X := X) (x₀ := x₀) z).symm
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- `CWStick X x₀` has torsion-free fundamental group iff `X` does (for path-connected `T₁` `X`). -/
theorem cwStick_torsionFreeFundamentalGroup_iff [T1Space X] [PathConnectedSpace X] :
    TorsionFreeFundamentalGroupSpace (CWStick X x₀) ↔ TorsionFreeFundamentalGroupSpace X := by
  constructor
  · intro h
    refine ⟨fun x g n hn hgn ↦ ?_⟩
    let e := cwStickFundamentalGroupMulEquiv (X := X) (x₀ := x₀) x
    apply e.symm.injective
    rw [map_one]
    exact h.out (WedgeAt.inl x) (e.symm g) n hn (by rw [← map_pow, hgn, map_one])
  · intro h
    refine ⟨fun z g n hn hgn ↦ ?_⟩
    let e := cwStickFundamentalGroupMulEquivAt (X := X) (x₀ := x₀) z
    apply e.injective
    rw [map_one]
    exact h.out x₀ (e g) n hn (by rw [← map_pow, hgn, map_one])

/-- Radial `L∞` radius `max_i |2 u_i - 1| ∈ [0, 1]` on the `(m + 1)`-cube `Fin (m + 1) → I`. -/
private def cubeRad {m : ℕ} (u : Fin (m + 1) → I) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun i : Fin (m + 1) ↦ |2 * (u i : ℝ) - 1|

private lemma continuous_cubeRad (m : ℕ) : Continuous (cubeRad (m := m)) := by
  classical
  have hsup : ∀ (s : Finset (Fin (m + 1))) (hs : s.Nonempty),
      Continuous (fun u : Fin (m + 1) → I ↦ s.sup' hs fun i ↦ |2 * (u i : ℝ) - 1|) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | insert a s ha ih =>
      by_cases hse : s.Nonempty
      · have hfun : (fun u : Fin (m + 1) → I ↦
            (insert a s).sup' hs fun i ↦ |2 * (u i : ℝ) - 1|) =
            fun u ↦ max |2 * (u a : ℝ) - 1| (s.sup' hse fun i ↦ |2 * (u i : ℝ) - 1|) := by
          funext u; exact Finset.sup'_insert hse _
        rw [hfun]
        exact (((continuous_const.mul (continuous_subtype_val.comp (continuous_apply a))).sub
          continuous_const).abs).max (ih hse)
      · have hfun : (fun u : Fin (m + 1) → I ↦
            (insert a s).sup' hs fun i ↦ |2 * (u i : ℝ) - 1|) =
            fun u ↦ |2 * (u a : ℝ) - 1| := by
          funext u
          have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
          subst hs0
          exact Finset.sup'_singleton _
        rw [hfun]
        exact ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply a))).sub
          continuous_const).abs
  exact hsup Finset.univ ⟨0, Finset.mem_univ 0⟩

private lemma cubeRad_nonneg {m : ℕ} (u : Fin (m + 1) → I) : 0 ≤ cubeRad u :=
  le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i : Fin (m + 1) ↦ |2 * (u i : ℝ) - 1|) (Finset.mem_univ 0))

private lemma cubeRad_le_one {m : ℕ} (u : Fin (m + 1) → I) : cubeRad u ≤ 1 := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [abs_le]
  exact ⟨by linarith [(u i).property.1], by linarith [(u i).property.2]⟩

private lemma cubeRad_eq_one_of_mem_boundary {m : ℕ} {u : Fin (m + 1) → I}
    (hu : u ∈ Cube.boundary (Fin (m + 1))) : cubeRad u = 1 := by
  apply le_antisymm (cubeRad_le_one u)
  obtain ⟨i, hi | hi⟩ := hu
  · refine le_trans ?_
      (Finset.le_sup' (fun j : Fin (m + 1) ↦ |2 * (u j : ℝ) - 1|) (Finset.mem_univ i))
    rw [hi]; norm_num
  · refine le_trans ?_
      (Finset.le_sup' (fun j : Fin (m + 1) ↦ |2 * (u j : ℝ) - 1|) (Finset.mem_univ i))
    rw [hi]; norm_num

/-- Auxiliary coordinate expansion `(t, x) ↦ clamp((1 + t)(x - 1/2) + 1/2)` on `I × I → I`. -/
private def cubeExpand (t x : I) : I :=
  ⟨max 0 (min 1 ((1 + (t : ℝ)) * ((x : ℝ) - 1 / 2) + 1 / 2)),
    le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

private lemma continuous_cubeExpand : Continuous (fun p : I × I ↦ cubeExpand p.1 p.2) :=
  (continuous_const.max (continuous_const.min
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).add
        continuous_const))).subtype_mk _

private lemma cubeExpand_zero (x : I) : cubeExpand 0 x = x := by
  apply Subtype.ext
  change max 0 (min 1 ((1 + (0 : ℝ)) * ((x : ℝ) - 1 / 2) + 1 / 2)) = (x : ℝ)
  have heq : (1 + (0 : ℝ)) * ((x : ℝ) - 1 / 2) + 1 / 2 = (x : ℝ) := by ring
  rw [heq, min_eq_right x.property.2, max_eq_right x.property.1]

private lemma cubeExpand_boundary {m : ℕ} (t : I) {u : Fin (m + 1) → I}
    (hu : u ∈ Cube.boundary (Fin (m + 1))) :
    (fun i ↦ cubeExpand t (u i)) ∈ Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi | hi⟩ := hu
  · refine ⟨i, Or.inl (Subtype.ext ?_)⟩
    change max 0 (min 1 ((1 + (t : ℝ)) * ((u i : ℝ) - 1 / 2) + 1 / 2)) = 0
    have hui : (u i : ℝ) = 0 := by rw [hi]; rfl
    rw [hui]
    have hle : (1 + (t : ℝ)) * ((0 : ℝ) - 1 / 2) + 1 / 2 ≤ 0 := by linarith [t.property.1]
    rw [min_eq_right (by linarith), max_eq_left hle]
  · refine ⟨i, Or.inr (Subtype.ext ?_)⟩
    change max 0 (min 1 ((1 + (t : ℝ)) * ((u i : ℝ) - 1 / 2) + 1 / 2)) = 1
    have hui : (u i : ℝ) = 1 := by rw [hi]; rfl
    rw [hui]
    have hge : 1 ≤ (1 + (t : ℝ)) * ((1 : ℝ) - 1 / 2) + 1 / 2 := by linarith [t.property.1]
    rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma cubeExpand_one_boundary_of_rad_ge_half {m : ℕ} {u : Fin (m + 1) → I}
    (hr : 1 / 2 ≤ cubeRad u) :
    (fun i ↦ cubeExpand 1 (u i)) ∈ Cube.boundary (Fin (m + 1)) := by
  have ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) ⟨0, Finset.mem_univ 0⟩
    (fun i : Fin (m + 1) ↦ |2 * (u i : ℝ) - 1|)
  have hge : 1 / 2 ≤ |2 * (u i : ℝ) - 1| := by rwa [← hi]
  rcases le_abs.mp hge with h1 | h2
  · refine ⟨i, Or.inr (Subtype.ext ?_)⟩
    change max 0 (min 1 ((1 + (1 : ℝ)) * ((u i : ℝ) - 1 / 2) + 1 / 2)) = 1
    have h1' : 1 ≤ (1 + (1 : ℝ)) * ((u i : ℝ) - 1 / 2) + 1 / 2 := by linarith
    rw [min_eq_left h1', max_eq_right zero_le_one]
  · refine ⟨i, Or.inl (Subtype.ext ?_)⟩
    change max 0 (min 1 ((1 + (1 : ℝ)) * ((u i : ℝ) - 1 / 2) + 1 / 2)) = 0
    have h0' : (1 + (1 : ℝ)) * ((u i : ℝ) - 1 / 2) + 1 / 2 ≤ 0 := by linarith
    rw [min_eq_right (by linarith), max_eq_left h0']

/-- Auxiliary radial collar parameter `clamp(1 - t + t * (2r - 1))` on `I × ℝ → I`. -/
private def collarParam (t : I) (r : ℝ) : I :=
  ⟨max 0 (min 1 (1 - (t : ℝ) + (t : ℝ) * (2 * r - 1))),
    le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

private lemma continuous_collarParam (m : ℕ) :
    Continuous (fun p : I × (Fin (m + 1) → I) ↦ collarParam p.1 (cubeRad p.2)) :=
  (continuous_const.max (continuous_const.min
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_const.mul ((continuous_cubeRad m).comp continuous_snd)).sub
          continuous_const))))).subtype_mk _

private lemma collarParam_half (t : I) : collarParam t (1 / 2) = σ t := by
  apply Subtype.ext
  change max 0 (min 1 (1 - (t : ℝ) + (t : ℝ) * (2 * (1 / 2) - 1))) = 1 - (t : ℝ)
  have h : 1 - (t : ℝ) + (t : ℝ) * (2 * (1 / 2) - 1) = 1 - (t : ℝ) := by ring
  rw [h, min_eq_right (by linarith [t.property.1]), max_eq_right (by linarith [t.property.2])]

private lemma collarParam_one (t : I) : collarParam t 1 = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (1 - (t : ℝ) + (t : ℝ) * (2 * 1 - 1))) = 1
  have h : 1 - (t : ℝ) + (t : ℝ) * (2 * 1 - 1) = 1 := by ring
  rw [h, min_eq_right le_rfl, max_eq_right zero_le_one]

private lemma collarParam_zero (r : ℝ) : collarParam 0 r = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (1 - (0 : ℝ) + (0 : ℝ) * (2 * r - 1))) = 1
  norm_num

/-- Four-step collar deformation showing that every higher-dimensional loop in `CWStick X x₀`
based at a point `right s` on the stick is null-homotopic when `X` is aspherical. -/
private lemma cwStick_pi_right_trivial [T1Space X] [hA : AsphericalSpace X] {m : ℕ}
    (hn : 2 ≤ m + 1) (s : {y : I // y ≠ 0})
    (f : GenLoop (Fin (m + 1)) (CWStick X x₀) (WedgeAt.right s)) :
    (⟦f⟧ : HomotopyGroup.Pi (m + 1) (CWStick X x₀) (WedgeAt.right s)) =
      ⟦⟨ContinuousMap.const _ (WedgeAt.right s), fun _ _ ↦ rfl⟩⟧ := by
  let H := cwStickRetractHomotopy (X := X) (x₀ := x₀)
  have hs_eq : WedgeAt.right s = (WedgeAt.inr s.val : CWStick X x₀) :=
    (WedgeAt.inr_of_ne s.property).symm
  -- Step 1: shrink `f` into the inner cube `cubeRad u ≤ 1/2`.
  let f₁ : GenLoop (Fin (m + 1)) (CWStick X x₀) (WedgeAt.right s) :=
    ⟨⟨fun u ↦ f.val (fun i ↦ cubeExpand 1 (u i)),
      f.val.continuous.comp (continuous_pi fun i ↦
        continuous_cubeExpand.comp (continuous_const.prodMk (continuous_apply i)))⟩,
      fun u hu ↦ f.property _ (cubeExpand_boundary 1 hu)⟩
  have h1 : GenLoop.Homotopic f f₁ := ⟨{
    toContinuousMap := ⟨fun p ↦ f.val (fun i ↦ cubeExpand p.1 (p.2 i)),
      f.val.continuous.comp (continuous_pi fun i ↦
        continuous_cubeExpand.comp
          (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))⟩
    map_zero_left := fun u ↦ congrArg f.val (funext fun i ↦ cubeExpand_zero (u i))
    map_one_left := fun _ ↦ rfl
    prop' := fun t u hu ↦ by
      change f.val (fun i ↦ cubeExpand t (u i)) = f.val u
      rw [f.property _ (cubeExpand_boundary t hu), f.property u hu] }⟩
  have hf₁_outer : ∀ u : Fin (m + 1) → I, 1 / 2 ≤ cubeRad u → f₁.val u = WedgeAt.right s :=
    fun u hr ↦ f.property _ (cubeExpand_one_boundary_of_rad_ge_half hr)
  -- Step 2: apply `H(1 - t, f₁ u)` on `cubeRad u ≤ 1/2` and the stick collar on `≥ 1/2`.
  have hcollar_cont := continuous_collarParam m
  have hH_inr : ∀ (a : I) (b : I),
      H (a, WedgeAt.inr b) = (WedgeAt.inr (a * b) : CWStick X x₀) := fun a b ↦
    WedgeAt.paste_inr WedgeAt.inl (fun y : I ↦ WedgeAt.inr (a * y)) (by simp) b
  let f₂Fun : (Fin (m + 1) → I) → CWStick X x₀ := fun u ↦
    if cubeRad u ≤ 1 / 2 then WedgeAt.inl (WedgeAt.retractLeft (f₁.val u))
    else WedgeAt.inr (collarParam 1 (cubeRad u) * s.val)
  have hf₂_cont : Continuous f₂Fun := by
    refine Continuous.if_le
      (WedgeAt.continuous_inl.comp (WedgeAt.continuous_retractLeft.comp f₁.val.continuous))
      (WedgeAt.continuous_inr.comp
        ((hcollar_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const))
      (continuous_cubeRad m) continuous_const fun u hu ↦ ?_
    rw [hf₁_outer u hu.ge, hs_eq, WedgeAt.retractLeft_inr, WedgeAt.inl_base, hu, collarParam_half]
    simp
  let f₂ : GenLoop (Fin (m + 1)) (CWStick X x₀) (WedgeAt.right s) :=
    ⟨⟨f₂Fun, hf₂_cont⟩, fun u hu ↦ by
      have hr1 : cubeRad u = 1 := cubeRad_eq_one_of_mem_boundary hu
      have hnot : ¬(cubeRad u ≤ 1 / 2) := by linarith
      change f₂Fun u = WedgeAt.right s
      dsimp only [f₂Fun]
      rw [ite_eq_right hnot, hr1, collarParam_one, one_mul, hs_eq]⟩
  have h2 : GenLoop.Homotopic f₁ f₂ := ⟨{
    toContinuousMap := ⟨fun p ↦
        if cubeRad p.2 ≤ 1 / 2 then H (σ p.1, f₁.val p.2)
        else WedgeAt.inr (collarParam p.1 (cubeRad p.2) * s.val),
      Continuous.if_le
        (H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (f₁.val.continuous.comp continuous_snd)))
        (WedgeAt.continuous_inr.comp (hcollar_cont.mul continuous_const))
        ((continuous_cubeRad m).comp continuous_snd) continuous_const fun p hp ↦ by
          rw [hf₁_outer p.2 hp.ge, hs_eq, hH_inr, hp, collarParam_half]⟩
    map_zero_left := fun u ↦ by
      change (if cubeRad u ≤ 1 / 2 then H (σ 0, f₁.val u)
        else WedgeAt.inr (collarParam 0 (cubeRad u) * s.val)) = f₁.val u
      split_ifs with hr
      · rw [unitInterval.symm_zero]; exact H.apply_one (f₁.val u)
      · rw [collarParam_zero, one_mul, ← hs_eq, hf₁_outer u (le_of_not_ge hr)]
    map_one_left := fun u ↦ by
      change (if cubeRad u ≤ 1 / 2 then H (σ 1, f₁.val u)
        else WedgeAt.inr (collarParam 1 (cubeRad u) * s.val)) = f₂Fun u
      dsimp only [f₂Fun]
      split_ifs with hr
      · rw [unitInterval.symm_one]; exact H.apply_zero (f₁.val u)
      · rfl
    prop' := fun t u hu ↦ by
      have hr1 : cubeRad u = 1 := cubeRad_eq_one_of_mem_boundary hu
      have hnot : ¬(cubeRad u ≤ 1 / 2) := by linarith
      change (if cubeRad u ≤ 1 / 2 then _
        else WedgeAt.inr (collarParam t (cubeRad u) * s.val)) = f₁.val u
      rw [ite_eq_right hnot, hr1, collarParam_one, one_mul, ← hs_eq, f₁.property u hu] }⟩
  -- Step 3: null-homotope the inner `X`-loop `retractLeft ∘ f` to `glue`, fixing the collar.
  have hsubX : Subsingleton (HomotopyGroup.Pi (m + 1) X x₀) := hA.out x₀ (m + 1) hn
  let rf₁ : GenLoop (Fin (m + 1)) X x₀ :=
    ⟨⟨fun u ↦ WedgeAt.retractLeft (f.val u),
      WedgeAt.continuous_retractLeft.comp f.val.continuous⟩,
      fun u hu ↦ by
        change WedgeAt.retractLeft (f.val u) = x₀
        rw [f.property u hu, hs_eq, WedgeAt.retractLeft_inr]⟩
  let cx : GenLoop (Fin (m + 1)) X x₀ := ⟨ContinuousMap.const _ x₀, fun _ _ ↦ rfl⟩
  obtain ⟨K⟩ := Quotient.exact (@Subsingleton.elim _ hsubX ⟦rf₁⟧ ⟦cx⟧)
  let f₃Fun : (Fin (m + 1) → I) → CWStick X x₀ := fun u ↦
    if cubeRad u ≤ 1 / 2 then WedgeAt.glue
    else WedgeAt.inr (collarParam 1 (cubeRad u) * s.val)
  have hf₃_cont : Continuous f₃Fun := by
    refine Continuous.if_le continuous_const
      (WedgeAt.continuous_inr.comp
        ((hcollar_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const))
      (continuous_cubeRad m) continuous_const fun u hu ↦ by
        rw [hu, collarParam_half]; simp
  let f₃ : GenLoop (Fin (m + 1)) (CWStick X x₀) (WedgeAt.right s) :=
    ⟨⟨f₃Fun, hf₃_cont⟩, fun u hu ↦ by
      have hr1 : cubeRad u = 1 := cubeRad_eq_one_of_mem_boundary hu
      have hnot : ¬(cubeRad u ≤ 1 / 2) := by linarith
      change f₃Fun u = WedgeAt.right s
      dsimp only [f₃Fun]
      rw [ite_eq_right hnot, hr1, collarParam_one, one_mul, hs_eq]⟩
  have h3 : GenLoop.Homotopic f₂ f₃ := ⟨{
    toContinuousMap := ⟨fun p ↦
        if cubeRad p.2 ≤ 1 / 2 then WedgeAt.inl (K (p.1, fun i ↦ cubeExpand 1 (p.2 i)))
        else WedgeAt.inr (collarParam 1 (cubeRad p.2) * s.val),
      Continuous.if_le
        (WedgeAt.continuous_inl.comp (K.continuous.comp
          (continuous_fst.prodMk (continuous_pi fun i ↦
            continuous_cubeExpand.comp (continuous_const.prodMk
              ((continuous_apply i).comp continuous_snd))))))
        (WedgeAt.continuous_inr.comp
          ((hcollar_cont.comp (continuous_const.prodMk continuous_snd)).mul continuous_const))
        ((continuous_cubeRad m).comp continuous_snd) continuous_const fun p hp ↦ by
          have hK : K (p.1, fun i ↦ cubeExpand 1 (p.2 i)) = x₀ :=
            (K.prop' p.1 _ (cubeExpand_one_boundary_of_rad_ge_half hp.ge)).trans
              (rf₁.property _ (cubeExpand_one_boundary_of_rad_ge_half hp.ge))
          rw [hK, WedgeAt.inl_base, hp, collarParam_half]; simp⟩
    map_zero_left := fun u ↦ by
      change (if cubeRad u ≤ 1 / 2 then WedgeAt.inl (K (0, fun i ↦ cubeExpand 1 (u i)))
        else WedgeAt.inr (collarParam 1 (cubeRad u) * s.val)) = f₂Fun u
      dsimp only [f₂Fun]
      split_ifs with hr
      · rw [K.apply_zero]; rfl
      · rfl
    map_one_left := fun u ↦ by
      change (if cubeRad u ≤ 1 / 2 then WedgeAt.inl (K (1, fun i ↦ cubeExpand 1 (u i)))
        else WedgeAt.inr (collarParam 1 (cubeRad u) * s.val)) = f₃Fun u
      dsimp only [f₃Fun]
      split_ifs with hr
      · rw [K.apply_one]; exact WedgeAt.inl_base
      · rfl
    prop' := fun t u hu ↦ by
      have hr1 : cubeRad u = 1 := cubeRad_eq_one_of_mem_boundary hu
      have hnot : ¬(cubeRad u ≤ 1 / 2) := by linarith
      change (if cubeRad u ≤ 1 / 2 then _
        else WedgeAt.inr (collarParam 1 (cubeRad u) * s.val)) = f₂Fun u
      simp only [f₂Fun, hnot, ↓reduceIte] }⟩
  -- Step 4: contract the radial collar inside the stick `[0, s]` to constant `inr s`.
  let blend (t : I) (u : Fin (m + 1) → I) : I :=
    ⟨(t : ℝ) + (1 - (t : ℝ)) * (collarParam 1 (cubeRad u) : ℝ),
      by nlinarith [t.property.1, t.property.2, (collarParam 1 (cubeRad u)).property.1],
      by nlinarith [t.property.1, t.property.2, (collarParam 1 (cubeRad u)).property.2]⟩
  have hblend_cont : Continuous (fun p : I × (Fin (m + 1) → I) ↦ blend p.1 p.2) :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (hcollar_cont.comp
            (continuous_const.prodMk continuous_snd))))) _
  have h4 : GenLoop.Homotopic f₃ ⟨ContinuousMap.const _ (WedgeAt.right s), fun _ _ ↦ rfl⟩ :=
    ⟨{
      toContinuousMap := ⟨fun p ↦ WedgeAt.inr (blend p.1 p.2 * s.val),
        WedgeAt.continuous_inr.comp (hblend_cont.mul continuous_const)⟩
      map_zero_left := fun u ↦ by
        change WedgeAt.inr (blend 0 u * s.val) = f₃Fun u
        have hsub : blend 0 u = collarParam 1 (cubeRad u) := by
          apply Subtype.ext
          change (0 : ℝ) + (1 - (0 : ℝ)) * (collarParam 1 (cubeRad u) : ℝ) = _
          ring
        rw [hsub]
        dsimp only [f₃Fun]
        split_ifs with hr
        · have hc0 : collarParam 1 (cubeRad u) = 0 := by
            apply Subtype.ext
            change max 0 (min 1 (1 - (1 : ℝ) + (1 : ℝ) * (2 * cubeRad u - 1))) = 0
            have hle : 1 - (1 : ℝ) + (1 : ℝ) * (2 * cubeRad u - 1) ≤ 0 := by linarith
            rw [min_eq_right (by linarith), max_eq_left hle]
          rw [hc0, zero_mul, WedgeAt.inr_base]
        · rfl
      map_one_left := fun u ↦ by
        change WedgeAt.inr (blend 1 u * s.val) = WedgeAt.right s
        have hsub : blend 1 u = 1 := by
          apply Subtype.ext
          change (1 : ℝ) + (1 - (1 : ℝ)) * (collarParam 1 (cubeRad u) : ℝ) = 1
          ring
        rw [hsub, one_mul, ← hs_eq]
      prop' := fun t u hu ↦ by
        have hr1 : cubeRad u = 1 := cubeRad_eq_one_of_mem_boundary hu
        have hc1 : (collarParam 1 (cubeRad u) : ℝ) = 1 := by rw [hr1, collarParam_one]; rfl
        have hsub : blend t u = 1 := by
          apply Subtype.ext
          change (t : ℝ) + (1 - (t : ℝ)) * (collarParam 1 (cubeRad u) : ℝ) = 1
          rw [hc1]; ring
        change WedgeAt.inr (blend t u * s.val) = f₃.val u
        rw [hsub, one_mul, ← hs_eq, f₃.property u hu] }⟩
  exact Quotient.sound (((h1.trans h2).trans h3).trans h4)

/-- `CWStick X x₀` is aspherical iff `X` is aspherical (for `T₁` `X`). -/
theorem cwStick_aspherical_iff [T1Space X] :
    AsphericalSpace (CWStick X x₀) ↔ AsphericalSpace X := by
  constructor
  · intro hA
    refine ⟨fun x n hn ↦ ⟨fun q₁ q₂ ↦ ?_⟩⟩
    have hsub : Subsingleton (HomotopyGroup.Pi n (CWStick X x₀) (WedgeAt.inl x)) :=
      hA.out (WedgeAt.inl x) n hn
    refine Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ ↦ ?_
    let g₁ : GenLoop (Fin n) (CWStick X x₀) (WedgeAt.inl x) :=
      ⟨⟨WedgeAt.inl ∘ f₁.val, WedgeAt.continuous_inl.comp f₁.val.continuous⟩,
        fun u hu ↦ by change WedgeAt.inl (f₁.val u) = WedgeAt.inl x; rw [f₁.property u hu]⟩
    let g₂ : GenLoop (Fin n) (CWStick X x₀) (WedgeAt.inl x) :=
      ⟨⟨WedgeAt.inl ∘ f₂.val, WedgeAt.continuous_inl.comp f₂.val.continuous⟩,
        fun u hu ↦ by change WedgeAt.inl (f₂.val u) = WedgeAt.inl x; rw [f₂.property u hu]⟩
    obtain ⟨H⟩ := Quotient.exact (@Subsingleton.elim _ hsub ⟦g₁⟧ ⟦g₂⟧)
    apply Quotient.sound
    refine ⟨{
      toContinuousMap := ⟨fun p ↦ WedgeAt.retractLeft (H p),
        WedgeAt.continuous_retractLeft.comp H.continuous⟩
      map_zero_left := fun u ↦ by
        change WedgeAt.retractLeft (H (0, u)) = f₁.val u
        rw [H.apply_zero u]; exact WedgeAt.retractLeft_inl (f₁.val u)
      map_one_left := fun u ↦ by
        change WedgeAt.retractLeft (H (1, u)) = f₂.val u
        rw [H.apply_one u]; exact WedgeAt.retractLeft_inl (f₂.val u)
      prop' := fun t u hu ↦ by
        change WedgeAt.retractLeft (H (t, u)) = f₁.val u
        have hp : H (t, u) = g₁.val u := H.prop' t u hu
        rw [hp]; exact WedgeAt.retractLeft_inl (f₁.val u) }⟩
  · intro hA
    refine ⟨fun z n hn ↦ ⟨fun q₁ q₂ ↦ ?_⟩⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    suffices htriv : ∀ (f : GenLoop (Fin (m + 1)) (CWStick X x₀) z),
        (⟦f⟧ : HomotopyGroup.Pi (m + 1) (CWStick X x₀) z) =
          ⟦⟨ContinuousMap.const _ z, fun _ _ ↦ rfl⟩⟧ by
      refine Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ ↦ (htriv f₁).trans (htriv f₂).symm
    intro f
    let H := cwStickRetractHomotopy (X := X) (x₀ := x₀)
    cases z with
    | glue =>
      have hsubX : Subsingleton (HomotopyGroup.Pi (m + 1) X x₀) := hA.out x₀ (m + 1) hn
      let rf : GenLoop (Fin (m + 1)) X x₀ :=
        ⟨⟨WedgeAt.retractLeft ∘ f.val, WedgeAt.continuous_retractLeft.comp f.val.continuous⟩,
          fun u hu ↦ by change WedgeAt.retractLeft (f.val u) = x₀; rw [f.property u hu]; rfl⟩
      let cx : GenLoop (Fin (m + 1)) X x₀ := ⟨ContinuousMap.const _ x₀, fun _ _ ↦ rfl⟩
      obtain ⟨K⟩ := Quotient.exact (@Subsingleton.elim _ hsubX ⟦rf⟧ ⟦cx⟧)
      let irf : GenLoop (Fin (m + 1)) (CWStick X x₀) WedgeAt.glue :=
        ⟨⟨WedgeAt.inl ∘ rf.val, WedgeAt.continuous_inl.comp rf.val.continuous⟩,
          fun u hu ↦ by
            change WedgeAt.inl (rf.val u) = WedgeAt.glue
            rw [rf.property u hu, WedgeAt.inl_base]⟩
      have hstep1 : GenLoop.Homotopic f irf :=
        ⟨ContinuousMap.HomotopyRel.symm {
          toContinuousMap := ⟨fun p ↦ H (p.1, f.val p.2),
            H.continuous.comp (continuous_fst.prodMk (f.val.continuous.comp continuous_snd))⟩
          map_zero_left := fun u ↦ H.apply_zero (f.val u)
          map_one_left := fun u ↦ H.apply_one (f.val u)
          prop' := fun t u hu ↦ by
            change H (t, f.val u) = WedgeAt.inl (WedgeAt.retractLeft (f.val u))
            rw [f.property u hu, WedgeAt.retractLeft]
            exact H.prop' t WedgeAt.glue ⟨x₀, WedgeAt.inl_base⟩ }⟩
      have hstep2 : GenLoop.Homotopic irf
          ⟨ContinuousMap.const _ WedgeAt.glue, fun _ _ ↦ rfl⟩ :=
        ⟨{
          toContinuousMap := ⟨fun p ↦ WedgeAt.inl (K p), WedgeAt.continuous_inl.comp K.continuous⟩
          map_zero_left := fun u ↦ congrArg WedgeAt.inl (K.apply_zero u)
          map_one_left := fun u ↦ (congrArg WedgeAt.inl (K.apply_one u)).trans WedgeAt.inl_base
          prop' := fun t u hu ↦ congrArg WedgeAt.inl (K.prop' t u hu) }⟩
      exact Quotient.sound (hstep1.trans hstep2)
    | left x =>
      have hsubX : Subsingleton (HomotopyGroup.Pi (m + 1) X x.val) := hA.out x.val (m + 1) hn
      let rf : GenLoop (Fin (m + 1)) X x.val :=
        ⟨⟨WedgeAt.retractLeft ∘ f.val, WedgeAt.continuous_retractLeft.comp f.val.continuous⟩,
          fun u hu ↦ by change WedgeAt.retractLeft (f.val u) = x.val; rw [f.property u hu]; rfl⟩
      let cx : GenLoop (Fin (m + 1)) X x.val := ⟨ContinuousMap.const _ x.val, fun _ _ ↦ rfl⟩
      obtain ⟨K⟩ := Quotient.exact (@Subsingleton.elim _ hsubX ⟦rf⟧ ⟦cx⟧)
      let irf : GenLoop (Fin (m + 1)) (CWStick X x₀) (WedgeAt.left x) :=
        ⟨⟨WedgeAt.inl ∘ rf.val, WedgeAt.continuous_inl.comp rf.val.continuous⟩,
          fun u hu ↦ by
            change WedgeAt.inl (rf.val u) = WedgeAt.left x
            rw [rf.property u hu, WedgeAt.inl_of_ne x.property]⟩
      have hstep1 : GenLoop.Homotopic f irf :=
        ⟨ContinuousMap.HomotopyRel.symm {
          toContinuousMap := ⟨fun p ↦ H (p.1, f.val p.2),
            H.continuous.comp (continuous_fst.prodMk (f.val.continuous.comp continuous_snd))⟩
          map_zero_left := fun u ↦ H.apply_zero (f.val u)
          map_one_left := fun u ↦ H.apply_one (f.val u)
          prop' := fun t u hu ↦ by
            change H (t, f.val u) = WedgeAt.inl (WedgeAt.retractLeft (f.val u))
            rw [f.property u hu, WedgeAt.retractLeft, ← WedgeAt.inl_of_ne x.property]
            exact (H.prop' t (WedgeAt.inl x.val) ⟨x.val, rfl⟩).trans (by simp) }⟩
      have hstep2 : GenLoop.Homotopic irf
          ⟨ContinuousMap.const _ (WedgeAt.left x), fun _ _ ↦ rfl⟩ :=
        ⟨{
          toContinuousMap := ⟨fun p ↦ WedgeAt.inl (K p), WedgeAt.continuous_inl.comp K.continuous⟩
          map_zero_left := fun u ↦ congrArg WedgeAt.inl (K.apply_zero u)
          map_one_left := fun u ↦
            (congrArg WedgeAt.inl (K.apply_one u)).trans (WedgeAt.inl_of_ne x.property)
          prop' := fun t u hu ↦ congrArg WedgeAt.inl (K.prop' t u hu) }⟩
      exact Quotient.sound (hstep1.trans hstep2)
    | right s => exact cwStick_pi_right_trivial hn s f

/-- If `X` is a homogeneous `T₁` space admitting an H-space structure, then `CWStick X x₀` also
admits an H-space structure. -/
theorem cwStick_admitsHSpaceStructure [T1Space X] [hH : HomogeneousSpace X]
    [hHS : AdmitsHSpaceStructure X] : AdmitsHSpaceStructure (CWStick X x₀) := by
  obtain ⟨hs⟩ := hHS.out
  obtain ⟨φ, hφ⟩ := hH.out hs.e x₀
  -- Transport `hs` along `φ` so its identity element is `x₀`.
  let hs0 : HSpace X :=
    { hmul := ⟨fun p ↦ φ (hs.hmul (φ.symm p.1, φ.symm p.2)),
        φ.continuous.comp (hs.hmul.continuous.comp
          ((φ.symm.continuous.comp continuous_fst).prodMk (φ.symm.continuous.comp continuous_snd)))⟩
      e := x₀
      hmul_e_e := by
        change φ (hs.hmul (φ.symm x₀, φ.symm x₀)) = x₀
        rw [← hφ, φ.symm_apply_apply, hs.hmul_e_e]
      eHmul := {
        toContinuousMap := ⟨fun q ↦ φ (hs.eHmul (q.1, φ.symm q.2)),
          φ.continuous.comp (hs.eHmul.continuous.comp
            (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd)))⟩
        map_zero_left := fun x ↦ by
          change φ (hs.eHmul (0, φ.symm x)) = φ (hs.hmul (φ.symm x₀, φ.symm x))
          rw [← hφ, φ.symm_apply_apply, hs.eHmul.apply_zero]; rfl
        map_one_left := fun x ↦ by
          change φ (hs.eHmul (1, φ.symm x)) = x
          rw [hs.eHmul.apply_one]; exact φ.apply_symm_apply x
        prop' := fun t x hx ↦ by
          have hxeq : x = x₀ := mem_singleton_iff.mp hx
          rw [hxeq]
          change φ (hs.eHmul (t, φ.symm x₀)) = φ (hs.hmul (φ.symm x₀, φ.symm x₀))
          rw [← hφ, φ.symm_apply_apply]
          exact congrArg φ (hs.eHmul.prop' t hs.e (mem_singleton _)) }
      hmulE := {
        toContinuousMap := ⟨fun q ↦ φ (hs.hmulE (q.1, φ.symm q.2)),
          φ.continuous.comp (hs.hmulE.continuous.comp
            (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd)))⟩
        map_zero_left := fun x ↦ by
          change φ (hs.hmulE (0, φ.symm x)) = φ (hs.hmul (φ.symm x, φ.symm x₀))
          rw [← hφ, φ.symm_apply_apply, hs.hmulE.apply_zero]; rfl
        map_one_left := fun x ↦ by
          change φ (hs.hmulE (1, φ.symm x)) = x
          rw [hs.hmulE.apply_one]; exact φ.apply_symm_apply x
        prop' := fun t x hx ↦ by
          have hxeq : x = x₀ := mem_singleton_iff.mp hx
          rw [hxeq]
          change φ (hs.hmulE (t, φ.symm x₀)) = φ (hs.hmul (φ.symm x₀, φ.symm x₀))
          rw [← hφ, φ.symm_apply_apply]
          exact congrArg φ (hs.hmulE.prop' t hs.e (mem_singleton _)) } }
  let H := cwStickRetractHomotopy (X := X) (x₀ := x₀)
  let hmulStick : C(CWStick X x₀ × CWStick X x₀, CWStick X x₀) :=
    ⟨fun p ↦ WedgeAt.inl (hs0.hmul (WedgeAt.retractLeft p.1, WedgeAt.retractLeft p.2)),
      WedgeAt.continuous_inl.comp (hs0.hmul.continuous.comp
        ((WedgeAt.continuous_retractLeft.comp continuous_fst).prodMk
          (WedgeAt.continuous_retractLeft.comp continuous_snd)))⟩
  let Hglue : ContinuousMap.HomotopyRel
      ((⟨WedgeAt.inl, WedgeAt.continuous_inl⟩ : C(X, CWStick X x₀)).comp
        ⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩)
      (ContinuousMap.id (CWStick X x₀)) {WedgeAt.glue} :=
    { toContinuousMap := H.toContinuousMap
      map_zero_left := H.map_zero_left
      map_one_left := H.map_one_left
      prop' := fun t z hz ↦ by
        rcases mem_singleton_iff.mp hz with rfl
        exact H.prop' t WedgeAt.glue ⟨x₀, WedgeAt.inl_base⟩ }
  let eHmul1 : ContinuousMap.HomotopyRel
      (hmulStick.comp ((ContinuousMap.const (CWStick X x₀) WedgeAt.glue).prodMk
        (ContinuousMap.id (CWStick X x₀))))
      ((⟨WedgeAt.inl, WedgeAt.continuous_inl⟩ : C(X, CWStick X x₀)).comp
        ⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩)
      {WedgeAt.glue} :=
    { toContinuousMap := ⟨fun q ↦ WedgeAt.inl (hs0.eHmul (q.1, WedgeAt.retractLeft q.2)),
        WedgeAt.continuous_inl.comp (hs0.eHmul.continuous.comp
          (continuous_fst.prodMk (WedgeAt.continuous_retractLeft.comp continuous_snd)))⟩
      map_zero_left := fun z ↦ by
        change WedgeAt.inl (hs0.eHmul (0, WedgeAt.retractLeft z)) =
          WedgeAt.inl (hs0.hmul (x₀, WedgeAt.retractLeft z))
        exact congrArg WedgeAt.inl (hs0.eHmul.apply_zero (WedgeAt.retractLeft z))
      map_one_left := fun z ↦ by
        change WedgeAt.inl (hs0.eHmul (1, WedgeAt.retractLeft z)) =
          WedgeAt.inl (WedgeAt.retractLeft z)
        exact congrArg WedgeAt.inl (hs0.eHmul.apply_one (WedgeAt.retractLeft z))
      prop' := fun t z hz ↦ by
        rcases mem_singleton_iff.mp hz with rfl
        change WedgeAt.inl (hs0.eHmul (t, x₀)) = WedgeAt.inl (hs0.hmul (x₀, x₀))
        exact congrArg WedgeAt.inl (hs0.eHmul.prop' t x₀ (mem_singleton _)) }
  let hmulE1 : ContinuousMap.HomotopyRel
      (hmulStick.comp ((ContinuousMap.id (CWStick X x₀)).prodMk
        (ContinuousMap.const (CWStick X x₀) WedgeAt.glue)))
      ((⟨WedgeAt.inl, WedgeAt.continuous_inl⟩ : C(X, CWStick X x₀)).comp
        ⟨WedgeAt.retractLeft, WedgeAt.continuous_retractLeft⟩)
      {WedgeAt.glue} :=
    { toContinuousMap := ⟨fun q ↦ WedgeAt.inl (hs0.hmulE (q.1, WedgeAt.retractLeft q.2)),
        WedgeAt.continuous_inl.comp (hs0.hmulE.continuous.comp
          (continuous_fst.prodMk (WedgeAt.continuous_retractLeft.comp continuous_snd)))⟩
      map_zero_left := fun z ↦ by
        change WedgeAt.inl (hs0.hmulE (0, WedgeAt.retractLeft z)) =
          WedgeAt.inl (hs0.hmul (WedgeAt.retractLeft z, x₀))
        exact congrArg WedgeAt.inl (hs0.hmulE.apply_zero (WedgeAt.retractLeft z))
      map_one_left := fun z ↦ by
        change WedgeAt.inl (hs0.hmulE (1, WedgeAt.retractLeft z)) =
          WedgeAt.inl (WedgeAt.retractLeft z)
        exact congrArg WedgeAt.inl (hs0.hmulE.apply_one (WedgeAt.retractLeft z))
      prop' := fun t z hz ↦ by
        rcases mem_singleton_iff.mp hz with rfl
        change WedgeAt.inl (hs0.hmulE (t, x₀)) = WedgeAt.inl (hs0.hmul (x₀, x₀))
        exact congrArg WedgeAt.inl (hs0.hmulE.prop' t x₀ (mem_singleton _)) }
  exact ⟨⟨{
    hmul := hmulStick
    e := WedgeAt.glue
    hmul_e_e := by
      change WedgeAt.inl (hs0.hmul (x₀, x₀)) = WedgeAt.glue
      exact (congrArg WedgeAt.inl hs0.hmul_e_e).trans WedgeAt.inl_base
    eHmul := eHmul1.trans Hglue
    hmulE := hmulE1.trans Hglue }⟩⟩

/-- `CWStick X x₀` is acyclic iff `X` is acyclic. -/
theorem cwStick_acyclic_iff [T1Space X] : AcyclicSpace (CWStick X x₀) ↔ AcyclicSpace X :=
  acyclicSpace_iff_of_homotopyEquiv (cwStickHomotopyEquiv (X := X) (x₀ := x₀))

/-- `CWStick X x₀` is rationally acyclic iff `X` is rationally acyclic. -/
theorem cwStick_rationallyAcyclic_iff [T1Space X] :
    RationallyAcyclicSpace (CWStick X x₀) ↔ RationallyAcyclicSpace X :=
  rationallyAcyclicSpace_iff_of_homotopyEquiv (cwStickHomotopyEquiv (X := X) (x₀ := x₀))

/-- `CWStick X x₀` has trivial first homology iff `X` does. -/
theorem cwStick_trivialFirstHomology_iff [T1Space X] :
    TrivialFirstHomologySpace (CWStick X x₀) ↔ TrivialFirstHomologySpace X :=
  trivialFirstHomologySpace_iff_of_homotopyEquiv (cwStickHomotopyEquiv (X := X) (x₀ := x₀))

/-- `CWStick X x₀` has torsion-free homology iff `X` does. -/
theorem cwStick_torsionFreeHomology_iff [T1Space X] :
    TorsionFreeHomologySpace (CWStick X x₀) ↔ TorsionFreeHomologySpace X :=
  torsionFreeHomologySpace_iff_of_homotopyEquiv (cwStickHomotopyEquiv (X := X) (x₀ := x₀))

/-- `CWStick X x₀` has finitely generated homology iff `X` does. -/
theorem cwStick_finitelyGeneratedHomology_iff [T1Space X] :
    FinitelyGeneratedHomologySpace (CWStick X x₀) ↔ FinitelyGeneratedHomologySpace X :=
  finitelyGeneratedHomologySpace_iff_of_homotopyEquiv (cwStickHomotopyEquiv (X := X) (x₀ := x₀))

/-- `CWStick X x₀` has Euler characteristic zero iff `X` does. -/
theorem cwStick_eulerCharacteristicZero_iff [T1Space X] :
    EulerCharacteristicZeroSpace (CWStick X x₀) ↔ EulerCharacteristicZeroSpace X :=
  eulerCharacteristicZeroSpace_iff_of_homotopyEquiv (cwStickHomotopyEquiv (X := X) (x₀ := x₀))

/-- If `X` does not have the fixed-point property, then neither does `CWStick X x₀` (via the
retraction `retractLeft`). -/
theorem cwStick_not_fixedPointProperty (h : ¬FixedPointProperty X) :
    ¬FixedPointProperty (CWStick X x₀) := by
  intro hfpp
  apply h
  refine ⟨fun f hf ↦ ?_⟩
  let g : CWStick X x₀ → CWStick X x₀ := WedgeAt.inl ∘ f ∘ WedgeAt.retractLeft
  have hg : Continuous g := WedgeAt.continuous_inl.comp (hf.comp WedgeAt.continuous_retractLeft)
  obtain ⟨z, hz⟩ := hfpp.out g hg
  refine ⟨WedgeAt.retractLeft z, ?_⟩
  have h1 := congrArg WedgeAt.retractLeft hz
  simpa [g] using h1

/-- Characterization of cut points of `CWStick X x₀`: when `X` is a connected nontrivial `T₁`
homogeneous space whose punctured complement `X \ {x₀}` is preconnected, the cut points of
`CWStick X x₀` are precisely the half-open stick `inr '' [0, 1)`. -/
private lemma cwStick_cutPoint_iff [T1Space X] [PreconnectedSpace X] [Nontrivial X]
    [hH : HomogeneousSpace X] (hcompl : IsPreconnected ({x₀}ᶜ : Set X)) (z : CWStick X x₀) :
    ¬IsPreconnected ({z}ᶜ : Set (CWStick X x₀)) ↔
      z ∈ WedgeAt.inr '' {t : I | (t : ℝ) < 1} := by
  constructor
  · intro hcut
    cases z with
    | glue => exact ⟨0, show ((0 : I) : ℝ) < 1 from zero_lt_one, WedgeAt.inr_base⟩
    | left x =>
      exfalso
      apply hcut
      -- `{left x}ᶜ = inl '' {x.val}ᶜ ∪ inr '' univ`, both preconnected and sharing `glue`.
      obtain ⟨φ, hφ⟩ := hH.out x₀ x.val
      have hxc : IsPreconnected ({x.val}ᶜ : Set X) := by
        have himg : φ '' ({x₀}ᶜ : Set X) = ({x.val}ᶜ : Set X) := by
          ext y
          simp only [mem_image, mem_compl_iff, mem_singleton_iff]
          constructor
          · rintro ⟨a, ha, rfl⟩ heq; exact ha (φ.injective (heq.trans hφ.symm))
          · intro hy; exact ⟨φ.symm y, fun h ↦ hy (by rw [← φ.apply_symm_apply y, h, hφ]),
              φ.apply_symm_apply y⟩
        rw [← himg]
        exact hcompl.image φ φ.continuous.continuousOn
      have h1 : IsPreconnected (WedgeAt.inl (Y := I) (x₀ := x₀) (y₀ := 0) '' ({x.val}ᶜ : Set X)) :=
        hxc.image _ WedgeAt.continuous_inl.continuousOn
      have h2 : IsPreconnected (WedgeAt.inr (X := X) (x₀ := x₀) (y₀ := (0 : I)) '' Set.univ) :=
        isPreconnected_univ.image _ WedgeAt.continuous_inr.continuousOn
      have hEq : ({WedgeAt.left x}ᶜ : Set (CWStick X x₀)) =
          (WedgeAt.inl '' ({x.val}ᶜ : Set X)) ∪ (WedgeAt.inr '' Set.univ) := by
        ext w
        simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_image, mem_univ, true_and]
        cases w with
        | glue => exact ⟨fun _ ↦ Or.inr ⟨0, WedgeAt.inr_base⟩, fun _ h ↦ nomatch h⟩
        | left y =>
          constructor
          · intro hne
            left
            refine ⟨y.val, fun heq ↦ hne (congrArg WedgeAt.left (Subtype.ext heq)),
              WedgeAt.inl_of_ne y.property⟩
          · rintro (⟨a, ha, hEq⟩ | ⟨t, hEq⟩)
            · intro hly
              have hax : a = x.val := WedgeAt.inl_injective
                (hEq.trans (hly.trans (WedgeAt.inl_of_ne x.property).symm))
              exact ha hax
            · have := WedgeAt.inl_eq_inr_iff.mp ((WedgeAt.inl_of_ne y.property).trans hEq.symm)
              exact (y.property this.1).elim
        | right t =>
          exact ⟨fun _ ↦ Or.inr ⟨t.val, WedgeAt.inr_of_ne t.property⟩, fun _ h ↦ nomatch h⟩
      rw [hEq]
      refine h1.union' ⟨WedgeAt.glue, ?_, ⟨0, trivial, WedgeAt.inr_base⟩⟩ h2
      exact ⟨x₀, x.property.symm, WedgeAt.inl_base⟩
    | right t =>
      by_cases ht1 : (t.val : ℝ) < 1
      · exact ⟨t.val, ht1, WedgeAt.inr_of_ne t.property⟩
      · exfalso
        apply hcut
        have ht_eq : t.val = 1 := Subtype.ext (le_antisymm t.val.property.2 (not_lt.mp ht1))
        have h1 : IsPreconnected (WedgeAt.inl (Y := I) (x₀ := x₀) (y₀ := 0) '' Set.univ) :=
          isPreconnected_univ.image _ WedgeAt.continuous_inl.continuousOn
        have hIco : IsPreconnected {s : I | (s : ℝ) < 1} := by
          have himg : (fun r : Set.Ico (0 : ℝ) 1 ↦ (⟨r.val, r.property.1, r.property.2.le⟩ : I)) ''
              Set.univ = {s : I | (s : ℝ) < 1} := by
            ext s
            simp only [mem_image, mem_univ, true_and, mem_ofPred_eq]
            exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.property.2, fun hs ↦ ⟨⟨s.val, s.property.1, hs⟩, rfl⟩⟩
          rw [← himg]
          have : ConnectedSpace (Set.Ico (0 : ℝ) 1) :=
            isConnected_iff_connectedSpace.mp (isConnected_Ico zero_lt_one)
          exact isPreconnected_univ.image _
            (continuous_subtype_val.subtype_mk _).continuousOn
        have h2 : IsPreconnected
            (WedgeAt.inr (X := X) (x₀ := x₀) (y₀ := (0 : I)) '' {s : I | (s : ℝ) < 1}) :=
          hIco.image _ WedgeAt.continuous_inr.continuousOn
        have hEq : ({WedgeAt.right t}ᶜ : Set (CWStick X x₀)) =
            (WedgeAt.inl '' Set.univ) ∪ (WedgeAt.inr '' {s : I | (s : ℝ) < 1}) := by
          ext w
          simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_image, mem_univ, true_and,
            mem_ofPred_eq]
          cases w with
          | glue => exact ⟨fun _ ↦ Or.inl ⟨x₀, WedgeAt.inl_base⟩, fun _ h ↦ nomatch h⟩
          | left y =>
            exact ⟨fun _ ↦ Or.inl ⟨y.val, WedgeAt.inl_of_ne y.property⟩, fun _ h ↦ nomatch h⟩
          | right s =>
            constructor
            · intro hne
              right
              have hsne : s.val ≠ 1 := fun h1' ↦
                hne (congrArg WedgeAt.right (Subtype.ext (h1'.trans ht_eq.symm)))
              exact ⟨s.val, lt_of_le_of_ne s.val.property.2 (fun h ↦ hsne (Subtype.ext h)),
                WedgeAt.inr_of_ne s.property⟩
            · rintro (⟨a, hEq⟩ | ⟨r, hr, hEq⟩)
              · have := WedgeAt.inl_eq_inr_iff.mp (hEq.trans (WedgeAt.inr_of_ne s.property).symm)
                exact (s.property this.2).elim
              · intro hrs
                have hreq : r = 1 :=
                  (WedgeAt.inr_injective
                    (hEq.trans (hrs.trans (WedgeAt.inr_of_ne t.property).symm))).trans ht_eq
                rw [hreq] at hr; exact lt_irrefl (1 : ℝ) hr
        rw [hEq]
        exact h1.union' ⟨WedgeAt.glue, ⟨x₀, trivial, WedgeAt.inl_base⟩,
          ⟨0, show ((0 : I) : ℝ) < 1 from zero_lt_one, WedgeAt.inr_base⟩⟩ h2
  · rintro ⟨t, ht1, rfl⟩ hconn
    by_cases ht0 : t = 0
    · subst ht0
      rw [WedgeAt.inr_base] at hconn
      let U : Set (CWStick X x₀) := WedgeAt.inl '' ({x₀}ᶜ : Set X)
      let V : Set (CWStick X x₀) := WedgeAt.inr '' ({(0 : I)}ᶜ : Set I)
      have hUo : IsOpen U :=
        WedgeAt.isOpen_image_inl_of_notMem isClosed_singleton.isOpen_compl (by simp)
      have hVo : IsOpen V :=
        WedgeAt.isOpen_image_inr_of_notMem isClosed_singleton.isOpen_compl (by simp)
      have hcov : ({WedgeAt.glue}ᶜ : Set (CWStick X x₀)) ⊆ U ∪ V := fun w hw ↦ by
        cases w with
        | glue => exact (hw rfl).elim
        | left x => exact Or.inl ⟨x.val, x.property, WedgeAt.inl_of_ne x.property⟩
        | right s => exact Or.inr ⟨s.val, s.property, WedgeAt.inr_of_ne s.property⟩
      obtain ⟨x₁, hx₁⟩ := exists_ne x₀
      have hUne : (({WedgeAt.glue}ᶜ : Set (CWStick X x₀)) ∩ U).Nonempty :=
        ⟨WedgeAt.left ⟨x₁, hx₁⟩, by simp, ⟨x₁, hx₁, WedgeAt.inl_of_ne hx₁⟩⟩
      have hVne : (({WedgeAt.glue}ᶜ : Set (CWStick X x₀)) ∩ V).Nonempty :=
        ⟨WedgeAt.right ⟨1, one_ne_zero⟩, by simp, ⟨1, one_ne_zero, WedgeAt.inr_of_ne one_ne_zero⟩⟩
      obtain ⟨w, _, ⟨a, ha, rfl⟩, ⟨b, hb, hEq⟩⟩ := hconn U V hUo hVo hcov hUne hVne
      exact ha (WedgeAt.inl_eq_inr_iff.mp hEq.symm).1
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
      let U : Set (CWStick X x₀) :=
        WedgeAt.inl '' Set.univ ∪ WedgeAt.inr '' {s : I | (s : ℝ) < (t : ℝ)}
      let V : Set (CWStick X x₀) := WedgeAt.inr '' {s : I | (t : ℝ) < (s : ℝ)}
      have hUo : IsOpen U :=
        WedgeAt.isOpen_union_image isOpen_univ (isOpen_Iio.preimage continuous_subtype_val)
          trivial htpos
      have hVo : IsOpen V :=
        WedgeAt.isOpen_image_inr_of_notMem (isOpen_Ioi.preimage continuous_subtype_val)
          (by change ¬((t : ℝ) < (0 : ℝ)); linarith)
      have hcov : ({WedgeAt.inr t}ᶜ : Set (CWStick X x₀)) ⊆ U ∪ V := fun w hw ↦ by
        cases w with
        | glue => exact Or.inl (Or.inl ⟨x₀, trivial, WedgeAt.inl_base⟩)
        | left x => exact Or.inl (Or.inl ⟨x.val, trivial, WedgeAt.inl_of_ne x.property⟩)
        | right s =>
          have hsne : (s.val : ℝ) ≠ (t : ℝ) := fun heq ↦
            hw (by
              rw [← WedgeAt.inr_of_ne s.property]
              exact congrArg WedgeAt.inr (Subtype.ext heq))
          rcases lt_or_gt_of_ne hsne with hlt | hgt
          · exact Or.inl (Or.inr ⟨s.val, hlt, WedgeAt.inr_of_ne s.property⟩)
          · exact Or.inr ⟨s.val, hgt, WedgeAt.inr_of_ne s.property⟩
      have hUne : (({WedgeAt.inr t}ᶜ : Set (CWStick X x₀)) ∩ U).Nonempty :=
        ⟨WedgeAt.glue, fun h ↦ ht0 (WedgeAt.inr_injective (WedgeAt.inr_base.trans h)).symm,
          Or.inl ⟨x₀, trivial, WedgeAt.inl_base⟩⟩
      have hVne : (({WedgeAt.inr t}ᶜ : Set (CWStick X x₀)) ∩ V).Nonempty :=
        ⟨WedgeAt.inr 1, fun h ↦ ht1.ne' (congrArg Subtype.val (WedgeAt.inr_injective h)),
          ⟨1, ht1, rfl⟩⟩
      obtain ⟨w, _, hwU, ⟨b, hb, rfl⟩⟩ := hconn U V hUo hVo hcov hUne hVne
      rcases hwU with ⟨a, _, hEq⟩ | ⟨s, hs, hEq⟩
      · have hb0 : b = 0 := (WedgeAt.inl_eq_inr_iff.mp hEq).2
        rw [hb0] at hb; exact not_lt_of_ge t.property.1 hb
      · have hsb : s = b := WedgeAt.inr_injective hEq
        have hs' : (s : ℝ) < (t : ℝ) := hs
        have hb' : (t : ℝ) < (b : ℝ) := hb
        rw [hsb] at hs'
        linarith

/-- Every autohomeomorphism of `CWStick X x₀` fixes the gluing point `glue`. -/
theorem cwStick_homeo_fixes_glue [T1Space X] [PreconnectedSpace X] [Nontrivial X]
    [HomogeneousSpace X] (hcompl : IsPreconnected ({x₀}ᶜ : Set X))
    (h : CWStick X x₀ ≃ₜ CWStick X x₀) : h WedgeAt.glue = WedgeAt.glue := by
  let C : Set (CWStick X x₀) := {z | ¬IsPreconnected ({z}ᶜ : Set (CWStick X x₀))}
  have hCeq : C = WedgeAt.inr '' {t : I | (t : ℝ) < 1} :=
    Set.ext (cwStick_cutPoint_iff hcompl)
  have hCinv : ∀ z : CWStick X x₀, h z ∈ C ↔ z ∈ C := fun z ↦ by
    simp only [C, mem_ofPred_eq]
    have himg : h '' ({z}ᶜ : Set (CWStick X x₀)) = ({h z}ᶜ : Set (CWStick X x₀)) := by
      ext w
      simp only [mem_image, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩ heq; exact ha (h.injective heq)
      · intro hw; exact ⟨h.symm w, fun h0 ↦ hw (by rw [← h.apply_symm_apply w, h0]),
          h.apply_symm_apply w⟩
    constructor
    · intro hnot hconn
      exact hnot (himg ▸ hconn.image h h.continuous.continuousOn)
    · intro hnot hconn
      apply hnot
      have himg' : h.symm '' ({h z}ᶜ : Set (CWStick X x₀)) = ({z}ᶜ : Set (CWStick X x₀)) := by
        rw [← himg]; ext a; simp
      exact himg' ▸ hconn.image h.symm h.symm.continuous.continuousOn
  have hgC : h WedgeAt.glue ∈ C := (hCinv WedgeAt.glue).mpr
    (by rw [hCeq]; exact ⟨0, show ((0 : I) : ℝ) < 1 from zero_lt_one, WedgeAt.inr_base⟩)
  rw [hCeq] at hgC
  obtain ⟨t, ht1, htEq⟩ := hgC
  have ht1' : (t : ℝ) < 1 := ht1
  by_contra hne
  have ht0 : t ≠ 0 := fun h0 ↦ hne (htEq.symm.trans (by rw [h0, WedgeAt.inr_base]))
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h0 ↦ ht0 (Subtype.ext h0.symm))
  -- `C \ {glue}` is preconnected (image of `(0, 1)` under `inr`).
  have hCg_conn : IsPreconnected (C \ {WedgeAt.glue}) := by
    have himg : (fun r : Ioo (0 : ℝ) 1 ↦ WedgeAt.inr (X := X) (x₀ := x₀) (y₀ := (0 : I))
        ⟨r.val, r.property.1.le, r.property.2.le⟩) '' Set.univ = C \ {WedgeAt.glue} := by
      ext w
      rw [hCeq]
      simp only [mem_image, mem_univ, true_and, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨⟨⟨r.val, r.property.1.le, r.property.2.le⟩, r.property.2, rfl⟩, fun h0 ↦
          r.property.1.ne' (congrArg Subtype.val
            (WedgeAt.inr_injective (h0.trans WedgeAt.inr_base.symm)))⟩
      · rintro ⟨⟨s, hs1, rfl⟩, hne0⟩
        have hspos : 0 < (s : ℝ) :=
          lt_of_le_of_ne s.property.1 (fun h0 ↦ hne0 (by
            have hs0 : s = 0 := Subtype.ext h0.symm
            rw [hs0, WedgeAt.inr_base]))
        exact ⟨⟨s.val, hspos, hs1⟩, rfl⟩
    rw [← himg]
    have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
    exact isPreconnected_univ.image _
      (WedgeAt.continuous_inr.comp (continuous_subtype_val.subtype_mk _)).continuousOn
  -- Therefore `h '' (C \ {glue}) = C \ {inr t}` is also preconnected.
  have hCt_conn : IsPreconnected (C \ {WedgeAt.inr t}) := by
    have himg : h '' (C \ {WedgeAt.glue}) = C \ {WedgeAt.inr t} := by
      ext w
      simp only [mem_image, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨a, ⟨haC, hane⟩, rfl⟩
        exact ⟨(hCinv a).mpr haC, fun hEq ↦ hane (h.injective (hEq.trans htEq))⟩
      · rintro ⟨hwC, hwne⟩
        refine ⟨h.symm w, ⟨(hCinv (h.symm w)).mp (by rwa [h.apply_symm_apply]), ?_⟩,
          h.apply_symm_apply w⟩
        intro h0
        apply hwne
        rw [← h.apply_symm_apply w, h0, ← htEq]
    rw [← himg]
    exact hCg_conn.image h h.continuous.continuousOn
  -- Yet `C \ {inr t}` is disconnected by `retractRight < t` and `retractRight > t`.
  let U : Set (CWStick X x₀) :=
    {w | (WedgeAt.retractRight (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) w : ℝ) < (t : ℝ)}
  let V : Set (CWStick X x₀) :=
    {w | (t : ℝ) < (WedgeAt.retractRight (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) w : ℝ)}
  have hUo : IsOpen U :=
    isOpen_Iio.preimage (continuous_subtype_val.comp WedgeAt.continuous_retractRight)
  have hVo : IsOpen V :=
    isOpen_Ioi.preimage (continuous_subtype_val.comp WedgeAt.continuous_retractRight)
  have hcov : C \ {WedgeAt.inr t} ⊆ U ∪ V := fun w ⟨hwC, hwne⟩ ↦ by
    rw [hCeq] at hwC
    obtain ⟨s, _, rfl⟩ := hwC
    have hsne : (s : ℝ) ≠ (t : ℝ) := fun heq ↦ hwne (congrArg WedgeAt.inr (Subtype.ext heq))
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · left
      change (WedgeAt.retractRight (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) (WedgeAt.inr s) : ℝ) <
        (t : ℝ)
      rwa [WedgeAt.retractRight_inr]
    · right
      change (t : ℝ) <
        (WedgeAt.retractRight (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) (WedgeAt.inr s) : ℝ)
      rwa [WedgeAt.retractRight_inr]
  have hUne : ((C \ {WedgeAt.inr t}) ∩ U).Nonempty :=
    ⟨WedgeAt.glue, ⟨⟨by
        rw [hCeq]; exact ⟨0, show ((0 : I) : ℝ) < 1 from zero_lt_one, WedgeAt.inr_base⟩,
      fun h0 ↦ ht0 (WedgeAt.inr_injective (WedgeAt.inr_base.trans h0)).symm⟩,
      by change ((0 : I) : ℝ) < (t : ℝ); exact htpos⟩⟩
  let mid : I := ⟨((t : ℝ) + 1) / 2, by linarith [t.property.1], by linarith⟩
  have hVne : ((C \ {WedgeAt.inr t}) ∩ V).Nonempty :=
    ⟨WedgeAt.inr mid, ⟨⟨by rw [hCeq]; exact ⟨mid, by change ((t : ℝ) + 1) / 2 < 1; linarith, rfl⟩,
      fun h0 ↦ by
        have := congrArg Subtype.val (WedgeAt.inr_injective h0)
        dsimp [mid] at this; linarith⟩,
      by
        change (t : ℝ) <
          (WedgeAt.retractRight (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) (WedgeAt.inr mid) : ℝ)
        rw [WedgeAt.retractRight_inr]; dsimp [mid]; linarith⟩⟩
  obtain ⟨w, _, hwU, hwV⟩ := hCt_conn U V hUo hVo hcov hUne hVne
  have h1 : (WedgeAt.retractRight (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) w : ℝ) < (t : ℝ) := hwU
  have h2 : (t : ℝ) < (WedgeAt.retractRight (X := X) (Y := I) (x₀ := x₀) (y₀ := 0) w : ℝ) := hwV
  linarith

/-- `CWStick X x₀` has the homeomorphism fixed-point property (every autohomeomorphism fixes
`glue`). -/
theorem cwStick_homeomorphismFixedPointProperty [T1Space X] [PreconnectedSpace X] [Nontrivial X]
    [HomogeneousSpace X] (hcompl : IsPreconnected ({x₀}ᶜ : Set X)) :
    HomeomorphismFixedPointProperty (CWStick X x₀) :=
  ⟨fun h ↦ ⟨WedgeAt.glue, cwStick_homeo_fixes_glue hcompl h⟩⟩

/-- `CWStick X x₀` is not homogeneous. -/
theorem cwStick_not_homogeneous [T1Space X] [PreconnectedSpace X] [Nontrivial X]
    [HomogeneousSpace X] (hcompl : IsPreconnected ({x₀}ᶜ : Set X)) :
    ¬HomogeneousSpace (CWStick X x₀) := by
  intro hhom
  obtain ⟨h, hh⟩ := hhom.out WedgeAt.glue (cwStickTip (X := X) (x₀ := x₀))
  rw [cwStick_homeo_fixes_glue hcompl h] at hh
  have h01 := WedgeAt.inr_injective (WedgeAt.inr_base.trans hh)
  exact zero_ne_one h01

/-- `CWStick X x₀` does not admit a topological group structure. -/
theorem cwStick_not_admitsTopologicalGroupStructure [T1Space X] [PreconnectedSpace X]
    [Nontrivial X] [HomogeneousSpace X] (hcompl : IsPreconnected ({x₀}ᶜ : Set X)) :
    ¬AdmitsTopologicalGroupStructure (CWStick X x₀) := by
  intro ⟨hgrp, htop⟩
  let _ : Group (CWStick X x₀) := hgrp
  have _ : IsTopologicalGroup (CWStick X x₀) := htop
  exact cwStick_not_homogeneous hcompl (topologicalGroup_homogeneous (CWStick X x₀))

/-- `CWStick X x₀` is not strongly locally homogeneous. -/
theorem cwStick_not_stronglyLocallyHomogeneous [T1Space X] [PreconnectedSpace X] [Nontrivial X]
    [HomogeneousSpace X] (hcompl : IsPreconnected ({x₀}ᶜ : Set X)) :
    ¬StronglyLocallyHomogeneousSpace (CWStick X x₀) := by
  intro hslh
  obtain ⟨U, hUo, hgU, _, htrans⟩ := hslh.out WedgeAt.glue Set.univ isOpen_univ trivial
  have hpre : IsOpen (WedgeAt.inr ⁻¹' U) := hUo.preimage WedgeAt.continuous_inr
  have h0U : (0 : I) ∈ WedgeAt.inr ⁻¹' U := by simpa using hgU
  rw [Metric.isOpen_iff] at hpre
  obtain ⟨ε, hε, hball⟩ := hpre 0 h0U
  let s : I := ⟨min (ε / 2) (1 / 2), le_min (by linarith) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  have hs_pos : 0 < (s : ℝ) := lt_min (half_pos hε) (by norm_num)
  have hsU : WedgeAt.inr s ∈ U := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |min (ε / 2) (1 / 2) - 0| < ε
    rw [sub_zero, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  obtain ⟨h, hh, _⟩ := htrans WedgeAt.glue hgU (WedgeAt.inr s) hsU
  rw [cwStick_homeo_fixes_glue hcompl h] at hh
  have hs0 : (s : ℝ) = 0 :=
    (congrArg Subtype.val (WedgeAt.inr_injective (WedgeAt.inr_base.trans hh))).symm
  linarith

/-- Re-parametrizing the stick of `CWStick X x₀` by a `0`-fixing `φ : I ≃ₜ I` while fixing `X`. -/
def cwStickSlideRight (φ : I ≃ₜ I) (h0 : φ 0 = 0) : CWStick X x₀ ≃ₜ CWStick X x₀ where
  toFun := WedgeAt.paste WedgeAt.inl (WedgeAt.inr ∘ φ)
  invFun := WedgeAt.paste WedgeAt.inl (WedgeAt.inr ∘ φ.symm)
  left_inv z := by
    cases z with
    | glue => simp [WedgeAt.paste]
    | left x => simp [WedgeAt.paste, WedgeAt.inl_of_ne x.property]
    | right s =>
      have hne : φ s.val ≠ 0 := fun h ↦ s.property (φ.injective (h.trans h0.symm))
      simp only [WedgeAt.paste, comp_apply, WedgeAt.inr_of_ne hne, φ.symm_apply_apply]
      exact WedgeAt.inr_of_ne s.property
  right_inv z := by
    have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
    cases z with
    | glue => simp [WedgeAt.paste]
    | left x => simp [WedgeAt.paste, WedgeAt.inl_of_ne x.property]
    | right s =>
      have hne : φ.symm s.val ≠ 0 := fun h ↦ s.property (φ.symm.injective (h.trans h0'.symm))
      simp only [WedgeAt.paste, comp_apply, WedgeAt.inr_of_ne hne, φ.apply_symm_apply]
      exact WedgeAt.inr_of_ne s.property
  continuous_toFun :=
    WedgeAt.continuous_paste WedgeAt.continuous_inl (WedgeAt.continuous_inr.comp φ.continuous)
      (by simp [h0])
  continuous_invFun :=
    WedgeAt.continuous_paste WedgeAt.continuous_inl (WedgeAt.continuous_inr.comp φ.symm.continuous)
      (by have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm; simp [h0'])

/-- `CWStick X x₀` is never rigid (stretching the stick interior gives a nontrivial
autohomeomorphism). -/
theorem cwStick_not_rigid : ¬RigidSpace (CWStick X x₀) := by
  intro hrig
  let r : Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let h : CWStick X x₀ ≃ₜ CWStick X x₀ :=
    cwStickSlideRight (intervalMidHomeo r) (intervalMidHomeo_zero r)
  have heq := congrArg (fun k : CWStick X x₀ ≃ₜ _ ↦ k (cwStickMid (X := X) (x₀ := x₀))) (hrig.out h)
  have hlhs : h cwStickMid = WedgeAt.inr ⟨1 / 4, by norm_num, by norm_num⟩ := by
    change WedgeAt.paste WedgeAt.inl (WedgeAt.inr ∘ intervalMidHomeo r) (WedgeAt.inr _) = _
    rw [WedgeAt.paste_inr _ _ (by simp [intervalMidHomeo_zero])]
    exact congrArg WedgeAt.inr (intervalMidHomeo_half r)
  rw [hlhs, Homeomorph.refl_apply] at heq
  have hval := congrArg Subtype.val (WedgeAt.inr_injective heq)
  norm_num at hval

/-- In a `T₁` strongly locally homogeneous space `X` whose punctured complement `{x₀}ᶜ` is
preconnected, the stabilizer `{f : X ≃ₜ X | f x₀ = x₀}` acts transitively on `{x₀}ᶜ`. -/
private lemma slh_stabilizer_transitive_compl [T1Space X] [hSLH : StronglyLocallyHomogeneousSpace X]
    (hcompl : IsPreconnected ({x₀}ᶜ : Set X)) {a b : X} (ha : a ≠ x₀) (hb : b ≠ x₀) :
    ∃ f : X ≃ₜ X, f x₀ = x₀ ∧ f a = b := by
  let O : Set X := {y | y ≠ x₀ ∧ ∃ f : X ≃ₜ X, f x₀ = x₀ ∧ f a = y}
  have hO_open : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyne, f, hf0, hfa⟩
    obtain ⟨U, hUo, hyU, hUsub, htrans⟩ :=
      hSLH.out y ({x₀}ᶜ : Set X) isClosed_singleton.isOpen_compl hyne
    refine mem_of_superset (hUo.mem_nhds hyU) fun z hzU ↦ ?_
    obtain ⟨g, hgy, hgsupp⟩ := htrans y hyU z hzU
    have hx₀U : x₀ ∉ U := fun h ↦ hUsub h rfl
    refine ⟨hUsub hzU, f.trans g, ?_, ?_⟩
    · simp [hf0, hgsupp x₀ hx₀U]
    · simp [hfa, hgy]
  have hO'_open : IsOpen (({x₀}ᶜ : Set X) \ O) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyne, hynO⟩
    obtain ⟨U, hUo, hyU, hUsub, htrans⟩ :=
      hSLH.out y ({x₀}ᶜ : Set X) isClosed_singleton.isOpen_compl hyne
    refine mem_of_superset (hUo.mem_nhds hyU) fun z hzU ↦ ⟨hUsub hzU, fun hzO ↦ ?_⟩
    rcases hzO with ⟨_, f, hf0, hfa⟩
    obtain ⟨g, hgz, hgsupp⟩ := htrans z hzU y hyU
    have hx₀U : x₀ ∉ U := fun h ↦ hUsub h rfl
    exact hynO ⟨hyne, f.trans g, by simp [hf0, hgsupp x₀ hx₀U], by simp [hfa, hgz]⟩
  by_contra hnot
  have hb' : b ∈ ({x₀}ᶜ : Set X) \ O := ⟨hb, fun h ↦ hnot h.2⟩
  have haO : a ∈ ({x₀}ᶜ : Set X) ∩ O := ⟨ha, ha, Homeomorph.refl X, rfl, rfl⟩
  have hbO' : b ∈ ({x₀}ᶜ : Set X) ∩ (({x₀}ᶜ : Set X) \ O) := ⟨hb, hb'⟩
  have hcov : ({x₀}ᶜ : Set X) ⊆ O ∪ (({x₀}ᶜ : Set X) \ O) := fun y hy ↦ by
    by_cases h : y ∈ O
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  obtain ⟨z, _, hzO, _, hznO⟩ :=
    hcompl O (({x₀}ᶜ : Set X) \ O) hO_open hO'_open hcov ⟨a, haO⟩ ⟨b, hbO'⟩
  exact hznO hzO

/-- Lifting an `x₀`-fixing autohomeomorphism `f : X ≃ₜ X` to `CWStick X x₀` fixing the stick. -/
def cwStickSlideLeft (f : X ≃ₜ X) (hf0 : f x₀ = x₀) : CWStick X x₀ ≃ₜ CWStick X x₀ where
  toFun := WedgeAt.paste (WedgeAt.inl ∘ f) WedgeAt.inr
  invFun := WedgeAt.paste (WedgeAt.inl ∘ f.symm) WedgeAt.inr
  left_inv z := by
    have hf0' : f.symm x₀ = x₀ := f.symm_apply_eq.mpr hf0.symm
    cases z with
    | glue => simp [WedgeAt.paste, hf0, hf0']
    | left x =>
      have hne : f x.val ≠ x₀ := fun h ↦ x.property (f.injective (h.trans hf0.symm))
      simp only [WedgeAt.paste, Function.comp_apply, WedgeAt.inl_of_ne hne, f.symm_apply_apply]
      exact WedgeAt.inl_of_ne x.property
    | right s => simp [WedgeAt.paste, WedgeAt.inr_of_ne s.property]
  right_inv z := by
    have hf0' : f.symm x₀ = x₀ := f.symm_apply_eq.mpr hf0.symm
    cases z with
    | glue => simp [WedgeAt.paste, hf0, hf0']
    | left x =>
      have hne : f.symm x.val ≠ x₀ := fun h ↦ x.property (f.symm.injective (h.trans hf0'.symm))
      simp only [WedgeAt.paste, Function.comp_apply, WedgeAt.inl_of_ne hne, f.apply_symm_apply]
      exact WedgeAt.inl_of_ne x.property
    | right s => simp [WedgeAt.paste, WedgeAt.inr_of_ne s.property]
  continuous_toFun :=
    WedgeAt.continuous_paste (WedgeAt.continuous_inl.comp f.continuous) WedgeAt.continuous_inr
      (by simp [hf0])
  continuous_invFun :=
    WedgeAt.continuous_paste (WedgeAt.continuous_inl.comp f.symm.continuous) WedgeAt.continuous_inr
      (by have hf0' : f.symm x₀ = x₀ := f.symm_apply_eq.mpr hf0.symm; simp [hf0'])

/-- `CWStick X x₀` has finitely many homeomorphism orbits (at most 4 orbits: `{glue}`, `{tip}`,
stick interior `inr '' (0, 1)`, and `inl '' (X \ {x₀})`) whenever `X` is a `T₁` strongly locally
homogeneous space with connected punctured complement `X \ {x₀}`. -/
theorem cwStick_finitelyManyOrbits [T1Space X] [Nontrivial X]
    [StronglyLocallyHomogeneousSpace X] (hcompl : IsPreconnected ({x₀}ᶜ : Set X)) :
    FinitelyManyOrbitsSpace (CWStick X x₀) := by
  rw [finitelyManyOrbitsSpace_iff_exists_finite_set]
  obtain ⟨a₀, ha₀⟩ := exists_ne x₀
  refine ⟨{WedgeAt.glue, cwStickTip, cwStickMid, WedgeAt.inl a₀},
    (((finite_singleton _).insert _).insert _).insert _, fun z ↦ ?_⟩
  cases z with
  | glue => exact ⟨WedgeAt.glue, by simp, Homeomorph.refl _, rfl⟩
  | left x =>
    obtain ⟨f, hf0, hfa⟩ := slh_stabilizer_transitive_compl hcompl ha₀ x.property
    refine ⟨WedgeAt.inl a₀, by simp, cwStickSlideLeft f hf0, ?_⟩
    change WedgeAt.paste (WedgeAt.inl ∘ f) WedgeAt.inr (WedgeAt.inl a₀) = WedgeAt.left x
    rw [WedgeAt.paste_inl, Function.comp_apply, hfa, WedgeAt.inl_of_ne x.property]
  | right s =>
    by_cases hs1 : s.val = 1
    · refine ⟨cwStickTip, by simp, Homeomorph.refl _, ?_⟩
      change WedgeAt.inr 1 = WedgeAt.right s
      rw [← hs1, WedgeAt.inr_of_ne s.property]
    · have hs : (s.val : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne s.val.property.1 (fun h ↦ s.property (Subtype.ext h.symm)),
         lt_of_le_of_ne s.val.property.2 (fun h ↦ hs1 (Subtype.ext h))⟩
      let r : Ioo (0 : ℝ) 1 := ⟨s.val, hs⟩
      refine ⟨cwStickMid, by simp,
        cwStickSlideRight (intervalMidHomeo r) (intervalMidHomeo_zero r), ?_⟩
      change WedgeAt.paste WedgeAt.inl (WedgeAt.inr ∘ intervalMidHomeo r) (WedgeAt.inr _) =
        WedgeAt.right s
      rw [WedgeAt.paste_inr _ _ (by simp [intervalMidHomeo_zero]), Function.comp_apply,
        intervalMidHomeo_half]
      exact WedgeAt.inr_of_ne s.property

end CWStickTheory

/-! ### Part 4: Punctured-complement connectedness and three concrete stick landmarks -/

section PuncturedComplements

/-- In a product `A × B` of two nontrivial path-connected spaces, removing a single point leaves a
preconnected subspace. -/
private lemma prod_compl_singleton_isPreconnected {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [PathConnectedSpace A] [PathConnectedSpace B]
    [Nontrivial A] [Nontrivial B] (a₀ : A) (b₀ : B) :
    IsPreconnected ({(a₀, b₀)}ᶜ : Set (A × B)) := by
  obtain ⟨a₁, ha₁⟩ := exists_ne a₀
  obtain ⟨b₁, hb₁⟩ := exists_ne b₀
  have hbase : (a₁, b₁) ∈ ({(a₀, b₀)}ᶜ : Set (A × B)) := fun h ↦ ha₁ (Prod.mk.inj h).1
  suffices hpc : IsPathConnected ({(a₀, b₀)}ᶜ : Set (A × B)) from hpc.isConnected.isPreconnected
  refine ⟨(a₁, b₁), hbase, fun ⟨a, b⟩ hab ↦ ?_⟩
  have hne : a ≠ a₀ ∨ b ≠ b₀ := by
    by_contra h
    push Not at h
    exact hab (Prod.ext h.1 h.2)
  rcases hne with ha | hb
  · obtain ⟨γ₁⟩ := PathConnectedSpace.joined a₁ a
    obtain ⟨γ₂⟩ := PathConnectedSpace.joined b₁ b
    have hj1 : JoinedIn ({(a₀, b₀)}ᶜ : Set (A × B)) (a₁, b₁) (a, b₁) :=
      ⟨γ₁.map (continuous_id.prodMk continuous_const), fun t h ↦ hb₁ (Prod.mk.inj h).2⟩
    have hj2 : JoinedIn ({(a₀, b₀)}ᶜ : Set (A × B)) (a, b₁) (a, b) :=
      ⟨γ₂.map (continuous_const.prodMk continuous_id), fun t h ↦ ha (Prod.mk.inj h).1⟩
    exact hj1.trans hj2
  · obtain ⟨γ₁⟩ := PathConnectedSpace.joined b₁ b
    obtain ⟨γ₂⟩ := PathConnectedSpace.joined a₁ a
    have hj1 : JoinedIn ({(a₀, b₀)}ᶜ : Set (A × B)) (a₁, b₁) (a₁, b) :=
      ⟨γ₁.map (continuous_const.prodMk continuous_id), fun t h ↦ ha₁ (Prod.mk.inj h).1⟩
    have hj2 : JoinedIn ({(a₀, b₀)}ᶜ : Set (A × B)) (a₁, b) (a, b) :=
      ⟨γ₂.map (continuous_id.prodMk continuous_const), fun t h ↦ hb (Prod.mk.inj h).2⟩
    exact hj1.trans hj2

/-- Removing `(1, 1)` from the 2-torus `Circle × Circle` leaves a preconnected subspace. -/
theorem torus_compl_singleton_isPreconnected :
    IsPreconnected ({((1 : Circle), (1 : Circle))}ᶜ : Set (Circle × Circle)) := by
  have : PathConnectedSpace (EuclSphere 1) := euclSphere_pathConnected 0
  have : PathConnectedSpace Circle :=
    pathConnectedSpace_of_homotopyEquiv circleHomeomorphEuclSphereOne.toHomotopyEquiv
  have : Nontrivial Circle := Circle.nontrivial
  exact prod_compl_singleton_isPreconnected (1 : Circle) (1 : Circle)

/-- Removing a single point from `EuclSphere k` leaves a preconnected subspace. -/
private lemma euclSphere_compl_singleton_isPreconnected (k : ℕ) (p₀ : EuclSphere k) :
    IsPreconnected ({p₀}ᶜ : Set (EuclSphere k)) := by
  let np : EuclSphere k := ⟨-p₀.val, by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp p₀.property⟩
  have hnp_ne : np ≠ p₀ := fun h ↦ by
    have hval : -p₀.val = p₀.val := congrArg Subtype.val h
    have h0 : p₀.val = 0 := by
      have h2 : (2 : ℝ) • p₀.val = 0 := by
        rw [two_smul]
        calc p₀.val + p₀.val = (-p₀.val) + p₀.val := by rw [hval]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have h1 : ‖p₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp p₀.property
    rw [h0, norm_zero] at h1
    norm_num at h1
  suffices hpc : IsPathConnected ({p₀}ᶜ : Set (EuclSphere k)) from hpc.isConnected.isPreconnected
  refine ⟨np, hnp_ne, fun x hx ↦ ?_⟩
  let raw : I → EuclideanSpace ℝ (Fin (k + 1)) := fun t ↦
    (1 - (t : ℝ)) • (-p₀.val) + (t : ℝ) • x.val
  have hx_norm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hp_norm : ‖p₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp p₀.property
  have hraw_ne : ∀ t : I, raw t ≠ 0 := fun t h0 ↦ by
    have heq : (t : ℝ) • x.val = (1 - (t : ℝ)) • p₀.val := by
      have h1 : (t : ℝ) • x.val + (1 - (t : ℝ)) • (-p₀.val) = 0 := (add_comm _ _).trans h0
      rw [smul_neg] at h1
      exact eq_of_sub_eq_zero h1
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, hx_norm, hp_norm, mul_one, mul_one,
      Real.norm_of_nonneg t.property.1, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)] at hnorm
    have ht_half : (t : ℝ) = 1 / 2 := by linarith
    rw [ht_half] at heq
    norm_num at heq
    exact hx (Subtype.ext heq)
  have hraw_cont : Continuous raw :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hraw_sphere :
      ∀ t : I, ‖raw t‖⁻¹ • raw t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun t ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hraw_ne t))]
  let γ : Path np x :=
    { toFun := fun t ↦ ⟨‖raw t‖⁻¹ • raw t, hraw_sphere t⟩
      continuous_toFun :=
        ((hraw_cont.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (hraw_ne t)).smul hraw_cont).subtype_mk
          hraw_sphere
      source' := by
        apply Subtype.ext
        have h0 : raw 0 = -p₀.val := by simp [raw]
        change ‖raw 0‖⁻¹ • raw 0 = -p₀.val
        rw [h0, norm_neg, hp_norm, inv_one, one_smul]
      target' := by
        apply Subtype.ext
        have h1 : raw 1 = x.val := by simp [raw]
        change ‖raw 1‖⁻¹ • raw 1 = x.val
        rw [h1, hx_norm, inv_one, one_smul] }
  refine ⟨γ, fun t hEq ↦ ?_⟩
  have hval : ‖raw t‖⁻¹ • raw t = p₀.val := congrArg Subtype.val hEq
  have hraw_eq : raw t = ‖raw t‖ • p₀.val := by
    have := congrArg (‖raw t‖ • ·) hval
    rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hraw_ne t)), one_smul] at this
  have htx : (t : ℝ) • x.val = (‖raw t‖ + (1 - (t : ℝ))) • p₀.val := by
    have h1 : (t : ℝ) • x.val - (1 - (t : ℝ)) • p₀.val = ‖raw t‖ • p₀.val := by
      calc (t : ℝ) • x.val - (1 - (t : ℝ)) • p₀.val
          = (t : ℝ) • x.val + -((1 - (t : ℝ)) • p₀.val) := sub_eq_add_neg _ _
        _ = -((1 - (t : ℝ)) • p₀.val) + (t : ℝ) • x.val := add_comm _ _
        _ = (1 - (t : ℝ)) • (-p₀.val) + (t : ℝ) • x.val := by rw [smul_neg]
        _ = ‖raw t‖ • p₀.val := hraw_eq
    rw [add_smul]
    exact eq_add_of_sub_eq h1
  have hpos_r : 0 < ‖raw t‖ + (1 - (t : ℝ)) := by
    linarith [norm_pos_iff.mpr (hraw_ne t), t.property.2]
  have htpos : 0 < (t : ℝ) := by
    by_contra hle
    have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp hle) t.property.1
    rw [ht0, zero_smul] at htx
    have hp0 : p₀.val = 0 := (smul_eq_zero.mp htx.symm).resolve_left (by linarith)
    rw [hp0, norm_zero] at hp_norm; norm_num at hp_norm
  have hnorm := congrArg norm htx
  rw [norm_smul, norm_smul, hx_norm, hp_norm, mul_one, mul_one,
    Real.norm_of_nonneg htpos.le, Real.norm_of_nonneg hpos_r.le] at hnorm
  rw [← hnorm] at htx
  exact hx (Subtype.ext (smul_right_injective _ htpos.ne' htx))

/-- Removing `1` from `ThreeSphere` leaves a preconnected subspace. -/
theorem threeSphere_compl_singleton_isPreconnected :
    IsPreconnected ({(1 : ThreeSphere)}ᶜ : Set ThreeSphere) := by
  let e := threeSphereHomeomorphEuclSphere3
  have hE := euclSphere_compl_singleton_isPreconnected 3 (e 1)
  have himg : e.symm '' ({e 1}ᶜ : Set (EuclSphere 3)) =
      ({(1 : ThreeSphere)}ᶜ : Set ThreeSphere) := by
    ext x
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ heq; exact hy (e.symm.injective (heq.trans (e.symm_apply_apply 1).symm))
    · intro hx; exact ⟨e x, fun h ↦ hx (e.injective h), e.symm_apply_apply x⟩
  rw [← himg]
  exact hE.image e.symm e.symm.continuous.continuousOn

/-- Removing `{north, -north}` from `EuclSphere 3` leaves a preconnected subspace (every point
deforms radially to the equator `EuclSphere 2`). -/
private lemma euclSphere3_compl_antipodal_isPreconnected :
    IsPreconnected ({x : EuclSphere 3 | x.val ≠ !₂[0, 0, 0, 1] ∧ x.val ≠ !₂[0, 0, 0, -1]}) := by
  let S : Set (EuclSphere 3) := {x | x.val ≠ !₂[0, 0, 0, 1] ∧ x.val ≠ !₂[0, 0, 0, -1]}
  let eqIncl : EuclSphere 2 → EuclSphere 3 := fun y ↦
    ⟨!₂[y.val 0, y.val 1, y.val 2, 0], by
      rw [mem_sphere_zero_iff_norm]
      have hy : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
      have hsq : ‖(!₂[y.val 0, y.val 1, y.val 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
        have hy2 : ‖y.val‖ ^ 2 = 1 := by rw [hy]; norm_num
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hy2
        simpa using hy2
      nlinarith [norm_nonneg (!₂[y.val 0, y.val 1, y.val 2, 0] : EuclideanSpace ℝ (Fin 4))]⟩
  have heqIncl_cont : Continuous eqIncl :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin 4 ↦ by
      fin_cases i
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val
      · exact continuous_const)).subtype_mk _
  have heqIncl_mem : ∀ y : EuclSphere 2, eqIncl y ∈ S := fun y ↦ ⟨fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h; simp [eqIncl] at this, fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h; simp [eqIncl] at this⟩
  let e0 : EuclSphere 2 := ⟨!₂[1, 0, 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp
    nlinarith [norm_nonneg (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))]⟩
  suffices hpc : IsPathConnected S from hpc.isConnected.isPreconnected
  have : PathConnectedSpace (EuclSphere 2) := euclSphere_pathConnected 1
  refine ⟨eqIncl e0, heqIncl_mem e0, fun x hx ↦ ?_⟩
  -- Check that the first 3 coordinates of `x` are not all zero.
  have h3_ne : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 > 0 := by
    have hx2 : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 + x.val 3 ^ 2 = 1 := by
      have hsq : ‖x.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.property]; norm_num
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    by_contra hle
    push Not at hle
    have h0 : x.val 0 = 0 ∧ x.val 1 = 0 ∧ x.val 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (x.val 0), sq_nonneg (x.val 1), sq_nonneg (x.val 2)]
    rw [h0.1, h0.2.1, h0.2.2] at hx2
    norm_num at hx2
    rcases hx2 with h1 | hm1
    · exact hx.1 (by ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2, h1])
    · exact hx.2 (by ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2, hm1])
  let v3 : EuclideanSpace ℝ (Fin 3) := !₂[x.val 0, x.val 1, x.val 2]
  have hv3_ne : v3 ≠ 0 := fun h0 ↦ by
    have c0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0
    have c1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h0
    have c2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h0
    simp [v3] at c0 c1 c2
    nlinarith
  let yx : EuclSphere 2 := ⟨‖v3‖⁻¹ • v3, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv3_ne)]⟩
  have hj1 : JoinedIn S (eqIncl e0) (eqIncl yx) := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined e0 yx
    exact ⟨γ.map heqIncl_cont, fun t ↦ heqIncl_mem (γ t)⟩
  -- Deform `eqIncl yx` to `x` by raising the 4th coordinate linearly.
  let raw : I → EuclideanSpace ℝ (Fin 4) := fun t ↦
    !₂[x.val 0, x.val 1, x.val 2, (t : ℝ) * x.val 3]
  have hraw_ne : ∀ t : I, raw t ≠ 0 := fun t h0 ↦ by
    have c0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) h0
    have c1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1) h0
    have c2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 2) h0
    simp [raw] at c0 c1 c2
    nlinarith
  have hraw_cont : Continuous raw :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin 4 ↦ by
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_subtype_val.mul continuous_const)
  have hnorm0 : ‖raw 0‖ = ‖v3‖ := by
    have hsq : ‖raw 0‖ ^ 2 = ‖v3‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three]
      simp [raw, v3]
    nlinarith [norm_nonneg (raw 0), norm_nonneg v3]
  have hraw_sphere : ∀ t : I, ‖raw t‖⁻¹ • raw t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun t ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hraw_ne t))]
  let γ₂ : Path (eqIncl yx) x :=
    { toFun := fun t ↦ ⟨‖raw t‖⁻¹ • raw t, hraw_sphere t⟩
      continuous_toFun :=
        ((hraw_cont.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (hraw_ne t)).smul hraw_cont).subtype_mk
          hraw_sphere
      source' := by
        apply Subtype.ext; ext i
        change ‖raw 0‖⁻¹ * raw 0 i = (eqIncl yx).val i
        rw [hnorm0]
        fin_cases i <;> simp [raw, eqIncl, yx, v3]
      target' := by
        apply Subtype.ext
        have h1 : raw 1 = x.val := by ext i; fin_cases i <;> simp [raw]
        change ‖raw 1‖⁻¹ • raw 1 = x.val
        rw [h1, mem_sphere_zero_iff_norm.mp x.property, inv_one, one_smul] }
  have hj2 : JoinedIn S (eqIncl yx) x := ⟨γ₂, fun t ↦ by
    have hinv : ‖raw t‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hraw_ne t))
    constructor
    · intro h
      have c0 : ‖raw t‖⁻¹ * x.val 0 = 0 := by
        simpa [γ₂, raw] using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) h
      have c1 : ‖raw t‖⁻¹ * x.val 1 = 0 := by
        simpa [γ₂, raw] using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1) h
      have c2 : ‖raw t‖⁻¹ * x.val 2 = 0 := by
        simpa [γ₂, raw] using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 2) h
      have h0 := (mul_eq_zero.mp c0).resolve_left hinv
      have h1 := (mul_eq_zero.mp c1).resolve_left hinv
      have h2 := (mul_eq_zero.mp c2).resolve_left hinv
      nlinarith
    · intro h
      have c0 : ‖raw t‖⁻¹ * x.val 0 = 0 := by
        simpa [γ₂, raw] using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) h
      have c1 : ‖raw t‖⁻¹ * x.val 1 = 0 := by
        simpa [γ₂, raw] using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1) h
      have c2 : ‖raw t‖⁻¹ * x.val 2 = 0 := by
        simpa [γ₂, raw] using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 2) h
      have h0 := (mul_eq_zero.mp c0).resolve_left hinv
      have h1 := (mul_eq_zero.mp c1).resolve_left hinv
      have h2 := (mul_eq_zero.mp c2).resolve_left hinv
      nlinarith⟩
  exact hj1.trans hj2

/-- Removing `1` from `RealProjectiveThreeSpace` leaves a preconnected subspace. -/
theorem realProjectiveThreeSpace_compl_singleton_isPreconnected :
    IsPreconnected ({(1 : RealProjectiveThreeSpace)}ᶜ : Set RealProjectiveThreeSpace) := by
  let S : Set (EuclSphere 3) := {x | x.val ≠ !₂[0, 0, 0, 1] ∧ x.val ≠ !₂[0, 0, 0, -1]}
  let n0 : EuclSphere 3 := ⟨!₂[0, 0, 0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(!₂[0, 0, 0, 1] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]; simp
    nlinarith [norm_nonneg (!₂[0, 0, 0, 1] : EuclideanSpace ℝ (Fin 4))]⟩
  have himg : qRP3 '' S = ({qRP3 n0}ᶜ : Set RealProjectiveThreeSpace) := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff, S]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩ heq
      rcases (qRP3_eq_iff x n0).mp heq with h | h
      · exact h1 h
      · apply h2
        rw [h]; ext i; fin_cases i <;> simp [n0]
    · intro hy
      obtain ⟨x, rfl⟩ := surjective_qRP3 y
      refine ⟨x, ⟨fun h1 ↦ hy ((qRP3_eq_iff x n0).mpr (Or.inl h1)), fun h2 ↦ hy ?_⟩, rfl⟩
      rw [qRP3_eq_iff]
      right
      rw [h2]; ext i; fin_cases i <;> simp [n0]
  have hqn0 : IsPreconnected ({qRP3 n0}ᶜ : Set RealProjectiveThreeSpace) := by
    rw [← himg]
    exact euclSphere3_compl_antipodal_isPreconnected.image qRP3 continuous_qRP3.continuousOn
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  obtain ⟨φ, hφ⟩ := HomogeneousSpace.out (qRP3 n0) (1 : RealProjectiveThreeSpace)
  have himg2 : φ '' ({qRP3 n0}ᶜ : Set RealProjectiveThreeSpace) =
      ({(1 : RealProjectiveThreeSpace)}ᶜ : Set RealProjectiveThreeSpace) := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩ heq; exact ha (φ.injective (heq.trans hφ.symm))
    · intro hy; exact ⟨φ.symm y, fun h ↦ hy (by rw [← φ.apply_symm_apply y, h, hφ]),
        φ.apply_symm_apply y⟩
  rw [← himg2]
  exact hqn0.image φ φ.continuous.continuousOn

end PuncturedComplements

/-! #### Landmark 1: `TorusStick` (`T² ∨ [0, 1]`) — complete profile -/

/-- The 2-torus with an attached stick: `T² ∨ [0, 1]`. -/
abbrev TorusStick : Type := CWStick (Circle × Circle) (1, 1)

section TorusStickLandmarks

private lemma torus_pathConnectedSpace : PathConnectedSpace (Circle × Circle) := by
  have : PathConnectedSpace (EuclSphere 1) := euclSphere_pathConnected 0
  have : PathConnectedSpace Circle :=
    pathConnectedSpace_of_homotopyEquiv circleHomeomorphEuclSphereOne.toHomotopyEquiv
  infer_instance

private lemma torus_nontrivial : Nontrivial (Circle × Circle) := by
  have : Nontrivial Circle := Circle.nontrivial
  infer_instance

private lemma torus_homogeneous : HomogeneousSpace (Circle × Circle) :=
  topologicalGroup_homogeneous (Circle × Circle)

private lemma torus_stronglyLocallyHomogeneous :
    StronglyLocallyHomogeneousSpace (Circle × Circle) := by
  have : CWComplexSpace (Circle × Circle) := torus_cwComplexSpace
  have : FiniteDimensionalSpace (Circle × Circle) := cw_compact_finiteDimensional
  have : HomogeneousSpace (Circle × Circle) := torus_homogeneous
  exact cw_finiteDimensional_homogeneous_stronglyLocallyHomogeneous

/-- `TorusStick` is a CW-complex. -/
theorem torusStick_cwComplexSpace : CWComplexSpace TorusStick := by
  have : CWComplexSpace (Circle × Circle) := torus_cwComplexSpace
  have : HomogeneousSpace (Circle × Circle) := torus_homogeneous
  exact cwStick_cwComplexSpace

/-- `TorusStick` is compact. -/
theorem torusStick_compactSpace : CompactSpace TorusStick := cwStick_compactSpace

/-- `TorusStick` is locally compact. -/
theorem torusStick_locallyCompactSpace : LocallyCompactSpace TorusStick := by
  have : CWComplexSpace TorusStick := torusStick_cwComplexSpace
  have : CompactSpace TorusStick := torusStick_compactSpace
  exact cw_compact_locallyCompact

/-- `TorusStick` is separable. -/
theorem torusStick_separableSpace : SeparableSpace TorusStick := by
  have : CWComplexSpace TorusStick := torusStick_cwComplexSpace
  have : CompactSpace TorusStick := torusStick_compactSpace
  exact cw_compact_separable

/-- `TorusStick` is path-connected. -/
theorem torusStick_pathConnectedSpace : PathConnectedSpace TorusStick := by
  have : PathConnectedSpace (Circle × Circle) := torus_pathConnectedSpace
  exact cwStick_pathConnectedSpace

/-- `TorusStick` is connected. -/
theorem torusStick_connectedSpace : ConnectedSpace TorusStick :=
  torusStick_pathConnectedSpace.connectedSpace

/-- `TorusStick` is preconnected. -/
theorem torusStick_preconnectedSpace : PreconnectedSpace TorusStick :=
  torusStick_connectedSpace.toPreconnectedSpace

/-- `TorusStick` is not a subsingleton. -/
theorem torusStick_not_subsingleton : ¬Subsingleton TorusStick := cwStick_not_subsingleton

/-- `TorusStick` is finite-dimensional. -/
theorem torusStick_finiteDimensional : FiniteDimensionalSpace TorusStick := by
  have : CWComplexSpace TorusStick := torusStick_cwComplexSpace
  have : CompactSpace TorusStick := torusStick_compactSpace
  exact cw_compact_finiteDimensional

/-- `Homeo(TorusStick)` with the compact-open topology is a topological group. -/
theorem torusStick_compactOpenHomeoGroup : CompactOpenHomeoGroup TorusStick := by
  have : CWComplexSpace TorusStick := torusStick_cwComplexSpace
  have : LocallyCompactSpace TorusStick := torusStick_locallyCompactSpace
  exact cw_locallyCompact_compactOpenHomeoGroup

/-- `TorusStick` is not contractible. -/
theorem torusStick_not_contractible : ¬ContractibleSpace TorusStick := by
  rw [cwStick_contractible_iff, prod_contractible_iff]
  exact fun h ↦ circle_not_contractible h.1

/-- `TorusStick` is not simply connected. -/
theorem torusStick_not_simplyConnected : ¬SimplyConnectedSpace TorusStick := by
  rw [cwStick_simplyConnected_iff, prod_simplyConnected_iff]
  exact fun h ↦ circle_not_simplyConnected h.1

/-- `TorusStick` has abelian fundamental group (`π₁ ≅ ℤ²`). -/
theorem torusStick_abelianFundamentalGroup : AbelianFundamentalGroupSpace TorusStick := by
  have : PathConnectedSpace (Circle × Circle) := torus_pathConnectedSpace
  rw [cwStick_abelianFundamentalGroup_iff, prod_abelianFundamentalGroup_iff]
  exact ⟨circle_abelianFundamentalGroup, circle_abelianFundamentalGroup⟩

/-- `TorusStick` does not have finite fundamental group (`π₁ ≅ ℤ²`). -/
theorem torusStick_not_finiteFundamentalGroup : ¬FiniteFundamentalGroupSpace TorusStick := by
  have : PathConnectedSpace (Circle × Circle) := torus_pathConnectedSpace
  rw [cwStick_finiteFundamentalGroup_iff, prod_finiteFundamentalGroup_iff]
  exact fun h ↦ circle_not_finiteFundamentalGroup h.1

/-- `TorusStick` has finitely generated fundamental group (`π₁ ≅ ℤ²`). -/
theorem torusStick_finitelyGeneratedFundamentalGroup :
    FinitelyGeneratedFundamentalGroupSpace TorusStick := by
  have : PathConnectedSpace (Circle × Circle) := torus_pathConnectedSpace
  rw [cwStick_finitelyGeneratedFundamentalGroup_iff, prod_finitelyGeneratedFundamentalGroup_iff]
  exact ⟨circle_finitelyGeneratedFundamentalGroup, circle_finitelyGeneratedFundamentalGroup⟩

/-- `TorusStick` has torsion-free fundamental group (`π₁ ≅ ℤ²`). -/
theorem torusStick_torsionFreeFundamentalGroup : TorsionFreeFundamentalGroupSpace TorusStick := by
  have : PathConnectedSpace (Circle × Circle) := torus_pathConnectedSpace
  rw [cwStick_torsionFreeFundamentalGroup_iff, prod_torsionFreeFundamentalGroup_iff]
  exact ⟨circle_torsionFreeFundamentalGroup, circle_torsionFreeFundamentalGroup⟩

/-- `TorusStick` is aspherical. -/
theorem torusStick_aspherical : AsphericalSpace TorusStick := by
  rw [cwStick_aspherical_iff, prod_aspherical_iff]
  exact ⟨circle_aspherical, circle_aspherical⟩

/-- `TorusStick` admits an H-space structure (homotopy equivalent to the topological group `T²`). -/
theorem torusStick_admitsHSpaceStructure : AdmitsHSpaceStructure TorusStick := by
  have : HomogeneousSpace (Circle × Circle) := torus_homogeneous
  have : AdmitsTopologicalGroupStructure (Circle × Circle) :=
    topologicalGroup_admitsTopologicalGroupStructure (Circle × Circle)
  have : AdmitsHSpaceStructure (Circle × Circle) :=
    admitsTopologicalGroupStructure_admitsHSpaceStructure
  exact cwStick_admitsHSpaceStructure

/-- `TorusStick` is not acyclic. -/
theorem torusStick_not_acyclic : ¬AcyclicSpace TorusStick := by
  rw [cwStick_acyclic_iff]
  exact torus_not_acyclic

/-- `TorusStick` is not rationally acyclic. -/
theorem torusStick_not_rationallyAcyclic : ¬RationallyAcyclicSpace TorusStick := by
  rw [cwStick_rationallyAcyclic_iff]
  exact torus_not_rationallyAcyclic

/-- `TorusStick` does not have trivial first homology (`H₁ ≅ ℤ²`). -/
theorem torusStick_not_trivialFirstHomology : ¬TrivialFirstHomologySpace TorusStick := by
  rw [cwStick_trivialFirstHomology_iff]
  exact torus_not_trivialFirstHomology

/-- `TorusStick` has torsion-free integral homology. -/
theorem torusStick_torsionFreeHomology : TorsionFreeHomologySpace TorusStick := by
  rw [cwStick_torsionFreeHomology_iff]
  exact torus_torsionFreeHomology

/-- `TorusStick` has finitely generated integral homology. -/
theorem torusStick_finitelyGeneratedHomology : FinitelyGeneratedHomologySpace TorusStick := by
  rw [cwStick_finitelyGeneratedHomology_iff]
  exact torus_finitelyGeneratedHomology

/-- `TorusStick` has Euler characteristic zero (`χ = 0`). -/
theorem torusStick_eulerCharacteristicZero : EulerCharacteristicZeroSpace TorusStick := by
  rw [cwStick_eulerCharacteristicZero_iff]
  exact torus_eulerCharacteristicZero

/-- `TorusStick` does not have covering dimension at most `1`. -/
theorem torusStick_not_dimAtMostOne : ¬DimAtMostOneSpace TorusStick :=
  cwStick_not_dimAtMostOne torus_not_dimAtMostOne

/-- `TorusStick` does not have the fixed-point property. -/
theorem torusStick_not_fixedPointProperty : ¬FixedPointProperty TorusStick := by
  have : Nontrivial (Circle × Circle) := torus_nontrivial
  exact cwStick_not_fixedPointProperty (topologicalGroup_not_fixedPointProperty (Circle × Circle))

/-- `TorusStick` has the homeomorphism fixed-point property (every homeomorphism fixes `glue`). -/
theorem torusStick_homeomorphismFixedPointProperty :
    HomeomorphismFixedPointProperty TorusStick := by
  have : PreconnectedSpace (Circle × Circle) :=
    torus_pathConnectedSpace.connectedSpace.toPreconnectedSpace
  have : Nontrivial (Circle × Circle) := torus_nontrivial
  have : HomogeneousSpace (Circle × Circle) := torus_homogeneous
  exact cwStick_homeomorphismFixedPointProperty torus_compl_singleton_isPreconnected

/-- `TorusStick` is not homogeneous. -/
theorem torusStick_not_homogeneous : ¬HomogeneousSpace TorusStick := by
  have : PreconnectedSpace (Circle × Circle) :=
    torus_pathConnectedSpace.connectedSpace.toPreconnectedSpace
  have : Nontrivial (Circle × Circle) := torus_nontrivial
  have : HomogeneousSpace (Circle × Circle) := torus_homogeneous
  exact cwStick_not_homogeneous torus_compl_singleton_isPreconnected

/-- `TorusStick` does not admit a topological group structure. -/
theorem torusStick_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure TorusStick := by
  have : PreconnectedSpace (Circle × Circle) :=
    torus_pathConnectedSpace.connectedSpace.toPreconnectedSpace
  have : Nontrivial (Circle × Circle) := torus_nontrivial
  have : HomogeneousSpace (Circle × Circle) := torus_homogeneous
  exact cwStick_not_admitsTopologicalGroupStructure torus_compl_singleton_isPreconnected

/-- `TorusStick` is not strongly locally homogeneous. -/
theorem torusStick_not_stronglyLocallyHomogeneous :
    ¬StronglyLocallyHomogeneousSpace TorusStick := by
  have : PreconnectedSpace (Circle × Circle) :=
    torus_pathConnectedSpace.connectedSpace.toPreconnectedSpace
  have : Nontrivial (Circle × Circle) := torus_nontrivial
  have : HomogeneousSpace (Circle × Circle) := torus_homogeneous
  exact cwStick_not_stronglyLocallyHomogeneous torus_compl_singleton_isPreconnected

/-- `TorusStick` is not rigid. -/
theorem torusStick_not_rigid : ¬RigidSpace TorusStick := cwStick_not_rigid

/-- `TorusStick` has finitely many homeomorphism orbits (4 orbits). -/
theorem torusStick_finitelyManyOrbits : FinitelyManyOrbitsSpace TorusStick := by
  have : Nontrivial (Circle × Circle) := torus_nontrivial
  have : StronglyLocallyHomogeneousSpace (Circle × Circle) := torus_stronglyLocallyHomogeneous
  exact cwStick_finitelyManyOrbits torus_compl_singleton_isPreconnected

end TorusStickLandmarks

/-! #### Landmark 2: `ThreeSphereStick` (`S³ ∨ [0, 1]`) — complete profile -/

/-- The 3-sphere with an attached stick: `S³ ∨ [0, 1]`. -/
abbrev ThreeSphereStick : Type := CWStick ThreeSphere 1

section ThreeSphereStickLandmarks

/-- `ThreeSphereStick` is a CW-complex. -/
theorem threeSphereStick_cwComplexSpace : CWComplexSpace ThreeSphereStick := by
  have : CWComplexSpace ThreeSphere := threeSphere_cwComplexSpace
  have : HomogeneousSpace ThreeSphere := threeSphere_homogeneous
  exact cwStick_cwComplexSpace

/-- `ThreeSphereStick` is compact. -/
theorem threeSphereStick_compactSpace : CompactSpace ThreeSphereStick := cwStick_compactSpace

/-- `ThreeSphereStick` is locally compact. -/
theorem threeSphereStick_locallyCompactSpace : LocallyCompactSpace ThreeSphereStick := by
  have : CWComplexSpace ThreeSphereStick := threeSphereStick_cwComplexSpace
  have : CompactSpace ThreeSphereStick := threeSphereStick_compactSpace
  exact cw_compact_locallyCompact

/-- `ThreeSphereStick` is separable. -/
theorem threeSphereStick_separableSpace : SeparableSpace ThreeSphereStick := by
  have : CWComplexSpace ThreeSphereStick := threeSphereStick_cwComplexSpace
  have : CompactSpace ThreeSphereStick := threeSphereStick_compactSpace
  exact cw_compact_separable

/-- `ThreeSphereStick` is path-connected. -/
theorem threeSphereStick_pathConnectedSpace : PathConnectedSpace ThreeSphereStick := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  exact cwStick_pathConnectedSpace

/-- `ThreeSphereStick` is connected. -/
theorem threeSphereStick_connectedSpace : ConnectedSpace ThreeSphereStick :=
  threeSphereStick_pathConnectedSpace.connectedSpace

/-- `ThreeSphereStick` is preconnected. -/
theorem threeSphereStick_preconnectedSpace : PreconnectedSpace ThreeSphereStick :=
  threeSphereStick_connectedSpace.toPreconnectedSpace

/-- `ThreeSphereStick` is not a subsingleton. -/
theorem threeSphereStick_not_subsingleton : ¬Subsingleton ThreeSphereStick :=
  cwStick_not_subsingleton

/-- `ThreeSphereStick` is finite-dimensional. -/
theorem threeSphereStick_finiteDimensional : FiniteDimensionalSpace ThreeSphereStick := by
  have : CWComplexSpace ThreeSphereStick := threeSphereStick_cwComplexSpace
  have : CompactSpace ThreeSphereStick := threeSphereStick_compactSpace
  exact cw_compact_finiteDimensional

/-- `Homeo(ThreeSphereStick)` with the compact-open topology is a topological group. -/
theorem threeSphereStick_compactOpenHomeoGroup : CompactOpenHomeoGroup ThreeSphereStick := by
  have : CWComplexSpace ThreeSphereStick := threeSphereStick_cwComplexSpace
  have : LocallyCompactSpace ThreeSphereStick := threeSphereStick_locallyCompactSpace
  exact cw_locallyCompact_compactOpenHomeoGroup

/-- `ThreeSphereStick` is not contractible. -/
theorem threeSphereStick_not_contractible : ¬ContractibleSpace ThreeSphereStick := by
  rw [cwStick_contractible_iff]
  exact threeSphere_not_contractible

/-- `ThreeSphereStick` is simply connected. -/
theorem threeSphereStick_simplyConnected : SimplyConnectedSpace ThreeSphereStick := by
  rw [cwStick_simplyConnected_iff]
  exact threeSphere_simplyConnected

/-- `ThreeSphereStick` has abelian fundamental group. -/
theorem threeSphereStick_abelianFundamentalGroup :
    AbelianFundamentalGroupSpace ThreeSphereStick := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  rw [cwStick_abelianFundamentalGroup_iff]
  exact threeSphere_abelianFundamentalGroup

/-- `ThreeSphereStick` has finite fundamental group. -/
theorem threeSphereStick_finiteFundamentalGroup :
    FiniteFundamentalGroupSpace ThreeSphereStick := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  rw [cwStick_finiteFundamentalGroup_iff]
  exact threeSphere_finiteFundamentalGroup

/-- `ThreeSphereStick` has finitely generated fundamental group. -/
theorem threeSphereStick_finitelyGeneratedFundamentalGroup :
    FinitelyGeneratedFundamentalGroupSpace ThreeSphereStick := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  rw [cwStick_finitelyGeneratedFundamentalGroup_iff]
  exact threeSphere_finitelyGeneratedFundamentalGroup

/-- `ThreeSphereStick` has torsion-free fundamental group. -/
theorem threeSphereStick_torsionFreeFundamentalGroup :
    TorsionFreeFundamentalGroupSpace ThreeSphereStick := by
  have : PathConnectedSpace ThreeSphere := threeSphere_pathConnectedSpace
  rw [cwStick_torsionFreeFundamentalGroup_iff]
  exact threeSphere_torsionFreeFundamentalGroup

/-- `ThreeSphereStick` is not aspherical. -/
theorem threeSphereStick_not_aspherical : ¬AsphericalSpace ThreeSphereStick := by
  rw [cwStick_aspherical_iff]
  exact threeSphere_not_aspherical

/-- `ThreeSphereStick` admits an H-space structure (homotopy equivalent to `SU(2) = S³`). -/
theorem threeSphereStick_admitsHSpaceStructure : AdmitsHSpaceStructure ThreeSphereStick := by
  have : HomogeneousSpace ThreeSphere := threeSphere_homogeneous
  have : AdmitsHSpaceStructure ThreeSphere := threeSphere_admitsHSpaceStructure
  exact cwStick_admitsHSpaceStructure

/-- `ThreeSphereStick` is not acyclic. -/
theorem threeSphereStick_not_acyclic : ¬AcyclicSpace ThreeSphereStick := by
  rw [cwStick_acyclic_iff]
  exact threeSphere_not_acyclic

/-- `ThreeSphereStick` is not rationally acyclic. -/
theorem threeSphereStick_not_rationallyAcyclic : ¬RationallyAcyclicSpace ThreeSphereStick := by
  rw [cwStick_rationallyAcyclic_iff]
  exact threeSphere_not_rationallyAcyclic

/-- `ThreeSphereStick` has trivial first homology (`H₁ = 0`). -/
theorem threeSphereStick_trivialFirstHomology : TrivialFirstHomologySpace ThreeSphereStick := by
  rw [cwStick_trivialFirstHomology_iff]
  exact threeSphere_trivialFirstHomology

/-- `ThreeSphereStick` has torsion-free integral homology. -/
theorem threeSphereStick_torsionFreeHomology : TorsionFreeHomologySpace ThreeSphereStick := by
  rw [cwStick_torsionFreeHomology_iff]
  exact threeSphere_torsionFreeHomology

/-- `ThreeSphereStick` has finitely generated integral homology. -/
theorem threeSphereStick_finitelyGeneratedHomology :
    FinitelyGeneratedHomologySpace ThreeSphereStick := by
  rw [cwStick_finitelyGeneratedHomology_iff]
  exact threeSphere_finitelyGeneratedHomology

/-- `ThreeSphereStick` has Euler characteristic zero (`χ = 0`). -/
theorem threeSphereStick_eulerCharacteristicZero :
    EulerCharacteristicZeroSpace ThreeSphereStick := by
  rw [cwStick_eulerCharacteristicZero_iff]
  exact threeSphere_eulerCharacteristicZero

/-- `ThreeSphereStick` does not have covering dimension at most `1`. -/
theorem threeSphereStick_not_dimAtMostOne : ¬DimAtMostOneSpace ThreeSphereStick :=
  cwStick_not_dimAtMostOne threeSphere_not_dimAtMostOne

/-- `ThreeSphereStick` does not have the fixed-point property. -/
theorem threeSphereStick_not_fixedPointProperty : ¬FixedPointProperty ThreeSphereStick :=
  cwStick_not_fixedPointProperty threeSphere_not_fixedPointProperty

/-- `ThreeSphereStick` has the homeomorphism fixed-point property. -/
theorem threeSphereStick_homeomorphismFixedPointProperty :
    HomeomorphismFixedPointProperty ThreeSphereStick := by
  have : PreconnectedSpace ThreeSphere := threeSphere_preconnectedSpace
  have : Nontrivial ThreeSphere := threeSphere_nontrivial
  have : HomogeneousSpace ThreeSphere := threeSphere_homogeneous
  exact cwStick_homeomorphismFixedPointProperty threeSphere_compl_singleton_isPreconnected

/-- `ThreeSphereStick` is not homogeneous. -/
theorem threeSphereStick_not_homogeneous : ¬HomogeneousSpace ThreeSphereStick := by
  have : PreconnectedSpace ThreeSphere := threeSphere_preconnectedSpace
  have : Nontrivial ThreeSphere := threeSphere_nontrivial
  have : HomogeneousSpace ThreeSphere := threeSphere_homogeneous
  exact cwStick_not_homogeneous threeSphere_compl_singleton_isPreconnected

/-- `ThreeSphereStick` does not admit a topological group structure. -/
theorem threeSphereStick_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure ThreeSphereStick := by
  have : PreconnectedSpace ThreeSphere := threeSphere_preconnectedSpace
  have : Nontrivial ThreeSphere := threeSphere_nontrivial
  have : HomogeneousSpace ThreeSphere := threeSphere_homogeneous
  exact cwStick_not_admitsTopologicalGroupStructure threeSphere_compl_singleton_isPreconnected

/-- `ThreeSphereStick` is not strongly locally homogeneous. -/
theorem threeSphereStick_not_stronglyLocallyHomogeneous :
    ¬StronglyLocallyHomogeneousSpace ThreeSphereStick := by
  have : PreconnectedSpace ThreeSphere := threeSphere_preconnectedSpace
  have : Nontrivial ThreeSphere := threeSphere_nontrivial
  have : HomogeneousSpace ThreeSphere := threeSphere_homogeneous
  exact cwStick_not_stronglyLocallyHomogeneous threeSphere_compl_singleton_isPreconnected

/-- `ThreeSphereStick` is not rigid. -/
theorem threeSphereStick_not_rigid : ¬RigidSpace ThreeSphereStick := cwStick_not_rigid

/-- `ThreeSphereStick` has finitely many homeomorphism orbits (4 orbits). -/
theorem threeSphereStick_finitelyManyOrbits : FinitelyManyOrbitsSpace ThreeSphereStick := by
  have : Nontrivial ThreeSphere := threeSphere_nontrivial
  have : StronglyLocallyHomogeneousSpace ThreeSphere := threeSphere_stronglyLocallyHomogeneous
  exact cwStick_finitelyManyOrbits threeSphere_compl_singleton_isPreconnected

end ThreeSphereStickLandmarks

/-! #### Landmark 3: `RP3Stick` (`ℝP³ ∨ [0, 1]`) — complete profile -/

/-- Real projective 3-space with an attached stick: `ℝP³ ∨ [0, 1]`. -/
abbrev RP3Stick : Type := CWStick RealProjectiveThreeSpace 1

section RP3StickLandmarks

/-- `RP3Stick` is a CW-complex. -/
theorem rp3Stick_cwComplexSpace : CWComplexSpace RP3Stick := by
  have : CWComplexSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_cwComplexSpace
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  exact cwStick_cwComplexSpace

/-- `RP3Stick` is compact. -/
theorem rp3Stick_compactSpace : CompactSpace RP3Stick := cwStick_compactSpace

/-- `RP3Stick` is locally compact. -/
theorem rp3Stick_locallyCompactSpace : LocallyCompactSpace RP3Stick := by
  have : CWComplexSpace RP3Stick := rp3Stick_cwComplexSpace
  have : CompactSpace RP3Stick := rp3Stick_compactSpace
  exact cw_compact_locallyCompact

/-- `RP3Stick` is separable. -/
theorem rp3Stick_separableSpace : SeparableSpace RP3Stick := by
  have : CWComplexSpace RP3Stick := rp3Stick_cwComplexSpace
  have : CompactSpace RP3Stick := rp3Stick_compactSpace
  exact cw_compact_separable

/-- `RP3Stick` is path-connected. -/
theorem rp3Stick_pathConnectedSpace : PathConnectedSpace RP3Stick := by
  have : PathConnectedSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_pathConnectedSpace
  exact cwStick_pathConnectedSpace

/-- `RP3Stick` is connected. -/
theorem rp3Stick_connectedSpace : ConnectedSpace RP3Stick :=
  rp3Stick_pathConnectedSpace.connectedSpace

/-- `RP3Stick` is preconnected. -/
theorem rp3Stick_preconnectedSpace : PreconnectedSpace RP3Stick :=
  rp3Stick_connectedSpace.toPreconnectedSpace

/-- `RP3Stick` is not a subsingleton. -/
theorem rp3Stick_not_subsingleton : ¬Subsingleton RP3Stick := cwStick_not_subsingleton

/-- `RP3Stick` is finite-dimensional. -/
theorem rp3Stick_finiteDimensional : FiniteDimensionalSpace RP3Stick := by
  have : CWComplexSpace RP3Stick := rp3Stick_cwComplexSpace
  have : CompactSpace RP3Stick := rp3Stick_compactSpace
  exact cw_compact_finiteDimensional

/-- `Homeo(RP3Stick)` with the compact-open topology is a topological group. -/
theorem rp3Stick_compactOpenHomeoGroup : CompactOpenHomeoGroup RP3Stick := by
  have : CWComplexSpace RP3Stick := rp3Stick_cwComplexSpace
  have : LocallyCompactSpace RP3Stick := rp3Stick_locallyCompactSpace
  exact cw_locallyCompact_compactOpenHomeoGroup

/-- `RP3Stick` is not contractible. -/
theorem rp3Stick_not_contractible : ¬ContractibleSpace RP3Stick := by
  rw [cwStick_contractible_iff]
  exact realProjectiveThreeSpace_not_contractible

/-- `RP3Stick` is not simply connected. -/
theorem rp3Stick_not_simplyConnected : ¬SimplyConnectedSpace RP3Stick := by
  rw [cwStick_simplyConnected_iff]
  exact realProjectiveThreeSpace_not_simplyConnected

/-- `RP3Stick` has abelian fundamental group (`π₁ ≅ ℤ/2ℤ`). -/
theorem rp3Stick_abelianFundamentalGroup : AbelianFundamentalGroupSpace RP3Stick := by
  have : PathConnectedSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_pathConnectedSpace
  rw [cwStick_abelianFundamentalGroup_iff]
  exact realProjectiveThreeSpace_abelianFundamentalGroup

/-- `RP3Stick` has finite fundamental group (`π₁ ≅ ℤ/2ℤ`). -/
theorem rp3Stick_finiteFundamentalGroup : FiniteFundamentalGroupSpace RP3Stick := by
  have : PathConnectedSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_pathConnectedSpace
  rw [cwStick_finiteFundamentalGroup_iff]
  exact realProjectiveThreeSpace_finiteFundamentalGroup

/-- `RP3Stick` has finitely generated fundamental group (`π₁ ≅ ℤ/2ℤ`). -/
theorem rp3Stick_finitelyGeneratedFundamentalGroup :
    FinitelyGeneratedFundamentalGroupSpace RP3Stick := by
  have : PathConnectedSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_pathConnectedSpace
  rw [cwStick_finitelyGeneratedFundamentalGroup_iff]
  exact realProjectiveThreeSpace_finitelyGeneratedFundamentalGroup

/-- `RP3Stick` does not have torsion-free fundamental group (`π₁ ≅ ℤ/2ℤ`). -/
theorem rp3Stick_not_torsionFreeFundamentalGroup :
    ¬TorsionFreeFundamentalGroupSpace RP3Stick := by
  have : PathConnectedSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_pathConnectedSpace
  rw [cwStick_torsionFreeFundamentalGroup_iff]
  exact realProjectiveThreeSpace_not_torsionFreeFundamentalGroup

/-- `RP3Stick` is not aspherical. -/
theorem rp3Stick_not_aspherical : ¬AsphericalSpace RP3Stick := by
  rw [cwStick_aspherical_iff]
  exact realProjectiveThreeSpace_not_aspherical

/-- `RP3Stick` admits an H-space structure (homotopy equivalent to `SO(3) = ℝP³`). -/
theorem rp3Stick_admitsHSpaceStructure : AdmitsHSpaceStructure RP3Stick := by
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  have : AdmitsHSpaceStructure RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_admitsHSpaceStructure
  exact cwStick_admitsHSpaceStructure

/-- `RP3Stick` is not acyclic. -/
theorem rp3Stick_not_acyclic : ¬AcyclicSpace RP3Stick := by
  rw [cwStick_acyclic_iff]
  exact realProjectiveThreeSpace_not_acyclic

/-- `RP3Stick` is not rationally acyclic. -/
theorem rp3Stick_not_rationallyAcyclic : ¬RationallyAcyclicSpace RP3Stick := by
  rw [cwStick_rationallyAcyclic_iff]
  exact realProjectiveThreeSpace_not_rationallyAcyclic

/-- `RP3Stick` does not have trivial first homology (`H₁ ≅ ℤ/2ℤ`). -/
theorem rp3Stick_not_trivialFirstHomology : ¬TrivialFirstHomologySpace RP3Stick := by
  rw [cwStick_trivialFirstHomology_iff]
  exact realProjectiveThreeSpace_not_trivialFirstHomology

/-- `RP3Stick` does not have torsion-free integral homology (`H₁ ≅ ℤ/2ℤ`). -/
theorem rp3Stick_not_torsionFreeHomology : ¬TorsionFreeHomologySpace RP3Stick := by
  rw [cwStick_torsionFreeHomology_iff]
  exact realProjectiveThreeSpace_not_torsionFreeHomology

/-- `RP3Stick` has finitely generated integral homology. -/
theorem rp3Stick_finitelyGeneratedHomology : FinitelyGeneratedHomologySpace RP3Stick := by
  rw [cwStick_finitelyGeneratedHomology_iff]
  exact realProjectiveThreeSpace_finitelyGeneratedHomology

/-- `RP3Stick` has Euler characteristic zero (`χ = 0`). -/
theorem rp3Stick_eulerCharacteristicZero : EulerCharacteristicZeroSpace RP3Stick := by
  rw [cwStick_eulerCharacteristicZero_iff]
  exact realProjectiveThreeSpace_eulerCharacteristicZero

/-- `RP3Stick` does not have covering dimension at most `1`. -/
theorem rp3Stick_not_dimAtMostOne : ¬DimAtMostOneSpace RP3Stick :=
  cwStick_not_dimAtMostOne realProjectiveThreeSpace_not_dimAtMostOne

/-- `RP3Stick` does not have the fixed-point property. -/
theorem rp3Stick_not_fixedPointProperty : ¬FixedPointProperty RP3Stick :=
  cwStick_not_fixedPointProperty realProjectiveThreeSpace_not_fixedPointProperty

/-- `RP3Stick` has the homeomorphism fixed-point property. -/
theorem rp3Stick_homeomorphismFixedPointProperty :
    HomeomorphismFixedPointProperty RP3Stick := by
  have : PreconnectedSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_preconnectedSpace
  have : Nontrivial RealProjectiveThreeSpace := realProjectiveThreeSpace_nontrivial
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  exact cwStick_homeomorphismFixedPointProperty
    realProjectiveThreeSpace_compl_singleton_isPreconnected

/-- `RP3Stick` is not homogeneous. -/
theorem rp3Stick_not_homogeneous : ¬HomogeneousSpace RP3Stick := by
  have : PreconnectedSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_preconnectedSpace
  have : Nontrivial RealProjectiveThreeSpace := realProjectiveThreeSpace_nontrivial
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  exact cwStick_not_homogeneous realProjectiveThreeSpace_compl_singleton_isPreconnected

/-- `RP3Stick` does not admit a topological group structure. -/
theorem rp3Stick_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure RP3Stick := by
  have : PreconnectedSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_preconnectedSpace
  have : Nontrivial RealProjectiveThreeSpace := realProjectiveThreeSpace_nontrivial
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  exact cwStick_not_admitsTopologicalGroupStructure
    realProjectiveThreeSpace_compl_singleton_isPreconnected

/-- `RP3Stick` is not strongly locally homogeneous. -/
theorem rp3Stick_not_stronglyLocallyHomogeneous :
    ¬StronglyLocallyHomogeneousSpace RP3Stick := by
  have : PreconnectedSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_preconnectedSpace
  have : Nontrivial RealProjectiveThreeSpace := realProjectiveThreeSpace_nontrivial
  have : HomogeneousSpace RealProjectiveThreeSpace := realProjectiveThreeSpace_homogeneous
  exact cwStick_not_stronglyLocallyHomogeneous
    realProjectiveThreeSpace_compl_singleton_isPreconnected

/-- `RP3Stick` is not rigid. -/
theorem rp3Stick_not_rigid : ¬RigidSpace RP3Stick := cwStick_not_rigid

/-- `RP3Stick` has finitely many homeomorphism orbits (4 orbits). -/
theorem rp3Stick_finitelyManyOrbits : FinitelyManyOrbitsSpace RP3Stick := by
  have : Nontrivial RealProjectiveThreeSpace := realProjectiveThreeSpace_nontrivial
  have : StronglyLocallyHomogeneousSpace RealProjectiveThreeSpace :=
    realProjectiveThreeSpace_stronglyLocallyHomogeneous
  exact cwStick_finitelyManyOrbits realProjectiveThreeSpace_compl_singleton_isPreconnected

end RP3StickLandmarks

/-- The empty space is trivially a CW-complex with no cells. -/
theorem empty_cwComplexSpace : CWComplexSpace Empty := by
  refine ⟨inferInstance, ⟨{
    cell := fun _ ↦ Empty
    map := fun _ i ↦ i.elim
    source_eq := fun _ i ↦ i.elim
    continuousOn := fun _ i ↦ i.elim
    continuousOn_symm := fun _ i ↦ i.elim
    pairwiseDisjoint' := fun ⟨_, i⟩ _ ↦ i.elim
    mapsTo' := fun _ i ↦ i.elim
    closed' := fun _ _ _ ↦ isClosed_discrete _
    union' := by ext x; exact x.elim
  }⟩⟩

end TopologyByExample
