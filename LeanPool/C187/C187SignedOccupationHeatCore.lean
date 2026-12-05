/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteBasis
public import LeanPool.C187.C187HermiteTensorModes
public import LeanPool.C187.C187PhysicalOccupationSpectrum
public import LeanPool.C187.C187SignedOccupationWavefunction
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Tactic.Positivity

/-! Signed occupation sums are total for bounded-operator comparison on the physical sector. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

local notation "H" => ConfigurationL2 N M
local notation "I" => Fin (N + M) → C187.Occupation.Orbital

/-- Complete one-coordinate families generate the full separate antisymmetric
sector after taking the finite signed sums. -/
theorem signedOccupationSpan_topologicalClosure {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (ht : ∀ j (u : Lp ℝ 2 (volume : Measure ℝ)),
      (∀ k, ⟪u, (hf j k).toLp (f j k)⟫_ℝ = 0) → u = 0) :
    Submodule.topologicalClosure
      (Submodule.span ℝ (Set.range (signedOccupationSum (N := N) (M := M) hc hf))) =
      antisymmetricConfigurationSubmodule N M := by
  let mode : I → H := signedOccupationSum hc hf
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range mode)
  let K := U.topologicalClosure
  let S := antisymmetricConfigurationSubmodule N M
  change K = S
  have hclosed : IsClosed (S : Set H) := by
    have hset : (S : Set H) = {u : H | ∀ p : SpeciesPermutations N M,
        (fun x ↦ u (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * u x} :=
      Set.ext (fun u => mem_antisymmetricConfigurationSubmodule u)
    rw [hset]
    exact isClosed_antisymmetricSector
  have hU : U ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨a, rfl⟩
    exact (mem_antisymmetricConfigurationSubmodule _).mpr (signedOccupationSum_mem_sector hc hf a))
  have hK : K ≤ S := U.topologicalClosure_minimal hU hclosed
  let : CompleteSpace K := by
    dsimp only [K]
    infer_instance
  refine le_antisymm hK ?_
  intro u hu
  have hproj : K.starProjection u ∈ K := Submodule.starProjection_apply_mem K u
  let v : H := u - K.starProjection u
  have hvs : v ∈ S := S.sub_mem hu (hK hproj)
  have hv : ∀ p : SpeciesPermutations N M,
      (fun x ↦ v (relabel p x)) =ᵐ[volume] fun x ↦ permutationSign p * v x :=
    (mem_antisymmetricConfigurationSubmodule v).mp hvs
  have hcard : (Fintype.card (SpeciesPermutations N M) : ℝ) ≠ 0 := by positivity
  have hv0 : v = 0 := occupationTensor_total_of_total hc hf ht v (by
    intro a
    have ha : mode a ∈ K := U.le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self a))
    have hzero : ⟪v, mode a⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero (K := K) u (mode a) ha
    have hread := inner_signedOccupationSum_of_sector hc hf v hv a
    change ⟪v, mode a⟫_ℝ = _ at hread
    rw [hzero] at hread
    exact (mul_eq_zero.mp hread.symm).resolve_left hcard)
  have heq : u = K.starProjection u := sub_eq_zero.mp hv0
  rwa [heq]

/-- Two bounded operators with the same action on every signed occupation
mode agree throughout the physical sector. -/
theorem boundedOperators_eqOn_sector_of_signedOccupation {f : Fin 2 → ℕ → ℝ → ℝ}
    (hc : ∀ j k, Continuous (f j k)) (hf : ∀ j k, MemLp (f j k) 2 volume)
    (ht : ∀ j (u : Lp ℝ 2 (volume : Measure ℝ)),
      (∀ k, ⟪u, (hf j k).toLp (f j k)⟫_ℝ = 0) → u = 0)
    (A B : H →L[ℝ] H)
    (hMatch : ∀ a : I, A (signedOccupationSum hc hf a) = B (signedOccupationSum hc hf a)) :
    Set.EqOn A B (antisymmetricConfigurationSubmodule N M : Set H) := by
  let mode : I → H := signedOccupationSum hc hf
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range mode)
  let D := A.toLinearMap - B.toLinearMap
  have hker : U ≤ LinearMap.ker D := Submodule.span_le.mpr (by
    rintro _ ⟨a, rfl⟩
    apply LinearMap.mem_ker.mpr
    change A (mode a) - B (mode a) = 0
    exact sub_eq_zero.mpr (hMatch a))
  have hspan : Set.EqOn A B (U : Set H) := by
    intro u hu
    have hz : A u - B u = 0 := LinearMap.mem_ker.mp (hker hu)
    exact sub_eq_zero.mp hz
  have hClosure : U.topologicalClosure = antisymmetricConfigurationSubmodule N M :=
    signedOccupationSpan_topologicalClosure hc hf ht
  have h := hspan.closure A.continuous B.continuous
  change Set.EqOn A B (U.topologicalClosure : Set H) at h
  rwa [hClosure] at h

/-- The complete positive-frequency Hermite families give bounded-operator
identification from the exact signed Hermite eigenactions. -/
theorem boundedOperators_eqOn_sector_of_signedHermite {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) :
    let f := fun j n => normalizedHermiteOrbital (hermiteAxisFrequency ωx ωy j) n
    ∀ (hc : ∀ j n, Continuous (f j n)) (hf : ∀ j n, MemLp (f j n) 2 volume)
      (A B : H →L[ℝ] H),
      (∀ a : I, A (signedOccupationSum hc hf a) = B (signedOccupationSum hc hf a)) →
      Set.EqOn A B (antisymmetricConfigurationSubmodule N M : Set H) := by
  intro f hc hf A B hMatch
  have hfreq (j : Fin 2) : 0 < hermiteAxisFrequency ωx ωy j := by
    unfold hermiteAxisFrequency
    split_ifs <;> assumption
  have hscalar (j : Fin 2) (n : ℕ) :
      (hf j n).toLp (f j n) = normalizedHermiteLp (hermiteAxisFrequency ωx ωy j) (hfreq j) n := by
    apply Lp.ext
    exact (hf j n).coeFn_toLp.trans (normalizedHermiteLp_ae _ (hfreq j) n).symm
  apply boundedOperators_eqOn_sector_of_signedOccupation hc hf ?_ A B hMatch
  intro j u hu
  apply normalizedHermiteLp_orthogonal_eq_zero _ (hfreq j) u
  intro n
  simpa only [hscalar, real_inner_comm u] using hu n

end C187.PassB
