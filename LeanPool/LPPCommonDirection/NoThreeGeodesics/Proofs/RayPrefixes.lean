/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.EastFirstExtensionSelector
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LatticeDisplacement
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.UpRightRay
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.CalibratedRayPrefixes
import Mathlib.Tactic

/-!
# Finite prefixes and selected geodesic extensions

A finite path records the vertices and displacement of each prefix of a geodesic ray. Its
east-first extension preserves that prefix and belongs to the countable family of Lemma 6.2 of
*Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- The displacement of a ray prefix from its root to its `n`th vertex, a routine detail for the
construction before `eq:family`. -/
def rayPrefixDisplacement (π : ℕ → Lattice) (n : ℕ) : ℕ × ℕ :=
  natDisplacement (π 0) (π n)

/-- Every ray-prefix displacement contains exactly `n` up-right steps, a routine detail for the
construction before `eq:family`. -/
theorem rayPrefix_length (π : ℕ → Lattice) (hRay : IsUpRightRay π) (n : ℕ) :
    (rayPrefixDisplacement π n).1 + (rayPrefixDisplacement π n).2 = n := by
  obtain ⟨d, p, hLength, hTrace⟩ :=
    LPP.GeodesicGeometry.exists_upRightRay_segment_path π hRay 0 n
  have hTerminalTrace : p.vertex (Fin.last (d.1 + d.2)) = π n := by
    simpa only [Fin.val_last, Nat.zero_add, hLength] using
      hTrace (Fin.last (d.1 + d.2))
  -- The path endpoint and terminal trace identify the displacement uniquely.
  have hEndpoint : π 0 + ((d.1 : ℤ), (d.2 : ℤ)) = π n := by
    calc
      π 0 + ((d.1 : ℤ), (d.2 : ℤ)) = p.vertex (Fin.last (d.1 + d.2)) :=
        p.finish.symm
      _ = π n := hTerminalTrace
  have hOrdered : π 0 ≤ π n := hRay.monotone (Nat.zero_le n)
  have hDisplacement : d = natDisplacement (π 0) (π n) :=
    natDisplacement_unique (π 0) (π n) d hEndpoint hOrdered
  change (natDisplacement (π 0) (π n)).1 +
      (natDisplacement (π 0) (π n)).2 = n
  rw [← hDisplacement]
  exact hLength

/-- The ray prefix keeps the actual vertices `π 0, …, π n`, a routine detail for the construction
before `eq:family`. -/
def rayPrefix {u : Lattice} (π : ℕ → Lattice) (hStart : π 0 = u)
    (hRay : IsUpRightRay π) (n : ℕ) : Path u (rayPrefixDisplacement π n) where
  vertex k := π k.val
  start := hStart
  finish := by
    have hOrdered : π 0 ≤ π n := hRay.monotone (Nat.zero_le n)
    have hEndpoint := add_cast_natDisplacement (π 0) (π n) hOrdered
    calc
      π ((rayPrefixDisplacement π n).1 + (rayPrefixDisplacement π n).2) = π n := by
        rw [rayPrefix_length π hRay n]
      _ = π 0 + (((rayPrefixDisplacement π n).1 : ℤ),
          ((rayPrefixDisplacement π n).2 : ℤ)) := hEndpoint.symm
      _ = u + (((rayPrefixDisplacement π n).1 : ℤ),
          ((rayPrefixDisplacement π n).2 : ℤ)) := by rw [hStart]
  step := by
    intro k
    simpa only [Fin.val_succ, Fin.val_castSucc] using hRay k.val

/-- Each vertex in the finite path is the corresponding ray vertex, a routine detail for the
construction before `eq:family`. -/
theorem rayPrefix_trace {u : Lattice} (π : ℕ → Lattice) (hStart : π 0 = u)
    (hRay : IsUpRightRay π) (n : ℕ)
    (k : Fin ((rayPrefixDisplacement π n).1 + (rayPrefixDisplacement π n).2 + 1)) :
    (rayPrefix π hStart hRay n).vertex k = π k.val := rfl

/-- The final vertex of the actual ray prefix is `π n`, a routine detail for the construction
before `eq:family`. -/
theorem rayPrefix_terminal_vertex {u : Lattice} (π : ℕ → Lattice)
    (hStart : π 0 = u) (hRay : IsUpRightRay π) (n : ℕ) :
    (rayPrefix π hStart hRay n).vertex
      (Fin.last ((rayPrefixDisplacement π n).1 + (rayPrefixDisplacement π n).2)) = π n := by
  rw [rayPrefix_trace]
  rw [rayPrefix_length π hRay n]
  rfl

/-- The actual ray prefix is extendable by the same ordinary ray, a routine detail for the
construction before `eq:family`. -/
theorem rayPrefix_extendable {ω : WeightEnvironment} {u : Lattice}
    (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u]) (n : ℕ) :
    IsExtendablePrefix ω (rayPrefix π hπ.1 hπ.2.1 n) := by
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
  exact ⟨π, hπ, fun k => (rayPrefix_trace π hπ.1 hπ.2.1 n k).symm⟩

/-- The selected extension applies the east-first rule to the ray prefix, a routine detail for the
construction before `eq:family`. -/
noncomputable def selectedPrefixExtension {ω : WeightEnvironment} {u : Lattice}
    (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u]) (n : ℕ) : ℕ → Lattice :=
  eastFirstExtension (rayPrefix π hπ.1 hπ.2.1 n)
    ⟨ω, rayPrefix_extendable π hπ n⟩

/-- The selected prefix extension belongs to the paper's countable family, a routine detail for
the construction before `eq:family`. -/
theorem selectedPrefixExtension_mem {ω : WeightEnvironment} {u : Lattice}
    (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u]) (n : ℕ) :
    selectedPrefixExtension π hπ n ∈ selectedGeodesicFamily ω := by
  exact ⟨u, rayPrefixDisplacement π n, rayPrefix π hπ.1 hπ.2.1 n,
    rayPrefix_extendable π hπ n, rfl⟩

/-- The east-first extension preserves every vertex of the given ray prefix, a routine detail for
the construction before `eq:family`. -/
theorem selectedPrefixExtension_eq_on_prefix {ω : WeightEnvironment} {u : Lattice}
    (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u]) (n : ℕ) :
    ∀ k ≤ n, selectedPrefixExtension π hπ n k = π k := by
  let σ := rayPrefix π hπ.1 hπ.2.1 n
  let env : ExtendableEnvironment σ := ⟨ω, rayPrefix_extendable π hπ n⟩
  have hPrefix := (Proof.eastFirstExtension_spec σ).2.2.1 env
  intro k hk
  have hkFin : k < (rayPrefixDisplacement π n).1 +
      (rayPrefixDisplacement π n).2 + 1 := by
    rw [rayPrefix_length π hπ.2.1 n]
    exact Nat.lt_succ_of_le hk
  change eastFirstExtension σ env k = π k
  calc
    eastFirstExtension σ env k = σ.vertex ⟨k, hkFin⟩ := hPrefix.2 ⟨k, hkFin⟩
    _ = π k := rayPrefix_trace π hπ.1 hπ.2.1 n ⟨k, hkFin⟩

end LPP.NoThreeGeodesics
