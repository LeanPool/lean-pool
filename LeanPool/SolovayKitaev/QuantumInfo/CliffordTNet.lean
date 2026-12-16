/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.SolovayKitaev.QuantumInfo.CliffordTDensity
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# SU(2) is compact, so the Clifford+T words contain a finite `ε`-net

Solovay–Kitaev's base case needs a **finite** set of words within `ε₀` of every target.
`CliffordTDensity.lean` gives density (`det_one_mem_cliffordTLim`), and density alone gives *one
word per target* — a set with no finiteness and no bound. Compactness is what upgrades it, and
that is all this file does.

## What is proved

* `IsCompact.exists_finite_net` — the general statement, in any metric space: **a compact set
  inside the closure of `D` is covered by finitely many `ε`-balls centred in `D`**. Density plus
  compactness gives a finite net; neither alone does;
* `isClosed_unitaryGroup` — the unitary group of any finite index type is closed, as the preimage
  of `{1}` under `U ↦ U⋆U`. Mathlib has `IsCompact.matrix` for entrywise-compact sets but not
  this statement about the unitary group;
* `isCompact_specialUnitaryGroup` — **the special unitary `2 × 2` matrices are compact**:
  the unitary and determinant conditions are closed, and every unitary has operator norm `1`;
* `exists_finite_cliffordT_net` — **the base case**: for every `ε > 0` there is a `Finset` of
  genuine Clifford+T *words* such that every determinant-one unitary is within `ε` of one of them.

## Scope

**Existence, not construction.** The net comes from `elim_finite_subcover`, so nothing here
bounds its cardinality or the length of its words. That is not a gap to be filled later by the
same argument: it is *why* Solovay–Kitaev needs a recursion on top of the net
(`SolovayKitaevStep.lean`), and why the net is the `O(1)` base of the algorithm rather than the
algorithm.

**`ε₀` is not calibrated.** This file produces a net for *every* `ε`. The choice is made in
`SolovayKitaevCount.lean`, which takes the base accuracy `e` with `√e ≤ 1/33` and below the radius
that forces a determinant near `1`.

**Method.** The proof does not use the `su2` parametrisation (SU(2) as the continuous image of
the unit sphere in `ℝ⁴`). Closed and bounded in a finite-dimensional space is shorter, so that is
what is used; the sphere picture appears nowhere below.

**Modulo phase is not addressed.** The net is for `det = 1`. The phase quotient of
`exists_phase_mem_cliffordTLim` is not used.

*Provenance:* adapted from the standalone Solovay–Kitaev release. The earlier
csd-lean4 source at commit `30850da3` is `CsdLean4/Mathlib/QuantumInfo/CliffordTNet.lean`.

References: C. Dawson, M. Nielsen, *The Solovay-Kitaev algorithm*, Quantum Inf. Comput. 6 (2006) 81,
§3 (the `ε₀`-net as the base case); M. Nielsen, I. Chuang, *Quantum Computation and Quantum
Information*, Appendix 3; `CliffordTDensity.lean`, `GroupCommutator.lean`.
-/

@[expose] public section

open Matrix Metric Set

open scoped Matrix.Norms.L2Operator

/-! ### Density plus compactness gives a finite net -/

/-- **A compact set inside the closure of `D` has a finite `ε`-net drawn from `D`.** Density on
its own gives one point of `D` per target. Compactness makes finitely many of them enough. -/
theorem IsCompact.exists_finite_net {X : Type*} [MetricSpace X] {K D : Set X} (hK : IsCompact K)
    (hKD : K ⊆ closure D) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, (↑F : Set X) ⊆ D ∧ ∀ x ∈ K, ∃ y ∈ F, dist x y < ε := by
  have hcover : K ⊆ ⋃ y ∈ D, ball y ε := by
    intro x hx
    obtain ⟨y, hyD, hdist⟩ := Metric.mem_closure_iff.1 (hKD hx) ε hε
    exact mem_biUnion hyD (by rwa [mem_ball])
  obtain ⟨b, hbD, hbfin, hbcover⟩ :=
    hK.elim_finite_subcover_image (fun _ _ => isOpen_ball) hcover
  refine ⟨hbfin.toFinset, ?_, ?_⟩
  · intro y hy
    exact hbD (hbfin.mem_toFinset.1 hy)
  · intro x hx
    obtain ⟨y, hyb, hxy⟩ := Set.mem_iUnion₂.1 (hbcover hx)
    exact ⟨y, hbfin.mem_toFinset.2 hyb, mem_ball.1 hxy⟩

namespace SolovayKitaev.SU2

/-! ### The unitary group is closed -/

/-- **The unitary group is closed**, as the preimage of `{1}` under `U ↦ U U⋆`. -/
theorem isClosed_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] :
    IsClosed (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have hset : (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ))
      = (fun U : Matrix n n ℂ => U * star U) ⁻¹' {1} := by
    ext U
    simp [Matrix.mem_unitaryGroup_iff]
  rw [hset]
  exact isClosed_singleton.preimage (continuous_id.mul continuous_star)

/-! ### SU(2) is compact -/

/-- Determinant one is a closed condition on the unitary group. -/
theorem isClosed_specialUnitaryGroup :
    IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hset : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))
        ∩ (fun U : Matrix (Fin 2) (Fin 2) ℂ => U.det) ⁻¹' {1} := rfl
  rw [hset]
  exact isClosed_unitaryGroup.inter (isClosed_singleton.preimage continuous_id.matrix_det)

/-- A unitary has operator norm `1`, so the target set sits in the closed unit ball. -/
theorem specialUnitaryGroup_subset_closedBall :
    (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆ closedBall 0 1 := by
  intro U hU
  rw [mem_closedBall_zero_iff,
    _root_.CStarRing.norm_of_mem_unitary (Matrix.mem_specialUnitaryGroup_iff.1 hU).1]

/-- **The special unitary `2 × 2` matrices are compact**: closed, and bounded because a unitary
has operator norm `1`. -/
theorem isCompact_specialUnitaryGroup :
    IsCompact (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
  (isCompact_closedBall (0 : Matrix (Fin 2) (Fin 2) ℂ) 1).of_isClosed_subset
    isClosed_specialUnitaryGroup specialUnitaryGroup_subset_closedBall

/-! ### The base case -/

/-- The density of `CliffordTDensity.lean`, as an inclusion of sets. -/
theorem specialUnitaryGroup_subset_closure_cliffordT :
    (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆
      closure (cliffordT : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro U hU
  obtain ⟨hunitary, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hU
  exact det_one_mem_cliffordTLim hunitary hdet

/-- **The base case of Solovay–Kitaev.** For every `ε > 0` there are **finitely many** genuine
Clifford+T words such that every determinant-one unitary is within `ε` of one of them.

Density gives one word per target; compactness of the target set turns that into a finite
list. Existence only — the net's size and its words' lengths are not bounded here, which is
exactly why the recursion is needed on top of it. -/
theorem exists_finite_cliffordT_net {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ A ∈ F, A ∈ cliffordT) ∧
      ∀ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ A ∈ F, dist U A < ε := by
  obtain ⟨F, hFsub, hFnet⟩ :=
    isCompact_specialUnitaryGroup.exists_finite_net specialUnitaryGroup_subset_closure_cliffordT hε
  exact ⟨F, fun A hA => hFsub hA, hFnet⟩

end SolovayKitaev.SU2

end
