/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.EastFirstExtensionSelector
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RayPrefixes
import Mathlib.Data.Set.Countable

/-!
# A countable dense family of geodesics

The east-first selected family is countable and contains a geodesic extending each finite prefix
of any geodesic ray. Its members are unchanged by restarting from longer selected prefixes, and
the family commutes with translations as in Lemma 6.2 of *Geodesics with a common direction in
the planar corner growth model*.
-/

@[expose] public section

open Set LPPDifferentiability

namespace LPP.NoThreeGeodesics

private def selectedFamilyFiber (ω : WeightEnvironment) (u : Lattice) (d : ℕ × ℕ) :
    Set (ℕ → Lattice) :=
  {π | ∃ (σ : Path u d) (hσ : IsExtendablePrefix ω σ),
    π = eastFirstExtension σ ⟨ω, hσ⟩}

-- Only finitely many finite paths have a fixed displacement.
private theorem selectedFamilyFiber_countable (ω : WeightEnvironment)
    (u : Lattice) (d : ℕ × ℕ) : (selectedFamilyFiber ω u d).Countable := by
  classical
  let f : {σ : Path u d // IsExtendablePrefix ω σ} → ℕ → Lattice :=
    fun σ => eastFirstExtension σ.val ⟨ω, σ.property⟩
  have hRange : (Set.range f).Countable := Set.countable_range f
  apply hRange.mono
  intro π hπ
  rcases hπ with ⟨σ, hσ, rfl⟩
  exact ⟨⟨σ, hσ⟩, rfl⟩


/-- The family `𝒞(ω)` is countable, as stated in `eq:family`. -/
theorem selectedGeodesicFamily_countable (ω : WeightEnvironment) :
    (selectedGeodesicFamily ω).Countable := by
  classical
  have hRepresentation : selectedGeodesicFamily ω =
      ⋃ u : Lattice, ⋃ d : ℕ × ℕ, selectedFamilyFiber ω u d := by
    ext π
    simp only [selectedGeodesicFamily, selectedFamilyFiber, Set.mem_ofPred_eq,
      Set.mem_iUnion]
  rw [hRepresentation]
  exact Set.countable_iUnion fun u =>
    Set.countable_iUnion fun d => selectedFamilyFiber_countable ω u d


/--
Every ordinary geodesic has selected family members matching each finite prefix, the density
assertion in `eq:family`.
-/
theorem exists_selectedGeodesicFamily_prefix (ω : WeightEnvironment)
    {u : Lattice} {π : ℕ → Lattice} (hπ : π ∈ 𝒢[ω,u]) (n : ℕ) :
    ∃ τ ∈ selectedGeodesicFamily ω, ∀ k ≤ n, τ k = π k := by
  -- The east-first extension preserves the original ray prefix.
  refine ⟨selectedPrefixExtension π hπ n,
    selectedPrefixExtension_mem π hπ n, ?_⟩
  exact selectedPrefixExtension_eq_on_prefix π hπ n


/--
Restarting the east-first rule from one of its longer selected prefixes returns the same ray,
a routine consequence of the selection in Lemma 6.2(a).
-/
theorem eastFirstExtension_eq_of_greedyPrefix {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (ω : ExtendableEnvironment σ) (m : ℕ) :
    eastFirstExtension
      (((greedyPathStep ω.val)^[m] (⟨d, σ⟩ : ExtensionPath u)).2)
      ⟨ω.val, greedyPathIter_extendable ω.val (⟨d, σ⟩ : ExtensionPath u) ω.property m⟩ =
    eastFirstExtension σ ω := by
  let q : ExtensionPath u := (greedyPathStep ω.val)^[m] (⟨d, σ⟩ : ExtensionPath u)
  have hq : IsExtendablePrefix ω.val q.2 :=
    greedyPathIter_extendable ω.val (⟨d, σ⟩ : ExtensionPath u) ω.property m
  change eastFirstExtension q.2 ⟨ω.val, hq⟩ = eastFirstExtension σ ω
  funext n
  have hLength : q.1.1 + q.1.2 + 1 = d.1 + d.2 + 1 + m := by
    have h := greedyPathIter_trace_length ω.val (⟨d, σ⟩ : ExtensionPath u) m
    simpa only [List.length_ofFn, q] using h
  by_cases hn : n < q.1.1 + q.1.2 + 1
  · have hBound : n < d.1 + d.2 + 1 + m := by omega
    have hSelected := eastFirstExtension_trace σ ω m n hBound
    have hRestart : eastFirstExtension q.2 ⟨ω.val, hq⟩ n = q.2.vertex ⟨n, hn⟩ := by
      simp only [eastFirstExtension, hn, ↓reduceDIte]
    have hSameVertex : q.2.vertex ⟨n, hn⟩ = eastFirstExtension σ ω n := by
      simpa only [q] using hSelected.symm
    exact hRestart.trans hSameVertex
  · have hnBase : ¬ n < d.1 + d.2 + 1 := by rw [hLength] at hn; omega
    have hRestart := eastFirstExtension_after_prefix q.2 ⟨ω.val, hq⟩ n hn
    have hOriginal := eastFirstExtension_after_prefix σ ω n hnBase
    have hqdef : q = (greedyPathStep ω.val)^[m] (⟨d, σ⟩ : ExtensionPath u) := rfl
    have hqsum : q.1.1 + q.1.2 = d.1 + d.2 + m := by omega
    have hIterations :
        (greedyPathStep ω.val)^[n - (d.1 + d.2)] ⟨d, σ⟩ =
          (greedyPathStep ω.val)^[n - (q.1.1 + q.1.2)] q := by
      rw [hqdef, ← Function.iterate_add_apply]
      congr 1
      rw [hqsum]
      omega
    calc
      eastFirstExtension q.2 ⟨ω.val, hq⟩ n =
          (((greedyPathStep ω.val)^[n - (q.1.1 + q.1.2)] q).2).vertex
            (Fin.last (((greedyPathStep ω.val)^[n - (q.1.1 + q.1.2)] q).1.1 +
              ((greedyPathStep ω.val)^[n - (q.1.1 + q.1.2)] q).1.2)) := hRestart
      _ = (((greedyPathStep ω.val)^[n - (d.1 + d.2)] ⟨d, σ⟩).2).vertex
            (Fin.last (((greedyPathStep ω.val)^[n - (d.1 + d.2)] ⟨d, σ⟩).1.1 +
              ((greedyPathStep ω.val)^[n - (d.1 + d.2)] ⟨d, σ⟩).1.2)) := by
        rw [hIterations]
      _ = eastFirstExtension σ ω n := hOriginal.symm

-- Covariance transports each finite-prefix witness to the translated environment.
private theorem selectedGeodesicFamily_shift_mem (ω : WeightEnvironment) (z : Lattice)
    {τ : ℕ → Lattice} (hτ : τ ∈ selectedGeodesicFamily (shiftEnvironment z ω)) :
    (fun n => z + τ n) ∈ selectedGeodesicFamily ω := by
  classical
  rcases hτ with ⟨u, d, σ, hσ, rfl⟩
  have hCov := (Proof.eastFirstExtension_spec σ).2.2.2 z
  have hTranslated : IsExtendablePrefix ω (σ.translate z) := (hCov.1 ω).mpr hσ
  refine ⟨z + u, d, σ.translate z, hTranslated, ?_⟩
  funext n
  exact (hCov.2 ω hTranslated hσ n).symm

/--
Membership in the selected family commutes with environment shifts and path translation, Lemma
6.2(c) and `eq:family`.
-/
theorem selectedGeodesicFamily_shift_iff (ω : WeightEnvironment) (z : Lattice)
    (π : ℕ → Lattice) :
    π ∈ selectedGeodesicFamily (shiftEnvironment z ω) ↔
      (fun n => z + π n) ∈ selectedGeodesicFamily ω := by
  classical
  constructor
  · exact selectedGeodesicFamily_shift_mem ω z
  · intro hπ
    have hEnv : shiftEnvironment (-z) (shiftEnvironment z ω) = ω := by
      funext x
      change ω (z + (-z + x)) = ω x
      simp only [add_neg_cancel_left]
    have hInput : (fun n => z + π n) ∈
        selectedGeodesicFamily (shiftEnvironment (-z) (shiftEnvironment z ω)) := by
      rw [hEnv]
      exact hπ
    have hBack := selectedGeodesicFamily_shift_mem (shiftEnvironment z ω) (-z) hInput
    simpa [add_assoc] using hBack

end LPP.NoThreeGeodesics
