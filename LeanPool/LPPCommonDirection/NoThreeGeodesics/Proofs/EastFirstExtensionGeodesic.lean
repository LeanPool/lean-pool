/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.EastFirstExtension

/-!
# Geodesicity of the east-first extension

Each finite segment of the selected ray agrees with a segment of a geodesic extending the same
finite prefix. The selected ray is therefore a semi-infinite geodesic with the prescribed
prefix. This supports Lemma 6.2(a) of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

-- An extendable finite greedy trace supplies a geodesic matching any finite window.
private theorem exists_matching_geodesic {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (ω : ExtendableEnvironment σ) (r : ℕ) :
    ∃ π : ℕ → Lattice, π ∈ 𝒢[ω.val,u] ∧
      ∀ k ≤ r, π k = eastFirstExtension σ ω k := by
  let p : ExtensionPath u := (greedyPathStep ω.val)^[r] ⟨d, σ⟩
  have hp : IsExtendablePrefix ω.val p.2 :=
    greedyPathIter_extendable ω.val ⟨d, σ⟩ ω.property r
  obtain ⟨π, hπ, hprefix⟩ := hp
  refine ⟨π, hπ, ?_⟩
  intro k hk
  have hlen : p.1.1 + p.1.2 + 1 = d.1 + d.2 + 1 + r := by
    have h := greedyPathIter_trace_length ω.val (⟨d, σ⟩ : ExtensionPath u) r
    simpa only [List.length_ofFn, p] using h
  have hk' : k < d.1 + d.2 + 1 + r := by omega
  calc
    π k = p.2.vertex ⟨k, by omega⟩ := hprefix ⟨k, by omega⟩
    _ = eastFirstExtension σ ω k := (eastFirstExtension_trace σ ω r k hk').symm

-- Each finite segment is inherited from a geodesic with the same finite trace.
/-- The east-first selection is an ordinary geodesic and preserves its prefix, Lemma 6.2(a). -/
theorem eastFirstExtension_geodesic {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (ω : ExtendableEnvironment σ) :
    eastFirstExtension σ ω ∈ 𝒢[ω.val,u] ∧ IsPrefix σ (eastFirstExtension σ ω) := by
  constructor
  · change GeodesicGeometry.IsSemiInfiniteGeodesic ω.val u (eastFirstExtension σ ω)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨π, hπ, hmatch⟩ := exists_matching_geodesic σ ω 0
      exact (hmatch 0 le_rfl).symm.trans hπ.1
    · intro n
      obtain ⟨π, hπ, hmatch⟩ := exists_matching_geodesic σ ω (n + 1)
      have hstep := hπ.2.1 n
      rw [hmatch n (by omega), hmatch (n + 1) le_rfl] at hstep
      exact hstep
    · intro m N hN
      obtain ⟨π, hπ, hmatch⟩ := exists_matching_geodesic σ ω (m + N)
      obtain ⟨e, p, he, htrace, hweight⟩ := hπ.2.2 m N hN
      have hstart : π m = eastFirstExtension σ ω m := hmatch m (by omega)
      let q : Path (eastFirstExtension σ ω m) e :=
        { vertex := p.vertex
          start := by simpa only [hstart] using p.start
          finish := by simpa only [hstart] using p.finish
          step := p.step }
      have hvertex (i : Fin (e.1 + e.2 + 1)) : q.vertex i = p.vertex i := rfl
      refine ⟨e, q, he, ?_, ?_⟩
      · intro i
        calc
          q.vertex i = p.vertex i := hvertex i
          _ = π (m + i.val) := htrace i
          _ = eastFirstExtension σ ω (m + i.val) := hmatch _ (by have hi := i.isLt; omega)
      · calc
          pathWeight ω.val q = pathWeight ω.val p := by
            unfold pathWeight
            apply Finset.sum_congr rfl
            intro i _
            exact congrArg ω.val (hvertex i.castSucc)
          _ = lastPassage ω.val (π m) e := hweight
          _ = lastPassage ω.val (eastFirstExtension σ ω m) e := by rw [hstart]
  · intro k
    simp only [eastFirstExtension, k.isLt, ↓reduceDIte]

end LPP.NoThreeGeodesics
