/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicMinimalDescent
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.SimpleRing.DivisionRing

/-! # Cubic Basis Descent -/

@[expose] public section

namespace U1.Chi.Descent
open Finset Module
variable {ι J F K : Type*} [Field F] [Field K] [Algebra F K]
noncomputable section

/-- A Frobenius-basis row after applying the root embedding to its coordinate. -/
def rootRow (B : Basis J F K) (root : F →+* K) (w : ι → K) (j : J) (i : ι) : K :=
  root (B.coord j (w i))

/-- A finite sum vanishes iff every rooted basis row vanishes, on that same set. -/
theorem rooted_rows_detect (B : Basis J F K) (root : F →+* K) (w : ι → K) (s : Finset ι) :
    ((∑ i ∈ s, w i) = 0) ↔ ∀ j, (∑ i ∈ s, rootRow B root w j i) = 0 :=
  by
  constructor
  · intro hs j
    simpa only [map_sum, map_zero, rootRow] using congrArg (fun x => root (B.coord j x)) hs
  · intro h
    apply B.repr.injective
    ext j
    have h' := h j
    change (∑ i ∈ s, root (B.coord j (w i))) = 0 at h'
    rw [← map_sum, ← map_sum, ← map_zero root] at h'
    have hc := root.injective h'
    simpa only [Basis.coord_apply, map_zero, Finsupp.zero_apply] using hc

/-- In a square-times-residue decomposition each derived row is a high root times
a coefficient depending only on its low residue, not on the large exponents. -/
theorem rootRow_factor (B : Basis J F K) (root : F →+* K) (lo : ι → K) (hi : ι → F) (j : J)
    (i : ι) :
    rootRow B root (fun i => hi i • lo i) j i = root (hi i) * root (B.coord j (lo i)) := by
  simp [rootRow, smul_eq_mul]

/-- Finite fixed coefficient alphabet for a finite collection of low residues.
The basis need not be finite. All off-support coordinates contribute zero. -/
def rowAlphabet (B : Basis J F K) (root : F →+* K) (q : Finset K) : Finset K := by
  classical
    exact insert 0 (q.biUnion fun v => (B.repr v).support.image (fun j => root (B.coord j v)))

theorem root_coord_mem_alphabet (B : Basis J F K) (root : F →+* K) {q : Finset K} {v : K}
    (hv : v ∈ q) (j : J) : root (B.coord j v) ∈ rowAlphabet B root q := by
  classical
  by_cases hs : j ∈ (B.repr v).support
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨j, hs, rfl⟩⟩)
  · have e := Finsupp.notMem_support_iff.mp hs
    simp [rowAlphabet, Basis.coord_apply, e]

/-- Rank at least two: using a basis containing two distinct realized low residues,
each proper cut of a minimal relation crosses a strictly shorter minimal relation
of a rooted coordinate row. This is on the original sites, not on repeated tuples. -/
theorem basis_rank_two_descent (B : Basis J F K) (root : F →+* K) (lo : ι → K) (hi : ι → F)
    {s t : Finset ι} (hm : MinimalBlock (fun i => hi i • lo i) s) (ht : t ⊂ s)
    (htn : t.Nonempty) {p q : J} (hpq : p ≠ q) (hp : ∃ i ∈ s, lo i = B p)
    (hq : ∃ i ∈ s, lo i = B q) :
    ∃ j,
      ∃ u ⊂ s,
        MinimalBlock (rootRow B root (fun i => hi i • lo i) j) u ∧
          (∃ i ∈ u, i ∈ t) ∧ (∃ i ∈ u, i ∉ t) :=
  by
  classical
  let w : ι → K := fun i => hi i • lo i
  obtain ⟨j, u, hus, hmu, hin, hout⟩ :=
    rows_cross w (rootRow B root w) hm ht htn ((rooted_rows_detect B root w s).mp hm.2.1)
      ((rooted_rows_detect B root w t).mpr)
  have pivot : ∃ i ∈ s, rootRow B root w j i = 0 :=
    by
    by_cases hj : p = j
    · obtain ⟨i, his, hi'⟩ := hq
      refine ⟨i, his, ?_⟩
      have hqj : q ≠ j := hj ▸ hpq.symm
      simp [w, rootRow_factor, hi', Basis.coord_apply, hqj]
    · obtain ⟨i, his, hi'⟩ := hp
      exact ⟨i, his, by simp [w, rootRow_factor, hi', Basis.coord_apply, hj]⟩
  exact ⟨j, u, crossing_block_smaller _ hmu hus hin hout pivot, hmu, hin, hout⟩


/-- The finite catalog may choose its basis using just the two independent observed
residues. The remaining high-scale coordinates cannot affect the basis choice. -/
theorem independent_pair_descent {lo : ι → K} {hi : ι → F} (root : F →+* K) {s t : Finset ι}
    (hm : MinimalBlock (fun i => hi i • lo i) s) (ht : t ⊂ s) (htn : t.Nonempty) {x y : K}
    (hxy : x ≠ y) (ind : LinearIndepOn F id ({ x, y } : Set K)) (hx : ∃ i ∈ s, lo i = x)
    (hy : ∃ i ∈ s, lo i = y) :
    let B := Basis.extend ind
    ∃ j,
      ∃ u ⊂ s,
        MinimalBlock (rootRow B root (fun i => hi i • lo i) j) u ∧
          (∃ i ∈ u, i ∈ t) ∧ (∃ i ∈ u, i ∉ t) :=
  by
  classical
  let B := Basis.extend ind
  let p : ind.extend (Set.subset_univ _) := ⟨x, Basis.subset_extend ind (by simp)⟩
  let q : ind.extend (Set.subset_univ _) := ⟨y, Basis.subset_extend ind (by simp)⟩
  refine
    basis_rank_two_descent B root lo hi hm ht htn (p := p) (q := q)
      (fun e => hxy (congrArg Subtype.val e)) ?_ ?_
  · simpa only [B, Basis.extend_apply_self] using hx
  · simpa only [B, Basis.extend_apply_self] using hy

end
end U1.Chi.Descent
