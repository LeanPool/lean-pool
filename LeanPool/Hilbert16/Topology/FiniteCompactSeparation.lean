/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.MetricSpace.Thickening

/-!
# A common thickening radius for finitely many compact sets

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5.
DAG node: `G11B_FiniteCompactSeparation`.

This elementary auxiliary statement expands the neighborhood separation omitted in the
source's first-return construction. It applies to compact contour pieces with prescribed
open domains and closed obstacles. Only pairs marked by the relation must be separated;
adjacent pieces may overlap. All sets use Mathlib's definitions.
-/

@[expose] public section

namespace Metric

/-- A finite family of compact sets admits a common positive thickening radius respecting
open domains, closed obstacles, and the separation requirements of an arbitrary relation.

Source: §2.4, lines 269–280 of `Hilbert16_PowerLowerBound_Proof.tex`, with the omitted
first-return neighborhood geometry expanded in `coord/PROOF_ROUTE.md`, Section 2, items 4–5.
DAG node: `G11B_FiniteCompactSeparation`. The compact/closed separation input is Mathlib's
`Disjoint.exists_cthickenings` (`M_G11B_CompactClosedThickenings`).

Proof: For every ordered pair `(i,j)` with `R i j`, compactness makes `K j` closed.
Apply `Disjoint.exists_cthickenings` to `hR i j` and obtain a positive radius `a_ij`
at which the closed thickenings of `K i` and `K j` are disjoint. For each `i`, apply
the same theorem to `K i` and `F i`, obtaining a positive radius `b_i`. Apply it once
more to `K i` and the closed complement of `O i`, using `hKO i` for disjointness,
obtaining a positive radius `c_i`. Since the closed thickening of a set contains the
set, the last separation implies `cthickening c_i (K i) ⊆ O i`.

The collection consisting of `1`, all `a_ij` for related pairs, and all `b_i,c_i` is
finite and nonempty, and every member is positive. Take `δ` to be half its minimum.
Thus `δ > 0` and `δ` is no greater than any selected radius. For each `i`, set
`W i = thickening δ (K i)`. The lemmas `isOpen_thickening` and
`self_subset_thickening` give openness and `K i ⊆ W i`. By
`closure_thickening_subset_cthickening` and `cthickening_mono`, `closure (W i)` lies
in each closed thickening of `K i` at a selected radius for that index. At radius
`c_i` this gives containment in `O i`; at radius `b_i` it gives disjointness from
`F i`, which lies in its own closed thickening. At radius `a_ij`, the closure
inclusions for both indices give the required pairwise disjointness by monotonicity.

The default radius `1` handles the empty index type. Empty compact sets have empty
thickenings. Neither symmetry nor irreflexivity of `R` is assumed: if `R i i`, the
premise forces `K i` to be empty. Pairs outside `R` may intersect. The statement uses
closures throughout, so ordinary disjoint open neighborhoods alone do not suffice.
-/
theorem exists_finite_compact_separation {X ι : Type*} [MetricSpace X] [Finite ι]
    (K O F : ι → Set X) (R : ι → ι → Prop)
    (hK : ∀ i, IsCompact (K i)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, K i ⊆ O i) (hF : ∀ i, IsClosed (F i))
    (hKF : ∀ i, Disjoint (K i) (F i))
    (hR : ∀ i j, R i j → Disjoint (K i) (K j)) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i, IsOpen (thickening δ (K i)) ∧
        K i ⊆ thickening δ (K i) ∧
        closure (thickening δ (K i)) ⊆ O i ∧
        Disjoint (closure (thickening δ (K i))) (F i)) ∧
      (∀ i j, R i j →
        Disjoint (closure (thickening δ (K i))) (closure (thickening δ (K j)))) := by
  classical
  have hlocal (i : ι) : ∀ᶠ δ in nhds (0 : ℝ),
      cthickening δ (K i) ⊆ O i ∧ Disjoint (cthickening δ (K i)) (F i) := by
    obtain ⟨b, hb, hbsep⟩ := (hKF i).exists_cthickenings (hK i) (hF i)
    obtain ⟨c, hc, hcsep⟩ :=
      (hKO i).disjoint_compl_right.exists_cthickenings (hK i) (hO i).isClosed_compl
    filter_upwards [eventually_le_nhds hb, eventually_le_nhds hc] with δ hδb hδc
    exact ⟨Set.disjoint_compl_right_iff_subset.mp
      (hcsep.mono (cthickening_mono hδc _) (self_subset_cthickening _)),
      hbsep.mono (cthickening_mono hδb _) (self_subset_cthickening _)⟩
  have hpair (i j : ι) : ∀ᶠ δ in nhds (0 : ℝ),
      R i j → Disjoint (cthickening δ (K i)) (cthickening δ (K j)) := by
    by_cases hij : R i j
    · obtain ⟨a, ha, hasep⟩ := (hR i j hij).exists_cthickenings (hK i) (hK j).isClosed
      exact (eventually_le_nhds ha).mono fun δ hδ _ ↦
        hasep.mono (cthickening_mono hδ _) (cthickening_mono hδ _)
    · exact Filter.Eventually.of_forall fun _ h ↦ (hij h).elim
  -- A finite intersection of radius conditions implements the finite-minimum choice.
  have hgood := (Filter.eventually_all.mpr hlocal).and
    (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hpair i))
  have hpositive : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hlocalδ, hpairδ⟩ :=
    (hpositive.and (hgood.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro i
    exact ⟨isOpen_thickening, self_subset_thickening hδ _,
      (closure_thickening_subset_cthickening δ _).trans (hlocalδ i).1,
      (hlocalδ i).2.mono_left (closure_thickening_subset_cthickening δ _)⟩
  · intro i j hij
    exact (hpairδ i j hij).mono
      (closure_thickening_subset_cthickening δ _) (closure_thickening_subset_cthickening δ _)

end Metric
