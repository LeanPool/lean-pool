/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-convex-geometry and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Geometry.Polytope.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine General Position and Polytope Approximation

Affine general position for finite configurations in a finite-dimensional real space is dense
under small perturbations. Convex bodies can be approximated by general-position polytopes.

## Main definitions

* `ConvexGeom.InGeneralPosition`: every finite subfamily of size `≤ finrank ℝ E + 1` is affinely
  independent (`AffineIndepOn ℝ v s`).

## Main statements

* `ConvexGeom.InGeneralPosition.injective`, `ConvexGeom.InGeneralPosition.comp_injective`,
  `ConvexGeom.InGeneralPosition.affineEquiv`: injectivity and invariance properties.
* `ConvexGeom.nonempty_interior_convexHull_of_inGeneralPosition`: convex hull of at least
  `finrank ℝ E + 1` points in general position has nonempty interior.
* `ConvexGeom.addHaar_affineSpan_image_eq_zero`, `ConvexGeom.addHaar_affineSpan_finset_eq_zero`:
  the affine span of at most `finrank ℝ E` points has additive Haar measure `0`.
* `ConvexGeom.exists_generalPosition_dist_lt`: density of affine general position.
* `ConvexGeom.exists_generalPosition_polytope_dist_lt`,
  `ConvexGeom.exists_inscribed_generalPosition_polytope_dist_lt`: general-position and inscribed
  full-dimensional polytope approximation.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace ConvexGeom

public section

/-! ### 1. Definition and Basic Invariance -/

section GeneralPositionBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A family `v : ι → E` in a real vector space `E` is in **affine general position** if every
finite subfamily of cardinality at most `finrank ℝ E + 1` is affinely independent over `ℝ`.

This definition is intended for finite-dimensional spaces (where `Module.finrank ℝ E` equals the
vector-space dimension); in dimension `0`, `finrank ℝ E + 1 = 1` and every family satisfies
`InGeneralPosition` (since singletons are affinely independent). -/
@[expose]
def InGeneralPosition {ι : Type*} (v : ι → E) : Prop :=
  ∀ s : Finset ι, s.card ≤ Module.finrank ℝ E + 1 →
    AffineIndepOn ℝ v (s : Set ι)

/-- Equivalent `AffineIndependent` form on subtypes of cardinality `≤ finrank ℝ E + 1`. -/
lemma InGeneralPosition.affineIndependent {ι : Type*} {v : ι → E}
    (hv : InGeneralPosition v) {s : Finset ι} (hs : s.card ≤ Module.finrank ℝ E + 1) :
    AffineIndependent ℝ (fun i : (s : Set ι) => v i) :=
  hv s hs

/-- Pulling back a general-position family along an injective map preserves general position. -/
lemma InGeneralPosition.comp_injective {ι κ : Type*} {v : ι → E}
    (hv : InGeneralPosition v) {f : κ → ι} (hf : Function.Injective f) :
    InGeneralPosition (v ∘ f) := by
  classical
  intro s hs
  have hcard : (s.image f).card ≤ Module.finrank ℝ E + 1 :=
    (Finset.card_image_le).trans hs
  have hind : AffineIndependent ℝ (fun i : ((s.image f : Finset ι) : Set ι) => v i) :=
    hv (s.image f) hcard
  let emb : (s : Set κ) ↪ ((s.image f : Finset ι) : Set ι) :=
    ⟨fun x =>
      ⟨f x.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_coe.mp x.property))⟩,
      fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab))⟩
  exact hind.comp_embedding emb

/-- Any invertible affine transformation preserves general position. -/
lemma InGeneralPosition.affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {ι : Type*} {v : ι → E} (hv : InGeneralPosition v) (e : E ≃ᵃ[ℝ] F) :
    InGeneralPosition (e ∘ v) := by
  intro s hs
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := e.linear.finrank_eq
  rw [← hdim] at hs
  exact (e.affineIndepOn_iff (s := (s : Set ι)) (p := v)).mpr (hv s hs)

/-- In any nontrivial finite-dimensional space (`finrank ℝ E ≥ 1`), points in general position
are pairwise distinct. -/
theorem InGeneralPosition.injective [FiniteDimensional ℝ E] [Nontrivial E]
    {ι : Type*} {v : ι → E} (hv : InGeneralPosition v) :
    Function.Injective v := by
  classical
  intro i j hij
  by_contra hne
  have hcard : ({i, j} : Finset ι).card ≤ Module.finrank ℝ E + 1 := by
    rw [Finset.card_pair hne]
    exact Nat.succ_le_succ Module.finrank_pos
  have hind := hv {i, j} hcard
  have hcoe : (({i, j} : Finset ι) : Set ι) = {i, j} := by simp
  rw [hcoe, affineIndepOn_pair_iff ℝ hne] at hind
  exact hind hij

end GeneralPositionBasic

/-! ### 2. Measure Zero of Low-Dimensional Affine Spans -/

section AffineSpanMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The affine span of at most `finrank ℝ E` points in `E` has additive Haar measure `0`. -/
theorem addHaar_affineSpan_image_eq_zero [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} (v : ι → E) (s : Finset ι) (hs : s.card ≤ Module.finrank ℝ E) :
    μ (affineSpan ℝ (v '' (s : Set ι)) : Set E) = 0 := by
  have henc : ((s : Set ι).encard) ≤ (Module.finrank ℝ E : ENat) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hs
  have hne : affineSpan ℝ (v '' (s : Set ι)) ≠ ⊤ :=
    affineSpan_image_ne_top_of_encard_le_finrank ℝ henc v
  exact Measure.addHaar_affineSubspace μ _ hne

/-- The affine span of a finite set of at most `finrank ℝ E` points has measure `0`. -/
theorem addHaar_affineSpan_finset_eq_zero [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Finset E) (hS : S.card ≤ Module.finrank ℝ E) :
    μ (affineSpan ℝ (S : Set E) : Set E) = 0 := by
  simpa using addHaar_affineSpan_image_eq_zero μ id S hS

end AffineSpanMeasure

/-! ### 3. Density of Affine General Position in ℝᵈ -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: every open ball `ball p ε` contains a point avoiding the affine spans of all
subfamilies of `w` of cardinality at most `finrank ℝ E`. -/
private lemma exists_avoiding_affineSpans {m : ℕ} (w : Fin m → E) (p : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ ball p ε, ∀ t : Finset (Fin m), t.card ≤ Module.finrank ℝ E →
      q ∉ affineSpan ℝ (w '' (t : Set (Fin m))) := by
  classical
  set d := Module.finrank ℝ E
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  let badSets : Finset (Finset (Fin m)) := Finset.univ.powerset.filter (fun t => t.card ≤ d)
  let bad : Set E := ⋃ t ∈ (badSets : Set (Finset (Fin m))),
    (affineSpan ℝ (w '' (t : Set (Fin m))) : Set E)
  have hbad_zero : μ bad = 0 := by
    rw [measure_biUnion_null_iff (Finset.countable_toSet badSets)]
    intro t ht
    exact addHaar_affineSpan_image_eq_zero μ w t (Finset.mem_filter.mp ht).2
  have hball_pos : 0 < μ (ball p ε) :=
    isOpen_ball.measure_pos μ ⟨p, mem_ball_self hε⟩
  have hnot_sub : ¬ (ball p ε ⊆ bad) := fun hsub =>
    hball_pos.ne' (le_antisymm ((measure_mono hsub).trans_eq hbad_zero) zero_le)
  obtain ⟨q, hq_ball, hq_not_bad⟩ := Set.not_subset.mp hnot_sub
  refine ⟨q, hq_ball, fun t ht hmem => hq_not_bad ?_⟩
  exact Set.mem_biUnion (x := t)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ t), ht⟩) hmem

omit [FiniteDimensional ℝ E] in
/-- Helper: appending a point `q` outside every affine span of at most `finrank ℝ E` points of `w`
preserves affine general position. -/
private lemma inGeneralPosition_snoc_of_notMem_affineSpan {m : ℕ} {w : Fin m → E}
    (hw : InGeneralPosition w) {q : E}
    (hq : ∀ t : Finset (Fin m), t.card ≤ Module.finrank ℝ E →
      q ∉ affineSpan ℝ (w '' (t : Set (Fin m)))) :
    InGeneralPosition (Fin.snoc (α := fun _ => E) w q) := by
  classical
  set d := Module.finrank ℝ E
  let w' : Fin (m + 1) → E := Fin.snoc (α := fun _ => E) w q
  have hpull : ∀ s' : Finset (Fin (m + 1)), Fin.last m ∉ s' →
      let t := s'.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
      t.card = s'.card ∧
      (Fin.castSucc : Fin m → Fin (m + 1)) '' (t : Set (Fin m)) = (s' : Set (Fin (m + 1))) := by
    intro s' hlast
    set t := s'.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    have himg : t.image Fin.castSucc = s' := by
      ext i
      simp only [Finset.mem_image, t, Finset.mem_preimage]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hi
        revert hi
        refine Fin.lastCases ?_ (fun j hj => ⟨j, hj, rfl⟩) i
        exact fun h => (hlast h).elim
    refine ⟨?_, ?_⟩
    · rw [← himg, Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
    · rw [← Finset.coe_image, himg]
  have hind_no_last : ∀ s' : Finset (Fin (m + 1)), Fin.last m ∉ s' → s'.card ≤ d + 1 →
      AffineIndepOn ℝ w' (s' : Set (Fin (m + 1))) := by
    intro s' hlast hcard
    set t := s'.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    obtain ⟨ht_card, ht_img⟩ := hpull s' hlast
    have hwt : AffineIndepOn ℝ w (t : Set (Fin m)) := hw t (ht_card.trans_le hcard)
    have hcomp : AffineIndepOn ℝ (w' ∘ Fin.castSucc) (t : Set (Fin m)) := by
      have hfun : (w' ∘ Fin.castSucc : Fin m → E) = w := by
        ext j; exact Fin.snoc_castSucc (α := fun _ => E) q w j
      rwa [hfun]
    rw [← ht_img]
    exact hcomp.image_of_comp
  intro s hs
  by_cases hlast : Fin.last m ∈ s
  · set s' := s.erase (Fin.last m)
    have hlast' : Fin.last m ∉ s' := Finset.notMem_erase (Fin.last m) s
    have hs'_card : s'.card ≤ d := by
      have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one hlast
      omega
    have hind' : AffineIndepOn ℝ w' (s' : Set (Fin (m + 1))) :=
      hind_no_last s' hlast' (Nat.le_succ_of_le hs'_card)
    set t := s'.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    obtain ⟨ht_card, ht_img⟩ := hpull s' hlast'
    have himg_eq : w' '' (s' : Set (Fin (m + 1))) = w '' (t : Set (Fin m)) := by
      rw [← ht_img, ← Set.image_comp]
      congr 1; ext j; exact Fin.snoc_castSucc (α := fun _ => E) q w j
    have hnot_span : w' (Fin.last m) ∉ affineSpan ℝ (w' '' (s' : Set (Fin (m + 1)))) := by
      have hlast_eq : w' (Fin.last m) = q := Fin.snoc_last (α := fun _ => E) q w
      rw [hlast_eq, himg_eq]
      exact hq t (ht_card.trans_le hs'_card)
    have hins : (s : Set (Fin (m + 1))) = insert (Fin.last m) (s' : Set (Fin (m + 1))) := by
      ext i
      simp only [Finset.mem_coe, Set.mem_insert_iff, s', Finset.mem_erase]
      by_cases hi : i = Fin.last m
      · subst hi; simp [hlast]
      · simp [hi]
    rw [hins]
    exact hind'.insert hnot_span
  · exact hind_no_last s hlast hs

/-- **One-point general-position extension:**
given a general-position `m`-tuple `w : Fin m → E`, any center `p : E`, and any `ε > 0`,
there exists `q ∈ ball p ε` such that `Fin.snoc w q` is in general position. -/
theorem exists_generalPosition_snoc {m : ℕ} (w : Fin m → E) (hw : InGeneralPosition w)
    (p : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ ball p ε, InGeneralPosition (Fin.snoc (α := fun _ => E) w q) := by
  obtain ⟨q, hq_ball, hq_avoid⟩ := exists_avoiding_affineSpans w p hε
  exact ⟨q, hq_ball, inGeneralPosition_snoc_of_notMem_affineSpan hw hq_avoid⟩

/-- **Density of Affine General Position in `ℝᵈ` (indexed by `Fin m`):**
for any finite point configuration `v : Fin m → E` and any `ε > 0`, there exists a
general-position configuration `w : Fin m → E` with `dist (w i) (v i) < ε` for every `i`. -/
theorem exists_generalPosition_dist_lt {m : ℕ} (v : Fin m → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin m → E, InGeneralPosition w ∧ ∀ i, dist (w i) (v i) < ε := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i⟩
    intro s _
    exact affineIndependent_of_subsingleton ℝ _
  | succ m ih =>
    obtain ⟨w, hw_gp, hw_dist⟩ := ih (Fin.init v)
    obtain ⟨q, hq_ball, hq_gp⟩ := exists_generalPosition_snoc w hw_gp (v (Fin.last m)) hε
    refine ⟨Fin.snoc (α := fun _ => E) w q, hq_gp, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.snoc_last] using Metric.mem_ball.mp hq_ball
    · simpa [Fin.snoc_castSucc, Fin.init] using hw_dist j

/-- **Density of Affine General Position (arbitrary `Finite` index set):**
for any finite-indexed family `v : ι → E` and `ε > 0`, there exists `w : ι → E` in general
position with `dist (w i) (v i) < ε` for every `i : ι`. -/
theorem exists_generalPosition_dist_lt_of_fintype {ι : Type*} [Finite ι]
    (v : ι → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ι → E, InGeneralPosition w ∧ ∀ i, dist (w i) (v i) < ε := by
  have : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨w', hw'_gp, hw'_dist⟩ := exists_generalPosition_dist_lt (v ∘ e.symm) hε
  refine ⟨w' ∘ e, hw'_gp.comp_injective e.injective, fun i => ?_⟩
  simpa using hw'_dist (e i)

/-- The convex hull of at least `finrank ℝ E + 1` points in general position has nonempty
interior (is full-dimensional). -/
theorem nonempty_interior_convexHull_of_inGeneralPosition {m : ℕ} {w : Fin m → E}
    (hw : InGeneralPosition w) (hm : Module.finrank ℝ E + 1 ≤ m) :
    (interior (convexHull ℝ (Set.range w))).Nonempty := by
  set d := Module.finrank ℝ E
  let f : Fin (d + 1) → Fin m := Fin.castLE hm
  have hw_sub : InGeneralPosition (w ∘ f) := hw.comp_injective (Fin.castLE_injective hm)
  have hind_on : AffineIndepOn ℝ (w ∘ f) (Finset.univ : Finset (Fin (d + 1))) :=
    hw_sub Finset.univ (by simp [d])
  have hind : AffineIndependent ℝ (w ∘ f) := by
    let emb : Fin (d + 1) ↪ ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))) :=
      ⟨fun i => ⟨i, Finset.mem_univ i⟩, fun _ _ h => congrArg Subtype.val h⟩
    exact hind_on.comp_embedding emb
  have hfinrank : Module.finrank ℝ (vectorSpan ℝ (Set.range (w ∘ f))) = d :=
    hind.finrank_vectorSpan (Fintype.card_fin (d + 1))
  have hdir_top : (affineSpan ℝ (Set.range (w ∘ f))).direction = ⊤ := by
    rw [direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq hfinrank
  have hne_sub : (Set.range (w ∘ f)).Nonempty := Set.range_nonempty _
  have hspan_sub : affineSpan ℝ (Set.range (w ∘ f)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hx₀ : w (f ⟨0, Nat.succ_pos d⟩) ∈ affineSpan ℝ (Set.range (w ∘ f)) :=
      subset_affineSpan ℝ _ ⟨⟨0, Nat.succ_pos d⟩, rfl⟩
    have hdir : y -ᵥ w (f ⟨0, Nat.succ_pos d⟩) ∈ (affineSpan ℝ (Set.range (w ∘ f))).direction := by
      rw [hdir_top]; trivial
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hx₀
  have hsub_hull : Set.range (w ∘ f) ⊆ convexHull ℝ (Set.range w) := by
    rintro _ ⟨j, rfl⟩
    exact subset_convexHull ℝ (Set.range w) ⟨f j, rfl⟩
  have hspan_hull : affineSpan ℝ (convexHull ℝ (Set.range w)) = ⊤ :=
    eq_top_iff.mpr (hspan_sub ▸ affineSpan_mono ℝ hsub_hull)
  have hne_hull : (convexHull ℝ (Set.range w)).Nonempty := hne_sub.mono hsub_hull
  obtain ⟨y, hy⟩ := hne_hull.intrinsicInterior (convex_convexHull ℝ _)
  rw [mem_intrinsicInterior] at hy
  obtain ⟨⟨y', hy'mem⟩, hy'int, rfl⟩ := hy
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy'int
  obtain ⟨r, hr, hball⟩ := hy'int
  refine ⟨y', mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun z hz => ?_⟩)⟩
  have hz_mem : z ∈ affineSpan ℝ (convexHull ℝ (Set.range w)) := hspan_hull ▸ trivial
  exact hball (show (⟨z, hz_mem⟩ : affineSpan ℝ (convexHull ℝ (Set.range w))) ∈
    Metric.ball ⟨y', hy'mem⟩ r from hz)

end Density

/-! ### 4. General-Position Polytope Approximation -/

section PolytopeApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Ambient General-Position Polytope Approximation:**
every convex body `K : ConvexBody E` (including lower-dimensional bodies) can be approximated
within `< ε` in the Hausdorff metric by the convex hull of a nonempty finite set `S = range w`
whose points `w : Fin m → E` are in affine general position.

Note: this theorem does not guarantee `P ⊆ K` or full-dimensionality (which are impossible when
`interior K = ∅` ). For full-dimensional bodies, see
`exists_inscribed_generalPosition_polytope_dist_lt` . -/
theorem exists_generalPosition_polytope_dist_lt (K : ConvexBody E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (w : Fin m → E) (S : Finset E) (hS : S.Nonempty),
      InGeneralPosition w ∧ (S : Set E) = Set.range w ∧
      dist (bodyConvexHull S hS) K < ε := by
  classical
  obtain ⟨T, hT_ne, _, _, hTK⟩ := exists_polytope_dist_lt K (half_pos hε)
  set m := T.card
  have hm : 0 < m := Finset.card_pos.mpr hT_ne
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let e : T ≃ Fin m := T.equivFin
  let v : Fin m → E := fun i => (e.symm i).val
  have hrange_v : Set.range v = (T : Set E) := by
    ext x
    simp only [Set.mem_range, v, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).property
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  obtain ⟨w, hw_gp, hw_dist⟩ := exists_generalPosition_dist_lt v (half_pos hε)
  let S : Finset E := Finset.univ.image w
  have hS_ne : S.Nonempty := ⟨w ⟨0, hm⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
  have hrange_w : (S : Set E) = Set.range w := by
    ext x; simp [S]
  let Q := bodyConvexHull S hS_ne
  have hQT : dist Q (bodyConvexHull T hT_ne) ≤ ε / 2 := by
    rw [← ConvexBody.hausdorffDist_coe, coe_bodyConvexHull, coe_bodyConvexHull,
      hrange_w, ← hrange_v]
    exact hausdorffDist_convexHull_range_le w v (half_pos hε).le fun i => (hw_dist i).le
  refine ⟨m, w, S, hS_ne, hw_gp, hrange_w, ?_⟩
  calc
    dist Q K ≤ dist Q (bodyConvexHull T hT_ne) + dist (bodyConvexHull T hT_ne) K :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hQT hTK
    _ = ε := add_halves ε

/-- **Inscribed Full-Dimensional General-Position Polytope Approximation:**
for every full-dimensional convex body `K : ConvexBody E` (`(interior K).Nonempty`) and every
`ε > 0`, there exists a finite general-position family `w : Fin m → E` with `S = range w` whose
convex hull `P = bodyConvexHull S hS` is:
1. inscribed in `K` (`P ⊆ K`),
2. full-dimensional (`(interior P).Nonempty`), and
3. within Hausdorff distance `< ε` of `K` (`dist P K < ε`). -/
theorem exists_inscribed_generalPosition_polytope_dist_lt (K : ConvexBody E)
    (hKint : (interior (K : Set E)).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (w : Fin m → E) (S : Finset E) (hS : S.Nonempty),
      InGeneralPosition w ∧ (S : Set E) = Set.range w ∧
      (bodyConvexHull S hS : Set E) ⊆ K ∧
      (interior (bodyConvexHull S hS : Set E)).Nonempty ∧
      dist (bodyConvexHull S hS) K < ε := by
  classical
  set d := Module.finrank ℝ E
  obtain ⟨x₀, hx₀_int⟩ := hKint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  obtain ⟨R₀, hKR₀⟩ := K.isBounded.subset_closedBall x₀
  set R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKR : (K : Set E) ⊆ closedBall x₀ R :=
    hKR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  -- Step 1: Inscribed polytope `T₀ ⊆ K` within `ε / 3`.
  obtain ⟨T₀, hT₀_ne, hT₀K, hP₀K, hP₀_dist⟩ := exists_polytope_dist_lt K (by linarith : 0 < ε / 3)
  let T : Finset E := insert x₀ T₀
  have hT_ne : T.Nonempty := ⟨x₀, Finset.mem_insert_self _ _⟩
  have hTK : (T : Set E) ⊆ K := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy₀
    · exact interior_subset hx₀_int
    · exact hT₀K hy₀
  have hPK : (bodyConvexHull T hT_ne : Set E) ⊆ K := by
    rw [coe_bodyConvexHull]
    exact convexHull_min hTK K.convex
  have hP_dist : dist (bodyConvexHull T hT_ne) K < ε / 3 := by
    have hle : dist (bodyConvexHull T hT_ne) K ≤ dist (bodyConvexHull T₀ hT₀_ne) K := by
      rw [← ConvexBody.hausdorffDist_coe]
      refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
      · intro x hx
        exact ⟨x, hPK hx, by simp [dist_nonneg]⟩
      · intro y hyK
        obtain ⟨x, hxP₀, hinf⟩ := (bodyConvexHull T₀ hT₀_ne).isCompact.exists_infDist_eq_dist
          (bodyConvexHull T₀ hT₀_ne).nonempty y
        have hxP : x ∈ (bodyConvexHull T hT_ne : Set E) := by
          rw [coe_bodyConvexHull] at hxP₀ ⊢
          exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert x₀ T₀)) hxP₀
        refine ⟨x, hxP, ?_⟩
        rw [← hinf]
        have hcomm : Metric.hausdorffDist (K : Set E) (bodyConvexHull T₀ hT₀_ne : Set E) =
            dist (bodyConvexHull T₀ hT₀_ne) K := by
          rw [Metric.hausdorffDist_comm, ConvexBody.hausdorffDist_coe]
        exact (Metric.infDist_le_hausdorffDist_of_mem hyK ConvexBody.hausdorffEDist_ne_top).trans
          hcomm.le
    exact hle.trans_lt hP₀_dist
  -- Step 2: Shrink toward `x₀` by `α ∈ (0, 1/2]` so every vertex has clearance `α * r` inside `K`.
  set α := min (1 / 2 : ℝ) (ε / (4 * R))
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε (by positivity))
  have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
  have hαR_lt : α * R < ε / 3 := by
    have h1 : α * R ≤ (ε / (4 * R)) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
    have h2 : (ε / (4 * R)) * R = ε / 4 := by field_simp [hR_pos.ne']
    linarith
  let shrink : E → E := fun y => (1 - α) • y + α • x₀
  have hshrink_ball : ∀ y ∈ (K : Set E), ball (shrink y) (α * r) ⊆ K := by
    intro y hy z hz
    have hz_norm : ‖z - shrink y‖ < α * r := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    let u : E := x₀ + α⁻¹ • (z - shrink y)
    have hu_ball : u ∈ ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [u, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hα_pos)]
      have := mul_lt_mul_of_pos_left hz_norm (inv_pos.mpr hα_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at this
    have huK : u ∈ K := hball hu_ball
    have hz_eq : z = (1 - α) • y + α • u := by
      dsimp only [u, shrink]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
      abel
    rw [hz_eq]
    exact K.convex hy huK (by linarith) hα_pos.le (by ring)
  have hshrink_dist : ∀ y ∈ (K : Set E), dist (shrink y) y ≤ α * R := by
    intro y hy
    have hdiff : shrink y - y = α • (x₀ - y) := by
      dsimp only [shrink]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, ← dist_eq_norm,
      dist_comm]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hKR hy)) hα_pos.le
  -- Step 3: Index `T` padded with `d + 1` copies of `x₀` so total count `m ≥ d + 1`.
  set m := T.card + (d + 1)
  have hm_ge : d + 1 ≤ m := Nat.le_add_left (d + 1) T.card
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos d) hm_ge
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  let e : T ≃ Fin T.card := T.equivFin
  let u : Fin m → E := fun i =>
    if hi : i.val < T.card then (e.symm ⟨i.val, hi⟩).val else x₀
  have hu_mem : ∀ i, u i ∈ T := fun i => by
    dsimp only [u]; split_ifs with hi
    · exact (e.symm ⟨i.val, hi⟩).property
    · exact Finset.mem_insert_self x₀ T₀
  have hrange_u : Set.range u = (T : Set E) := by
    ext y
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact hu_mem i
    · intro hy
      let j : Fin T.card := e ⟨y, hy⟩
      refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩, ?_⟩
      simp [u, j]
  let v : Fin m → E := fun i => shrink (u i)
  -- Step 4: Perturb `v` by `δ = min (α * r) (ε / 3)` into general position `w`.
  set δ := min (α * r) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (mul_pos hα_pos hr) (by linarith)
  obtain ⟨w, hw_gp, hw_dist⟩ := exists_generalPosition_dist_lt v hδ_pos
  let S : Finset E := Finset.univ.image w
  have hS_ne : S.Nonempty := ⟨w ⟨0, hm_pos⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
  have hrange_w : (S : Set E) = Set.range w := by ext x; simp [S]
  let Q := bodyConvexHull S hS_ne
  have hQK : (Q : Set E) ⊆ K := by
    rw [coe_bodyConvexHull, hrange_w]
    refine convexHull_min ?_ K.convex
    rintro _ ⟨i, rfl⟩
    have hwi_ball : w i ∈ ball (shrink (u i)) (α * r) :=
      Metric.mem_ball.mpr ((hw_dist i).trans_le (min_le_left _ _))
    exact hshrink_ball (u i) (hTK (hu_mem i)) hwi_ball
  have hQint : (interior (Q : Set E)).Nonempty := by
    rw [coe_bodyConvexHull, hrange_w]
    exact nonempty_interior_convexHull_of_inGeneralPosition hw_gp hm_ge
  have hQP : dist Q (bodyConvexHull T hT_ne) ≤ 2 * ε / 3 := by
    rw [← ConvexBody.hausdorffDist_coe, coe_bodyConvexHull, coe_bodyConvexHull,
      hrange_w, ← hrange_u]
    refine hausdorffDist_convexHull_range_le w u (by linarith) fun i => ?_
    calc
      dist (w i) (u i) ≤ dist (w i) (v i) + dist (v i) (u i) := dist_triangle _ _ _
      _ ≤ ε / 3 + α * R :=
          add_le_add ((hw_dist i).le.trans (min_le_right _ _))
            (hshrink_dist (u i) (hTK (hu_mem i)))
      _ ≤ 2 * ε / 3 := by linarith
  refine ⟨m, w, S, hS_ne, hw_gp, hrange_w, hQK, hQint, ?_⟩
  calc
    dist Q K ≤ dist Q (bodyConvexHull T hT_ne) + dist (bodyConvexHull T hT_ne) K :=
      dist_triangle _ _ _
    _ < 2 * ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hQP hP_dist
    _ = ε := by ring

end PolytopeApproximation

end

end ConvexGeom
