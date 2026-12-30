/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: PolytopeGltvhum, DuunhorOapvion
module

public import LeanPool.Kepler.Statement
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList

/-!
# Compact Polyhedra, Rogers Covering (`GLTVHUM_concl`), and `ODIGPXU`

Compact polyhedra are polytopes (`POLYTOPE_VORONOI_LIST`), the Rogers covering
theorem `GLTVHUM_concl` (`Rogers.hl:1152`), and the `ODIGPXU` / `AFF_DIM_FINITE_UNION_LE`
dimension kit supporting `DUUNHOR_concl`.
-/

@[expose] public section

/-! ### Section: `PolytopeGltvhum` -/
noncomputable section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ### §4.5 Polytope kit: compact polyhedra are polytopes (`polytope.ml:531`) -/

private theorem p2g_mem_hull_insert_facet (s : Set V3) (p0 v : V3)
    (hsp : polyhedron s) (hcomp : _root_.IsCompact s) (hp0 : p0 ∈ s) (hv : v ∈ s) :
    v = p0 ∨ ∃ f : Set V3, FacetOf f s ∧ v ∈ convexHull ℝ (insert p0 f) := by
  classical
  by_cases hv0 : v = p0; · exact Or.inl hv0
  right
  have hnormpos : (0 : ℝ) < ‖v - p0‖ := norm_pos_iff.2 (sub_ne_zero.2 hv0)
  set I : Set ℝ := {t : ℝ | p0 + t • (v - p0) ∈ s}
  have hIcl : IsClosed I := hcomp.isClosed.preimage (by fun_prop)
  have hone : (1 : ℝ) ∈ I := by simp [I, hv]
  have hzero : (0 : ℝ) ∈ I := by simp [I, hp0]
  have hbdd : BddAbove I := by
    obtain ⟨C, -, hC⟩ := hcomp.exists_isMaxOn ⟨p0, hp0⟩ (by fun_prop : ContinuousOn (fun x : V3 =>
      ‖x‖) s)
    refine ⟨(2 * ‖C‖) / ‖v - p0‖, fun t ht => (le_div_iff₀ hnormpos).2 ?_⟩
    have h1 : |t| * ‖v - p0‖ ≤ ‖C‖ + ‖p0‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul, ← add_sub_cancel_left p0 (t • (v - p0))]
      exact (norm_sub_le _ _).trans (add_le_add (hC ht) le_rfl)
    have h2 : t * ‖v - p0‖ ≤ |t| * ‖v - p0‖ := mul_le_mul_of_nonneg_right (le_abs_self t)
      hnormpos.le
    have hC0 : ‖p0‖ ≤ ‖C‖ := hC hp0
    linarith
  set T := sSup I
  have hTmem : p0 + T • (v - p0) ∈ s := hIcl.csSup_mem ⟨0, hzero⟩ hbdd
  have hT1 : (1 : ℝ) ≤ T := le_csSup hbdd hone
  have haff : ∀ r : ℝ, p0 + r • (v - p0) ∈ (affineSpan ℝ s : Set V3) := fun r => by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ r (direction_affineSpan ℝ s ▸ vsub_mem_vectorSpan ℝ hv hp0))
      (subset_affineSpan ℝ s hp0)
  have hwint : p0 + T • (v - p0) ∉ intrinsicInterior ℝ s := fun hm => by
    obtain ⟨-, ε, hε, hball⟩ := mem_rint_iff.1 hm
    set δ := ε / (2 * ‖v - p0‖)
    have hδ : 0 < δ := by positivity
    have hd : dist (p0 + (T + δ) • (v - p0)) (p0 + T • (v - p0)) < ε := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      dsimp only [δ]; field_simp; linarith
    linarith [le_csSup hbdd (show T + δ ∈ I from hball ⟨hd, haff _⟩)]
  rw [RELATIVE_INTERIOR_OF_POLYHEDRON hsp] at hwint
  have hU : p0 + T • (v - p0) ∈ ⋃₀ {f : Set V3 | FacetOf f s} := by
    by_contra hcon; exact hwint ⟨hTmem, hcon⟩
  obtain ⟨f, hf, hwf⟩ := Set.mem_sUnion.1 hU
  refine ⟨f, hf, convexHull_mono (s := {p0, p0 + T • (v - p0)}) (fun z hz => ?_) ?_⟩
  · rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton_iff.1 hz ▸ hwf)
  · rw [convexHull_pair, segment_eq_image']
    have hTpos : (0 : ℝ) < T := by linarith
    refine ⟨1 / T, ⟨by positivity, (div_le_one hTpos).2 hT1⟩, ?_⟩
    simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hTpos.ne']

private theorem p2g_convexHull_union_hull (A B : Set V3) :
    convexHull ℝ (A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B) :=
  subset_antisymm
    (convexHull_min (Set.union_subset (Set.subset_union_left.trans (subset_convexHull ℝ _))
      (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ _))
    (convexHull_mono (Set.union_subset_union_right A (subset_convexHull ℝ B)))

private theorem p2g_polytope_of_compact_polyhedron_aux :
    ∀ (d : ℕ) (s : Set V3), polyhedron s → _root_.IsCompact s → affDim s ≤ (d : ℤ) →
      polytope s := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hsp hcomp hle
    classical
    by_cases hs0 : s = ∅; · exact ⟨∅, Set.finite_empty, by rw [hs0, convexHull_empty]⟩
    obtain ⟨p₀, hp₀s⟩ := Set.ne_empty_iff_nonempty.1 hs0
    by_cases hsingle : ∀ v ∈ s, v = p₀
    · exact ⟨{p₀}, Set.finite_singleton _, by
        rw [convexHull_singleton]; exact (Set.eq_singleton_iff_unique_mem.2 ⟨hp₀s, hsingle⟩).symm⟩
    have hfacpoly : ∀ f ∈ {f : Set V3 | FacetOf f s}, polytope f := fun f hf => by
      have hfp := FACE_OF_POLYHEDRON_POLYHEDRON hsp hf.1
      have hfc := Metric.isCompact_of_isClosed_isBounded (POLYHEDRON_IMP_CLOSED hfp)
        (hcomp.isBounded.subset hf.1.1)
      have := affDim_nonneg_iff.2 (Set.ne_empty_iff_nonempty.1 hf.2.1); have := hf.2.2
      exact ih (d - 1) (by omega) f hfp hfc (by omega)
    let Gfam : Set V3 → Set V3 := fun f => if hf : FacetOf f s then (hfacpoly f hf).choose else ∅
    have hG1 : ∀ f, FacetOf f s → (Gfam f).Finite := fun f hf => by
      simp only [Gfam, dite_eq_left hf]; exact (hfacpoly f hf).choose_spec.1
    have hG2 : ∀ f, FacetOf f s → convexHull ℝ (Gfam f) = f := fun f hf => by
      simp only [Gfam, dite_eq_left hf]; exact (hfacpoly f hf).choose_spec.2
    have hGfin : (insert p₀ (⋃₀ (Gfam '' {f | FacetOf f s}))).Finite :=
      ((FINITE_POLYHEDRON_FACETS hsp).image Gfam).sUnion (by rintro _ ⟨f, hf, rfl⟩; exact hG1 f hf)
        |>.insert p₀
    refine ⟨_, hGfin, subset_antisymm (convexHull_min ?_ (POLYHEDRON_IMP_CONVEX hsp)) ?_⟩
    · rintro z (rfl | ⟨_, ⟨f, hf, rfl⟩, hzT⟩)
      · exact hp₀s
      · exact hf.1.1 (hG2 f hf ▸ subset_convexHull ℝ _ hzT)
    · intro v hv
      rcases p2g_mem_hull_insert_facet s p₀ v hsp hcomp hp₀s hv with rfl | ⟨f, hf, hvf⟩
      · exact subset_convexHull ℝ _ (Or.inl rfl)
      · rw [← hG2 f hf, Set.insert_eq, p2g_convexHull_union_hull, ← Set.insert_eq] at hvf
        exact convexHull_mono (fun z hz => by
          rcases Set.mem_insert_iff.1 hz with rfl | hz
          · exact Or.inl rfl
          · exact Or.inr ⟨Gfam f, ⟨f, hf, rfl⟩, hz⟩) hvf

private theorem p2g_polytope_of_compact_polyhedron {s : Set V3} (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) : polytope s := by
  by_cases hs0 : s = ∅
  · exact ⟨∅, Set.finite_empty, by rw [hs0, convexHull_empty]⟩
  exact p2g_polytope_of_compact_polyhedron_aux (affDim s).toNat s hsp hcomp
    (by rw [Int.toNat_of_nonneg (affDim_nonneg_iff.2 (Set.ne_empty_iff_nonempty.1 hs0))])

/-- pack3.hl:1274 `HD_IN_SET_OF_LIST`. -/
theorem p2g_HD_IN_SET_OF_LIST (ul : List V3) (h : 1 ≤ ul.length) :
    hdV ul ∈ (ul.toFinset : Set V3) := by
  cases ul with
  | nil => simp at h
  | cons a t => simp [hdV]

private theorem p2g_POLYTOPE_VORONOI_LIST_BARV (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hs : saturated V) (hbar : barV V k ul) :
    polytope (voronoiList V ul) := by
  have h1 : 1 ≤ ul.length := by have := hbar.1; omega
  have hbdd : Bornology.IsBounded (voronoiList V ul) :=
    (Metric.isBounded_ball (x := hdV ul) (r := (2 : ℝ))).subset fun x hx =>
      p2g_VORONOI_BALL2 V (hdV ul) hs (hx _ ⟨hdV ul, p2g_HD_IN_SET_OF_LIST ul h1, rfl⟩)
  exact p2g_polytope_of_compact_polyhedron
    (p2g_POLYHEDRON_VORONOI_LIST V ul hV hs (p2g_BARV_SUBSET V k ul hbar))
    (Metric.isCompact_of_isClosed_isBounded (p2g_CLOSED_VORONOI_LIST V ul) hbdd)

private theorem p2g_union_convex_hull_facets (s : Set V3) (p : V3) (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) (hdim : 0 < affDim s) (hp : p ∈ s) :
    s = ⋃₀ {convexHull ℝ (insert p f) | f ∈ {f : Set V3 | FacetOf f s}} := by
  classical
  have hfacet : ∃ f : Set V3, FacetOf f s := by
    obtain ⟨q, hqs, hqp⟩ : ∃ q ∈ s, q ≠ p := by
      by_contra hall; push Not at hall
      rw [Set.eq_singleton_iff_unique_mem.2 ⟨hp, hall⟩, affDim_singleton] at hdim; omega
    obtain ⟨f, hf, -⟩ := (p2g_mem_hull_insert_facet s p q hsp hcomp hp hqs).resolve_left hqp
    exact ⟨f, hf⟩
  ext v
  constructor
  · intro hv
    rcases p2g_mem_hull_insert_facet s p v hsp hcomp hp hv with rfl | ⟨f, hf, hvm⟩
    · obtain ⟨f, hf⟩ := hfacet
      exact ⟨_, ⟨f, hf, rfl⟩, subset_convexHull ℝ _ (Or.inl rfl)⟩
    · exact ⟨_, ⟨f, hf, rfl⟩, hvm⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, hvT⟩
    exact convexHull_min (Set.insert_subset hp hf.1.1) (POLYHEDRON_IMP_CONVEX hsp) hvT

private theorem p2g_VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS (V : Set V3) (ul : List V3)
    (k : ℕ) (p : V3) (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hk3 : k < 3)
    (hp : p ∈ voronoiList V ul) :
    voronoiList V ul =
      ⋃₀ {convexHull ℝ (insert p (voronoiList V vl)) | vl ∈ {vl : List V3 |
        barV V (k + 1) vl ∧ truncateSimplex k vl = ul}} := by
  have hdim : 0 < affDim (voronoiList V ul) := by
    rw [p2g_AFF_DIM_VORONOI_LIST V ul k hbar]; omega
  rw [p2g_union_convex_hull_facets _ p
    (p2g_POLYHEDRON_VORONOI_LIST V ul hP hs (p2g_BARV_SUBSET V k ul hbar))
    (POLYTOPE_IMP_COMPACT (p2g_POLYTOPE_VORONOI_LIST_BARV V ul k hP hs hbar)) hdim hp]
  congr 1; ext T; constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨vl, rfl, h2, h3⟩ := (p2g_IDBEZAL V ul k f hs hP hbar hk3).1 hf
    exact ⟨vl, ⟨h2, h3⟩, rfl⟩
  · rintro ⟨vl, ⟨h2, h3⟩, rfl⟩
    exact ⟨voronoiList V vl, (p2g_IDBEZAL V ul k _ hs hP hbar hk3).2 ⟨vl, rfl, h2, h3⟩, rfl⟩

/-! ### §5 `sUnion` bookkeeping and `GLTVHUM_lemma1` (`Rogers.hl:826`) -/

private theorem p2g_convexHull_sUnion_left (S : Set V3) (𝒞 : Set (Set V3))
    (hne : 𝒞.Nonempty) (hconv : Convex ℝ (⋃₀ 𝒞)) :
    convexHull ℝ (S ∪ ⋃₀ 𝒞) = ⋃₀ {convexHull ℝ (S ∪ c) | c ∈ 𝒞} := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  refine subset_antisymm (fun x hx => ?_) (by
    rintro x ⟨_, ⟨c, hc, rfl⟩, hx⟩
    exact convexHull_mono (Set.union_subset_union_right S (Set.subset_sUnion_of_mem hc)) hx)
  by_cases hSe : S.Nonempty
  · by_cases hUe : (⋃₀ 𝒞).Nonempty
    · rw [convexHull_union hSe hUe] at hx
      obtain ⟨p, hp, q, hq, hseg⟩ := mem_convexJoin.1 hx
      obtain ⟨c₁, hc₁, hqc₁⟩ := Set.mem_sUnion.1 (hconv.convexHull_eq ▸ hq)
      exact ⟨_, ⟨c₁, hc₁, rfl⟩,
        (convex_convexHull ℝ (S ∪ c₁)).segment_subset
          (convexHull_mono Set.subset_union_left hp)
          (subset_convexHull ℝ _ (Or.inr hqc₁)) hseg⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hUe, Set.union_empty] at hx
      exact ⟨_, ⟨c₀, hc₀, rfl⟩, convexHull_mono Set.subset_union_left hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hSe, Set.empty_union] at hx
    obtain ⟨c₁, hc₁, xc₁⟩ := Set.mem_sUnion.1 (hconv.convexHull_eq ▸ hx)
    exact ⟨_, ⟨c₁, hc₁, rfl⟩, subset_convexHull ℝ _ (Or.inr xc₁)⟩

private theorem p2g_gltvhum_union_g (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ⋃₀ {convexHull ℝ (insert (omegaListN V vl k) (voronoiList V vl)) | vl ∈
      {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} =
    voronoiList V wl := by
  have hp : omegaListN V wl k ∈ voronoiList V wl := by
    have h1 := p2g_OMEGA_LIST_N_IN_VORONOI_LIST V wl k k hbar le_rfl
    rwa [p2g_TRUNCATE_SIMPLEX_REFL k wl hbar.1] at h1
  rw [p2g_VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k (omegaListN V wl k) hP hs hbar hk3 hp]
  congr 1; ext T; simp only [Set.mem_ofPred_eq]
  have hom : ∀ vl, barV V (k + 1) vl → truncateSimplex k vl = wl →
      omegaListN V vl k = omegaListN V wl k := fun vl hb hts => by
    have h5 := p2g_OMEGA_LIST_N_LEMMA V vl k 0 (by have := hb.1; omega)
    simpa [hts] using h5
  exact ⟨fun ⟨vl, ⟨h1, h2⟩, h3⟩ => ⟨vl, ⟨h1, h2⟩, hom vl h1 h2 ▸ h3⟩,
    fun ⟨vl, ⟨h1, h2⟩, h3⟩ => ⟨vl, ⟨h1, h2⟩, (hom vl h1 h2).symm ▸ h3⟩⟩

private theorem p2g_GLTVHUM_lemma1 (V : Set V3) (ul : List V3) (j : ℕ) (hP : Packing V)
    (hs : saturated V) (hj : j < 3) (hbar : barV V j ul) :
    ∀ k, j ≤ k → k ≤ 3 → voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V k vl ∧ truncateSimplex j vl = ul}} := by
  intro k hjk hk3
  induction k, hjk using Nat.le_induction with
  | base =>
    have hsing : {vl : List V3 | barV V j vl ∧ truncateSimplex j vl = ul} = {ul} :=
      Set.ext fun vl => ⟨fun ⟨hb, hts⟩ => (p2g_TRUNCATE_SIMPLEX_REFL j vl hb.1).symm.trans hts,
        fun h => by rw [Set.mem_singleton_iff.1 h]; exact ⟨hbar, p2g_TRUNCATE_SIMPLEX_REFL j ul
          hbar.1⟩⟩
    have hsU : ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (j - 1)} ∪
        voronoiList V vl) | vl ∈ ({ul} : Set (List V3))} =
        convexHull ℝ ({omegaListN V ul i | i ∈ Finset.Icc j (j - 1)} ∪ voronoiList V ul) := by
      ext z; simp
    rw [hsing, hsU]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hbar.1
      rw [p2g_VORONOI_LIST_SING]
      have h0 : {omegaListN V [y] i | i ∈ Finset.Icc 0 (0 - 1)} = {y} :=
        Set.ext fun z => by simp [omegaListN, hdV]
      rw [h0, Set.singleton_union, Set.insert_eq_of_mem (p2g_CENTER_IN_VORONOI_CELL V y).1,
        (p2g_CONVEX_VORONOI_CLOSED V y).convexHull_eq]
    · have himge : {omegaListN V ul i | i ∈ Finset.Icc j (j - 1)} = ∅ :=
        Set.ext fun z => by
          simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_empty_iff_false, iff_false]
          rintro ⟨i, ⟨hi1, hi2⟩, -⟩
          omega
      rw [himge, Set.empty_union, (p2g_CONVEX_VORONOI_LIST V ul).convexHull_eq]
  | succ k hjk ih =>
    have hklt : k < 3 := by omega
    rw [ih (by omega)]
    have hsplit : ∀ Q : List V3 → Set V3,
        ⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex j vl = ul}} =
        ⋃₀ {⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} |
          wl ∈ {wl : List V3 | barV V k wl ∧ truncateSimplex j wl = ul}} := fun Q => Set.ext fun z
            => by
      constructor
      · rintro ⟨_, ⟨vl, ⟨hb, ht⟩, rfl⟩, hz⟩
        have hlen := hb.1
        exact ⟨_, ⟨truncateSimplex k vl, ⟨p2g_TRUNCATE_SIMPLEX_BARV V k (k + 1) vl hb (by omega),
          (p2g_TRUNCATE_TRUNCATE_SIMPLEX vl j k hjk (by omega)).trans ht⟩, rfl⟩,
          ⟨_, ⟨vl, ⟨hb, rfl⟩, rfl⟩, hz⟩⟩
      · rintro ⟨_, ⟨wl, ⟨_, htw⟩, rfl⟩, _, ⟨v, ⟨hb, hvw⟩, rfl⟩, hz⟩
        have hlen := hb.1
        exact ⟨_, ⟨v, ⟨hb, (p2g_TRUNCATE_TRUNCATE_SIMPLEX v j k hjk (by omega)).symm.trans
          (hvw.symm ▸ htw)⟩, rfl⟩, hz⟩
    rw [Nat.add_sub_cancel, hsplit]
    congr 1; ext T; simp only [Set.mem_ofPred_eq]
    have hwl : ∀ wl, barV V k wl →
        ⋃₀ {convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j k} ∪ voronoiList V v) |
            v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}} =
        convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ voronoiList V wl) := fun wl
          hbw => by
      have hkC := p2g_gltvhum_union_g V wl k hP hs hklt hbw
      obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.1 (p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V wl k hbw)
      obtain ⟨_, ⟨v0, hv0, rfl⟩, -⟩ := Set.mem_sUnion.1 (hkC.symm ▸ hp)
      have hstar := p2g_convexHull_sUnion_left
        {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)}
        {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}
        ⟨_, ⟨v0, hv0, rfl⟩⟩ (hkC.symm ▸ p2g_CONVEX_VORONOI_LIST V wl)
      rw [← hkC, hstar]
      refine Set.ext fun z => ⟨?_, ?_⟩ <;> rintro ⟨_, hT, hz⟩
      · obtain ⟨v, ⟨hb, htk⟩, rfl⟩ := hT
        have hwin : {omegaListN V v i | i ∈ Finset.Icc j k} =
            {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ {omegaListN V v k} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Finset.mem_Icc]
          constructor
          · rintro ⟨i, hi, rfl⟩
            rcases eq_or_ne i k with rfl | hik; · exact Or.inr rfl
            have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by have := hb.1; omega)
            rw [show i + (k - i) = k by omega, htk] at h5
            exact Or.inl ⟨i, by omega, h5.symm⟩
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by have := hb.1; omega)
              rw [show i + (k - i) = k by omega, htk] at h5
              exact ⟨i, by omega, h5⟩
            · exact ⟨k, ⟨hjk, le_rfl⟩, rfl⟩
        rw [hwin, Set.union_assoc, ← Set.insert_eq, ← p2g_convexHull_union_hull] at hz
        exact ⟨_, ⟨_, ⟨v, ⟨hb, htk⟩, rfl⟩, rfl⟩, hz⟩
      · obtain ⟨_, ⟨v, ⟨hb, htk⟩, rfl⟩, rfl⟩ := hT
        have hwin : {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ {omegaListN V v k} =
            {omegaListN V v i | i ∈ Finset.Icc j k} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Finset.mem_Icc]
          constructor
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by have := hb.1; omega)
              rw [show i + (k - i) = k by omega, htk] at h5
              exact ⟨i, by omega, h5⟩
            · exact ⟨k, ⟨hjk, le_rfl⟩, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            rcases eq_or_ne i k with rfl | hik; · exact Or.inr rfl
            have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by have := hb.1; omega)
            rw [show i + (k - i) = k by omega, htk] at h5
            exact Or.inl ⟨i, by omega, h5.symm⟩
        rw [p2g_convexHull_union_hull, Set.insert_eq, ← Set.union_assoc, hwin] at hz
        exact ⟨_, ⟨v, ⟨hb, htk⟩, rfl⟩, hz⟩
    exact ⟨fun ⟨wl, h1, h2⟩ => ⟨wl, h1, hwl wl h1.1 ▸ h2⟩,
      fun ⟨wl, h1, h2⟩ => ⟨wl, h1, (hwl wl h1.1).symm ▸ h2⟩⟩

/-! ### §6 Rogers window lemma and dimension helpers -/

private theorem p2g_barV_0 (V : Set V3) (hP : Packing V) (v : V3) (hv : v ∈ V) :
    barV V 0 [v] := by
  refine ⟨rfl, ?_⟩
  rintro wl ⟨⟨yl, heq⟩, hpos⟩
  have hlen : wl.length + yl.length = 1 := by rw [← List.length_append, ← heq]; rfl
  have hyl : yl = [] := List.length_eq_zero_iff.1 (by omega)
  rw [hyl, List.append_nil] at heq; subst heq
  refine ⟨by simp, fun z hz => (by simpa using hz : z = v) ▸ hv, ?_⟩
  rw [p2g_VORONOI_LIST_SING, p2g_AFF_DIM_VORONOI_CLOSED V v hP]; simp

private theorem p2g_rogers_window (V : Set V3) (vl : List V3) (hbar : barV V 3 vl) :
    convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 0 2} ∪ voronoiList V vl) =
      rogers V vl := by
  have hdim : affDim (voronoiList V vl) = 0 := by
    rw [p2g_AFF_DIM_VORONOI_LIST V vl 3 hbar]; omega
  have hne := p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl 3 hbar
  have h3 : omegaListN V vl 3 ∈ voronoiList V vl := by
    have h1 := p2g_OMEGA_LIST_N_IN_VORONOI_LIST V vl 3 3 hbar le_rfl
    rwa [p2g_TRUNCATE_SIMPLEX_REFL 3 vl hbar.1] at h1
  have hbot : vectorSpan ℝ (voronoiList V vl) = ⊥ := by
    rw [affDim_ne_empty hne] at hdim
    have h0 : Module.finrank ℝ (vectorSpan ℝ (voronoiList V vl)) = 0 := by omega
    exact Submodule.eq_bot_iff _ |>.2 fun z hz =>
      congrArg Subtype.val ((Module.finrank_zero_iff.1 h0).elim ⟨z, hz⟩ 0)
  have hcell : voronoiList V vl = {omegaListN V vl 3} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨h3, fun z hz => by
      have hgen : z - omegaListN V vl 3 ∈ vectorSpan ℝ (voronoiList V vl) :=
        vectorSpan_eq_span_vsub_set_right ℝ h3 ▸ Submodule.subset_span ⟨z, hz, rfl⟩
      exact sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 (hbot ▸ hgen))⟩
  have himg : ({omegaListN V vl i | i ∈ Finset.Icc 0 2} ∪ {omegaListN V vl 3} : Set V3) =
      omegaListN V vl '' {j : ℕ | j < 4} := Set.ext fun z => by
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_image,
      Finset.mem_Icc]
    exact ⟨by rintro (⟨i, hi, rfl⟩ | rfl) <;> exact ⟨_, by omega, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; rcases eq_or_ne x 3 with rfl | h
         · exact Or.inr rfl
         · exact Or.inl ⟨x, by omega, rfl⟩⟩
  rw [hcell, himg, rogers, hbar.1]

/-! ### §6.6 `DUUNHOR` dimension and convex-hull kit -/

theorem p2g_mem_convexHull_finset {s : Finset V3} {x : V3} :
    x ∈ convexHull ℝ (s : Set V3) ↔
      ∃ w : V3 → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ (∑ y ∈ s, w y = 1) ∧ (∑ y ∈ s, w y • y = x) := by
  rw [Finset.convexHull_eq]
  exact ⟨fun ⟨w, h0, h1, hcm⟩ => ⟨w, h0, h1, by rwa [Finset.centerMass, h1, inv_one, one_smul] at
    hcm⟩,
    fun ⟨w, h0, h1, hsum⟩ => ⟨w, h0, h1, by rw [Finset.centerMass, h1, inv_one, one_smul]; exact
      hsum⟩⟩

theorem p2g_AFF_DIM_LE_2_IMP_COPLANAR (s : Set V3) (h : affDim s ≤ 2) : Coplanar s := by
  classical
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨p0, hp0s⟩
  · exact ⟨0, 0, 0, Set.empty_subset _⟩
  rw [affDim_of_nonempty ⟨p0, hp0s⟩] at h
  set W := vectorSpan ℝ s
  set B := Module.finBasis ℝ W
  set n := Module.finrank ℝ W
  set d : Fin 2 → V3 := fun i => if hi : (i : ℕ) < n then ((B ⟨i, hi⟩ : W) : V3) else 0
  have hle : W ≤ Submodule.span ℝ (Set.range d) := by
    conv_lhs => rw [← Submodule.map_subtype_top W, ← B.span_eq, LinearMap.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨j, lt_of_lt_of_le j.isLt (Int.ofNat_le.1 h)⟩, by simp [d, j.isLt]⟩
  refine ⟨p0, p0 + d 0, p0 + d 1, fun x hx => ?_⟩
  have hdir : x -ᵥ p0 ∈ (affineSpan ℝ ({p0, p0 + d 0, p0 + d 1} : Set V3)).direction := by
    have hp : p0 ∈ ({p0, p0 + d 0, p0 + d 1} : Set V3) := by simp
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hp]
    refine (hle (vsub_mem_vectorSpan ℝ hx hp0s)) |> Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨p0 + d i, by fin_cases i <;> simp, by simp [vsub_eq_sub]⟩
  have hv := AffineSubspace.vadd_mem_of_mem_direction hdir
    (mem_affineSpan ℝ (Set.mem_insert p0 ({p0 + d 0, p0 + d 1} : Set V3)))
  rwa [vsub_vadd] at hv

/-! ### §6.5 `DUUNHOR` Rogers-simplex and `ODIGPXU` kit -/

/-- HOL `INTER_VORONOI_SUBSET_BISECTOR` (`pack2.hl:337`). -/
theorem p2g_INTER_VORONOI_SUBSET_BISECTOR (V : Set V3) (u v : V3) (hu : u ∈ V)
    (hv : v ∈ V) :
    voronoiClosed V u ∩ voronoiClosed V v ⊆
      {x : V3 | ((2 : ℝ) • (u - v)) ⬝ᵥ x = ‖u‖ ^ 2 - ‖v‖ ^ 2} := fun x ⟨h1, h2⟩ => by
  have hdot := (p2g_bis_mem_eq v u x).1 (le_antisymm (h2 u hu) (h1 v hv))
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = w ⬝ᵥ w := fun w => by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq]
  change ((2 : ℝ) • (u - v)) ⬝ᵥ x = ‖u‖ ^ 2 - ‖v‖ ^ 2
  simpa only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hnorm] using hdot

/-- Rogers.hl:1256 `VORONOI_CLOSED_EQ_LEMMA`. -/
theorem p2g_VORONOI_CLOSED_EQ_LEMMA (V : Set V3) (u v : V3) (hP : Packing V) (hu : u ∈ V)
    (hv : v ∈ V) (h : voronoiClosed V u = voronoiClosed V v) : u = v := by
  have _ := hP; have _ := hv
  have h1 := h ▸ (p2g_CENTER_IN_VORONOI_CELL V u).1
  exact dist_le_zero.1 (by simpa using h1 u hu)

/-- `closestPoint K x = x` whenever `x ∈ K`. -/
theorem p2g_CLOSEST_POINT_MEM (K : Set V3) (x : V3) (hx : x ∈ K) : closestPoint K x = x := by
  have h := Classical.epsilon_spec
    (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨x, hx, fun _ _ => by rw [dist_self]; exact dist_nonneg⟩
  exact (dist_le_zero.1 ((h.2 x hx).trans (by rw [dist_self]))).symm

/-- Rogers.hl:1342 `OMEGA_LIST_N_EQ`. -/
theorem p2g_OMEGA_LIST_N_EQ (V : Set V3) (ul : List V3) (i : ℕ)
    (h : omegaListN V ul i ∈ voronoiList V (truncateSimplex (i + 1) ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i :=
  p2g_CLOSEST_POINT_MEM _ _ h

/-- Rogers.hl:1267 `ODIGPXU_lemma`. -/
theorem p2g_ODIGPXU_lemma (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s ≤ t := by
  have _ := hP
  by_contra hcon
  have hst : t < s := lt_of_not_ge hcon
  have hq2 : (1 - t / s) • p0 + (t / s) • p = q := smul_right_injective V3 hs.ne' (by
    dsimp only
    rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hs.ne']
    linear_combination (norm := module) heq)
  have hseg : q ∈ openSegment ℝ p0 p :=
    ⟨1 - t / s, t / s, sub_pos.2 ((div_lt_one hs).2 hst), div_pos ht hs, by ring, hq2⟩
  exact hf (Or.inr (h2.1.2.2 p0 p q hp0 (h1.1.1 hp) hq hseg).1)

/-- Rogers.hl:1321 `ODIGPXU`. -/
theorem p2g_ODIGPXU (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s = t :=
  le_antisymm (p2g_ODIGPXU_lemma P f f' p0 p q t s hP hp0 hf h1 h2 hp hq ht hs heq)
    (p2g_ODIGPXU_lemma P f' f p0 q p s t hP hp0 (Set.union_comm f f' ▸ hf) h2 h1 hq hp hs ht
      heq.symm)

private theorem p2g_voronoiList_truncate_mono (V : Set V3) (ul : List V3) {i j : ℕ}
    (hij : i ≤ j) (hj : j + 1 ≤ ul.length) :
    voronoiList V (truncateSimplex j ul) ⊆ voronoiList V (truncateSimplex i ul) := by
  have hinit : initialSublist (truncateSimplex i ul) (truncateSimplex j ul) := by
    rw [← p2g_TRUNCATE_TRUNCATE_SIMPLEX ul i j hij hj]
    have hlen := ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST j _ ul).1 ⟨rfl, hj⟩).2
    exact ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST i _ (truncateSimplex j ul)).1 ⟨rfl, by omega⟩).1
  have hsub := p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit
  rintro x hx _ ⟨v, hv, rfl⟩; exact hx _ ⟨v, hsub hv, rfl⟩

/-- Rogers.hl:1360 `OMEGA_LIST_N_IN_FACET`. -/
theorem p2g_OMEGA_LIST_N_IN_FACET (V : Set V3) (ul : List V3) (k i : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hik : i < k) :
    ∃ F : Set V3, FacetOf F (voronoiList V (truncateSimplex i ul)) ∧
      voronoiList V (truncateSimplex (i + 1) ul) = F ∧
      ∀ j, i < j → j ≤ k → omegaListN V ul j ∈ F := by
  have hkle := p2g_BARV_IMP_K_LE_3 V ul k hbar
  refine ⟨voronoiList V (truncateSimplex (i + 1) ul), ?_, rfl, fun j hj hjk =>
    p2g_voronoiList_truncate_mono V ul (by omega) (by have := hbar.1; omega)
      (p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)⟩
  rw [p2g_IDBEZAL V _ i _ hs hP (p2g_TRUNCATE_SIMPLEX_BARV V i k ul hbar (by omega)) (by omega)]
  exact ⟨truncateSimplex (i + 1) ul, rfl,
    p2g_TRUNCATE_SIMPLEX_BARV V (i + 1) k ul hbar (by omega),
    p2g_TRUNCATE_TRUNCATE_SIMPLEX ul i (i + 1) (by omega) (by have := hbar.1; omega)⟩

/-- Rogers.hl:1433 `OMEGA_LIST_N_IN_VORONOI_LIST_GEN`. -/
theorem p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN (V : Set V3) (ul : List V3) (k i j : ℕ)
    (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hij : i ≤ j) (hjk : j ≤ k) :
    omegaListN V ul j ∈ voronoiList V (truncateSimplex i ul) := by
  have _ := hP; have _ := hs
  exact p2g_voronoiList_truncate_mono V ul hij (by have := hbar.1; omega)
    (p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)

/-- Rogers.hl:1484 `OMEGA_LIST_N_EQ_GEN`. -/
theorem p2g_OMEGA_LIST_N_EQ_GEN (V : Set V3) (ul : List V3) (k i j : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hij : i < j) (hjk : j ≤ k)
    (hmem : omegaListN V ul i ∈ voronoiList V (truncateSimplex j ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i := by
  have _ := hP; have _ := hs
  exact p2g_OMEGA_LIST_N_EQ V ul i
    (p2g_voronoiList_truncate_mono V ul (by omega) (by have := hbar.1; omega) hmem)

/-- Rogers.hl:1551 `SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`. -/
theorem p2g_SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (k : ℕ)
    (h : k + 1 ≤ ul.length) : ((truncateSimplex k ul).toFinset : Set V3) ⊆ (ul.toFinset : Set V3) :=
  p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET
    ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k ul) ul).1 ⟨rfl, h⟩).1

/-- Rogers.hl:1559 `ROGERS_AFF_DIM_FULL`. -/
theorem p2g_ROGERS_AFF_DIM_FULL (V : Set V3) (ul : List V3) (hbar : barV V 3 ul)
    (hdim : affDim (rogers V ul) = 3) :
    ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → omegaListN V ul i ≠ omegaListN V ul j := by
  classical
  intro i j hi4 hj4 hij hcol
  set u := omegaListN V ul i
  set S := omegaListN V ul '' {k : ℕ | k < 4}
  set TT : Finset ℕ := ((Finset.range 4).erase i).erase j
  have hTTcard : TT.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_range.2 hj4⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 hi4)]; simp
  have h2 : vectorSpan ℝ S ≤
      Submodule.span ℝ (↑(TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u)) : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right_ne ℝ (⟨i, hi4, rfl⟩ : u ∈ S)]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨⟨m, hm4, rfl⟩, hxne⟩, rfl⟩
    have hmi : m ≠ i := fun h => hxne (h ▸ rfl)
    have hmj : m ≠ j := fun h => hxne (h ▸ hcol.symm)
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨m, Finset.mem_erase.2 ⟨hmj, Finset.mem_erase.2 ⟨hmi, Finset.mem_range.2 hm4⟩⟩, rfl⟩)
  have h3 : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 := by
    have hsp : Module.finrank ℝ (Submodule.span ℝ (↑(TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u))
      : Set V3)) ≤
        (TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u)).card := by
      simpa using finrank_span_le_card (R := ℝ) (M := V3) (↑(TT.image (fun k : ℕ => omegaListN V ul
        k -ᵥ u)) : Set V3)
    exact (Submodule.finrank_mono h2).trans (hsp.trans (Finset.card_image_le.trans hTTcard.le))
  have hdimS : affDim (convexHull ℝ S) = 3 := by
    have hlen4 : ul.length = 4 := hbar.1
    rw [rogers, hlen4] at hdim; exact hdim
  rw [affDim_convexHull, affDim_of_nonempty (⟨u, i, hi4, rfl⟩ : S.Nonempty)] at hdimS
  omega

/-- HOL `AFF_DIM_FINITE_UNION_LE` (`Rogers.hl:1657`). -/
theorem p2g_AFF_DIM_FINITE_UNION_LE (s t : Set V3) (hs : s.Finite) :
    affDim (s ∪ t) ≤ (Nat.card s : ℤ) + affDim t :=
  affDim_union_le s t hs

/-- HOL `GLTVHUM_concl` (pack_concl.hl:17-19). -/
theorem GLTVHUM_concl : ∀ (V : Set V3) (u0 p : V3), Packing V ∧ saturated V → u0 ∈ V →
    (p ∈ voronoiClosed V u0 ↔
      ∃ vl : List V3, barV V 3 vl ∧ p ∈ rogers V vl ∧ truncateSimplex 0 vl = [u0]) := by
  rintro V u0 p ⟨hP, hs⟩ hu0
  have hset := p2g_GLTVHUM_lemma1 V [u0] 0 hP hs (by omega) (p2g_barV_0 V hP u0 hu0) 3 (by omega)
    le_rfl
  rw [← p2g_VORONOI_LIST_SING V u0, hset]
  constructor
  · rintro ⟨_, ⟨vl, ⟨hb, ht⟩, rfl⟩, hpT⟩
    exact ⟨vl, hb, p2g_rogers_window V vl hb ▸ hpT, ht⟩
  · rintro ⟨vl, hb, hp, ht⟩
    exact ⟨_, ⟨vl, ⟨hb, ht⟩, rfl⟩, (p2g_rogers_window V vl hb).symm ▸ hp⟩

end Kepler.Text
end

/-! ### Section: `DuunhorOapvion` -/
noncomputable section
/-!
# Rogers Disjointness (`DUUNHOR_concl`) and Circumcenter Characterization (`OAPVION1..3`)

Proves that distinct Rogers simplices intersect in a coplanar set (`DUUNHOR_concl`,
`pack_concl.hl:21-22`) and characterizes the circumcenter and circumradius of a nonempty
affinely independent set (`OAPVION1_concl`, `OAPVION2_concl`, `OAPVION3_concl`).
-/


namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

private theorem range_union_Ico_image (f : ℕ → V3) {m : ℕ} (hm : m ≤ 4) :
    (Finset.range m).image f ∪ (Finset.Ico m 4).image f = (Finset.range 4).image f := by
  ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  exact ⟨by rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩) <;> exact ⟨j, by omega, h⟩,
    fun ⟨j, hj, h⟩ => if hjm : j < m then Or.inl ⟨j, hjm, h⟩ else Or.inr ⟨j, ⟨by omega, hj⟩, h⟩⟩

private theorem image_range_Ico_disjoint {f : ℕ → V3}
    (hinj : ∀ i < 4, ∀ j < 4, i ≠ j → f i ≠ f j) {m : ℕ} (_hm : m ≤ 4) :
    Disjoint ((Finset.range m).image f) ((Finset.Ico m 4).image f) := by
  refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx1
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hx2
  rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj
  exact hinj i (by omega) j hj.2 (by omega) hji.symm

private theorem early_completion_mem_hull {f g : ℕ → V3} {ss : V3 → ℝ} {w : V3} {i k : ℕ}
    (hi : i < k) (hk3 : k ≤ 3) (hpre : ∀ j < k, f j = g j)
    (hss0 : ∀ x ∈ (Finset.range 4).image f, 0 ≤ ss x)
    (hss1 : ∑ x ∈ (Finset.range 4).image f, ss x = 1)
    (hssw : ∑ x ∈ (Finset.range 4).image f, ss x • x = w)
    (hsum : ∑ x ∈ (Finset.range (i + 1)).image f, ss x = 1) :
    w ∈ convexHull ℝ ↑((Finset.range k).image g) := by
  classical
  set P := (Finset.range (i + 1)).image f
  set Q := (Finset.range 4).image f
  set Y := (Finset.range k).image g
  have hPQ : P ⊆ Q := Finset.image_subset_image (Finset.range_mono (by omega))
  have hPY : P ⊆ Y := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    have hjk : j < k := by rw [Finset.mem_range] at hj; omega
    exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjk, (hpre j hjk).symm⟩
  have h0 : ∑ y ∈ Q \ P, ss y = 0 := by linarith [Finset.sum_sdiff hPQ (f := ss)]
  have hcompl : ∀ z ∈ Q, z ∉ P → ss z = 0 := fun z hz1 hz2 =>
    (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hss0 y (Finset.mem_sdiff.1 hy).1).1 h0 z
      (Finset.mem_sdiff.2 ⟨hz1, hz2⟩)
  refine (p2g_mem_convexHull_finset (s := Y) (x := w)).2
    ⟨fun y => if y ∈ P then ss y else 0, ?_, ?_, ?_⟩
  · intro y _; dsimp only; split_ifs with hy
    · exact hss0 y (hPQ hy)
    · exact le_rfl
  · rw [← Finset.sum_subset hPY (fun x _ hx => by simp [hx])]
    simpa [Finset.sum_ite_mem, Finset.inter_self] using hsum
  · have h1 : ∑ x ∈ Y, (if x ∈ P then ss x else 0) • x = ∑ x ∈ P, ss x • x := by
      rw [← Finset.sum_subset hPY (fun x _ hx => by simp [hx])]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
    have h2 : ∑ x ∈ P, ss x • x = ∑ x ∈ Q, ss x • x :=
      Finset.sum_subset hPQ fun x hx1 hx2 => by rw [hcompl x hx1 hx2, zero_smul]
    rw [h1, h2, hssw]

private theorem suffix_ray_mem_voronoi {V : Set V3} {ul : List V3} (hP : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) {m : ℕ} (_hm : m ≤ 3) {ss : V3 → ℝ}
    (hss0 : ∀ x ∈ (Finset.range 4).image (omegaListN V ul), 0 ≤ ss x)
    {A : ℝ} (hA : A < 1)
    (hsum : ∑ x ∈ (Finset.Ico m 4).image (omegaListN V ul), ss x = 1 - A) :
    (1 - A)⁻¹ • ∑ x ∈ (Finset.Ico m 4).image (omegaListN V ul), ss x • x
      ∈ voronoiList V (truncateSimplex m ul) := by
  set R := (Finset.Ico m 4).image (omegaListN V ul)
  have hsubV : (R : Set V3) ⊆ voronoiList V (truncateSimplex m ul) := by
    rintro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    exact p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN V ul 3 m j hP hs hul hj1 (by omega)
  have hRQ : R ⊆ (Finset.range 4).image (omegaListN V ul) :=
    Finset.image_subset_image fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  refine convexHull_min hsubV (p2g_CONVEX_VORONOI_LIST V (truncateSimplex m ul)) ?_
  refine p2g_mem_convexHull_finset.2 ⟨fun y => (1 - A)⁻¹ * ss y,
    fun y hy => mul_nonneg (inv_nonneg.2 (by linarith)) (hss0 y (hRQ hy)), ?_, ?_⟩
  · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ (by linarith)]
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => (smul_smul _ _ _).symm

-- The common Voronoi prefix determines the weights of its vertices.
private theorem rogers_prefix_weights_eq {V : Set V3} {ul vl : List V3} {k : ℕ}
    (hP : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hk4 : k < 4) :
    let fu := omegaListN V ul
    let fv := omegaListN V vl
    (∀ i < k, fu i = fv i ∧
      voronoiList V (truncateSimplex i ul) = voronoiList V (truncateSimplex i vl)) →
    (∀ i < 4, ∀ j < 4, i ≠ j → fu i ≠ fu j) →
    (∀ i < 4, ∀ j < 4, i ≠ j → fv i ≠ fv j) →
    ∀ {ss tt : V3 → ℝ} {w : V3},
      (∀ x ∈ (Finset.range 4).image fu, 0 ≤ ss x) →
      (∀ x ∈ (Finset.range 4).image fv, 0 ≤ tt x) →
      (∑ x ∈ (Finset.range 4).image fu, ss x = 1) →
      (∑ x ∈ (Finset.range 4).image fv, tt x = 1) →
      (∑ x ∈ (Finset.range 4).image fu, ss x • x = w) →
      (∑ x ∈ (Finset.range 4).image fv, tt x • x = w) →
      (∀ i < k, ∑ x ∈ (Finset.range (i + 1)).image fu, ss x ≠ 1) →
      (∀ i < k, ∑ x ∈ (Finset.range (i + 1)).image fv, tt x ≠ 1) →
      ∀ i < k, ss (fu i) = tt (fv i) := by
  classical
  intro fu fv hpre hinj hinjv ss tt w hss0 htt0 hss1 htt1 hssw httw hcovneg1 hcovneg2
  have h4u : ul.length = 4 := by simp [hul.1]
  intro i; induction i using Nat.strongRecOn with
  | ind n ih =>
    intro hi
    have hn4 : n < 4 := by omega
    have hp0 : fu n = fv n := (hpre n hi).1
    set Lu := (Finset.range (n + 1)).image fu; set Ru := (Finset.Ico (n + 1) 4).image fu
    set Lv := (Finset.range (n + 1)).image fv; set Rv := (Finset.Ico (n + 1) 4).image fv
    have hdisjLu := image_range_Ico_disjoint hinj (m := n + 1) (by omega)
    have hdisjLv := image_range_Ico_disjoint hinjv (m := n + 1) (by omega)
    have hu4 := range_union_Ico_image fu (m := n + 1) (by omega)
    have hv4 := range_union_Ico_image fv (m := n + 1) (by omega)
    have hsplit : ∑ x ∈ (Finset.range 4).image fu, ss x = ∑ x ∈ Lu, ss x + ∑ x ∈ Ru, ss x :=
      by
      rw [← hu4, Finset.sum_union hdisjLu]
    have hsplit' : ∑ x ∈ (Finset.range 4).image fv, tt x = ∑ x ∈ Lv, tt x + ∑ x ∈ Rv, tt x :=
      by
      rw [← hv4, Finset.sum_union hdisjLv]
    have hlt1 : ∑ x ∈ Lu, ss x < 1 := by
      have hle : ∑ x ∈ Lu, ss x ≤ 1 := by
        rw [← hss1]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_image (Finset.range_mono (by omega))) (fun x hx _ => hss0 x hx)
      exact lt_of_le_of_ne hle (hcovneg1 n hi)
    have hlt1' : ∑ x ∈ Lv, tt x < 1 := by
      have hle : ∑ x ∈ Lv, tt x ≤ 1 := by
        rw [← htt1]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_image (Finset.range_mono (by omega))) (fun x hx _ => htt0 x hx)
      exact lt_of_le_of_ne hle (hcovneg2 n hi)
    have hpIn := suffix_ray_mem_voronoi hP hs hul (m := n + 1) (by omega) hss0 hlt1 (by
      linarith)
    have hqIn := suffix_ray_mem_voronoi hP hs hvl (m := n + 1) (by omega) htt0 hlt1' (by
      linarith)
    obtain ⟨Fu, hFuFac, hFuEq, -⟩ := p2g_OMEGA_LIST_N_IN_FACET V ul 3 n hP hs hul (by omega)
    obtain ⟨Fv, hFvFac, hFvEq, -⟩ := p2g_OMEGA_LIST_N_IN_FACET V vl 3 n hP hs hvl (by omega)
    have hPpoly : polyhedron (voronoiList V (truncateSimplex n ul)) :=
      p2g_POLYHEDRON_VORONOI_LIST V (truncateSimplex n ul) hP hs
        ((p2g_SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul n (by omega)).trans (p2g_BARV_SUBSET V 3
          ul hul))
    have hp0not : fu n ∉ voronoiList V (truncateSimplex (n + 1) ul) ∪
        voronoiList V (truncateSimplex (n + 1) vl) := by
      rintro (h | h)
      · exact hinj (n + 1) (by omega) n hn4 (by omega) (p2g_OMEGA_LIST_N_EQ V ul n h)
      · rw [hp0] at h
        exact hinjv (n + 1) (by omega) n hn4 (by omega) (p2g_OMEGA_LIST_N_EQ V vl n h)
    have hLuEq : Lu = Lv := by
      ext z; simp only [Lu, Lv, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j (by omega)).1.symm.trans h⟩,
        fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j (by omega)).1.trans h⟩⟩
    have hp0Lu : fu n ∈ Lu := Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
    have hp0Lv : fv n ∈ Lv := Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
    have hEquiv : ∀ x ∈ Lv, x ≠ fv n → ss x = tt x := fun x hx hx0 => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have hjr := Finset.mem_range.1 hj
      have hjn : j ≠ n := fun h => hx0 (by rw [h])
      rw [← (hpre j (by omega)).1, ih j (by omega) (by omega), (hpre j (by omega)).1]
    have hEraseEq : Lu.erase (fu n) = Lv.erase (fv n) := by rw [hLuEq, hp0]
    have hDELnum : ∑ x ∈ Lu.erase (fu n), ss x = ∑ x ∈ Lv.erase (fv n), tt x := by
      rw [hEraseEq]; exact Finset.sum_congr rfl fun x hx =>
        hEquiv x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
    have hDELv' : ∑ x ∈ Lu.erase (fu n), ss x • x = ∑ x ∈ Lv.erase (fv n), tt x • x := by
      rw [hEraseEq]; exact Finset.sum_congr rfl fun x hx =>
        congrArg (· • x) (hEquiv x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1)
    have hSAe := (Finset.sum_erase_add _ (fun x => ss x) hp0Lu).symm
    have hSBe := (Finset.sum_erase_add _ (fun x => tt x) hp0Lv).symm
    have hSAw := (Finset.sum_erase_add _ (fun x => ss x • x) hp0Lu).symm
    have hSBw := (Finset.sum_erase_add _ (fun x => tt x • x) hp0Lv).symm
    have hcore : ss (fu n) • fu n + ∑ x ∈ Ru, ss x • x =
        tt (fu n) • fu n + ∑ x ∈ Rv, tt x • x := by
      have hw : ∑ x ∈ (Finset.range 4).image fu, ss x • x =
          ∑ x ∈ (Finset.range 4).image fv, tt x • x := hssw.trans httw.symm
      rw [← hu4, Finset.sum_union hdisjLu, ← hv4, Finset.sum_union hdisjLv,
        hSAw, hSBw, show tt (fv n) • fv n = tt (fu n) • fu n by rw [hp0]] at hw
      linear_combination (norm := module) hw - hDELv'
    have hst := p2g_ODIGPXU (voronoiList V (truncateSimplex n ul))
      (voronoiList V (truncateSimplex (n + 1) ul))
      (voronoiList V (truncateSimplex (n + 1) vl)) (fu n)
      ((1 - ∑ x ∈ Lu, ss x)⁻¹ • ∑ x ∈ Ru, ss x • x)
      ((1 - ∑ x ∈ Lv, tt x)⁻¹ • ∑ x ∈ Rv, tt x • x)
      (1 - ∑ x ∈ Lu, ss x) (1 - ∑ x ∈ Lv, tt x)
      hPpoly (p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 n hul (by omega)) hp0not
      (hFuEq.symm ▸ hFuFac) ((hpre n hi).2.symm ▸ hFvEq.symm ▸ hFvFac)
      hpIn hqIn (by linarith) (by linarith) (by
        rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul,
          smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
        have h1 : 1 - (1 - ∑ x ∈ Lu, ss x) = ss (fu n) + ∑ x ∈ Lu.erase (fu n), ss x := by
          linarith
        have h2 : 1 - (1 - ∑ x ∈ Lv, tt x) = tt (fu n) + ∑ x ∈ Lv.erase (fv n), tt x := by
          rw [hSBe, hp0]; ring
        rw [h1, h2, add_smul, add_smul, hDELnum]
        linear_combination (norm := module) hcore)
    linarith [hSAe, hSBe, hDELnum]

-- Intersections lie in the hull of the shared vertices and the common Voronoi region.
private theorem rogers_overlap_in_prefix_hull {V : Set V3} {ul vl : List V3} {k : ℕ}
    (hP : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hdu : affDim (rogers V ul) = 3) (hdv : affDim (rogers V vl) = 3)
    (hk3 : k ≤ 3)
    (hpre : ∀ i < k, omegaListN V ul i = omegaListN V vl i ∧
      voronoiList V (truncateSimplex i ul) = voronoiList V (truncateSimplex i vl)) :
    ∀ w ∈ rogers V ul, w ∈ rogers V vl →
      w ∈ convexHull ℝ (↑((Finset.range k).image (omegaListN V ul)) ∪
        (voronoiList V (truncateSimplex k ul) ∩ voronoiList V (truncateSimplex k vl))) := by
  classical
  have h4u : ul.length = 4 := by simp [hul.1]
  have h4v : vl.length = 4 := by simp [hvl.1]
  let fu := omegaListN V ul
  let fv := omegaListN V vl
  change ∀ i < k, fu i = fv i ∧
    voronoiList V (truncateSimplex i ul) = voronoiList V (truncateSimplex i vl) at hpre
  -- §1 Index-image sets and injectivity.
  have hru : rogers V ul = convexHull ℝ ↑((Finset.range 4).image fu) := by
    unfold rogers; rw [h4u]; congr 1; ext x; simp [fu]
  have hrv : rogers V vl = convexHull ℝ ↑((Finset.range 4).image fv) := by
    unfold rogers; rw [h4v]; congr 1; ext x; simp [fv]
  have hinj : ∀ i < 4, ∀ j < 4, i ≠ j → fu i ≠ fu j :=
    fun i hi4 j hj4 hij => p2g_ROGERS_AFF_DIM_FULL V ul hul hdu i j hi4 hj4 hij
  have hinjv : ∀ i < 4, ∀ j < 4, i ≠ j → fv i ≠ fv j :=
    fun i hi4 j hj4 hij => p2g_ROGERS_AFF_DIM_FULL V vl hvl hdv i j hi4 hj4 hij
  intro w hwu hwv
  rw [hru] at hwu; rw [hrv] at hwv
  obtain ⟨ss, hss0, hss1, hssw⟩ := p2g_mem_convexHull_finset.1 hwu
  obtain ⟨tt, htt0, htt1, httw⟩ := p2g_mem_convexHull_finset.1 hwv
  by_cases hcov : ∃ i < k, (∑ y ∈ (Finset.range (i + 1)).image fu, ss y = 1 ∨
      ∑ y ∈ (Finset.range (i + 1)).image fv, tt y = 1)
  · obtain ⟨i, hi, hsum | hsum⟩ := hcov
    · exact convexHull_mono Set.subset_union_left
        (early_completion_mem_hull hi hk3 (fun _ _ => rfl) hss0 hss1 hssw hsum)
    · exact convexHull_mono Set.subset_union_left
        (early_completion_mem_hull hi hk3 (fun j hj => (hpre j hj).1.symm) htt0 htt1 httw hsum)
  · have hcovneg1 : ∀ i < k, ∑ y ∈ (Finset.range (i + 1)).image fu, ss y ≠ 1 :=
      fun i hi h => hcov ⟨i, hi, Or.inl h⟩
    have hcovneg2 : ∀ i < k, ∑ y ∈ (Finset.range (i + 1)).image fv, tt y ≠ 1 :=
      fun i hi h => hcov ⟨i, hi, Or.inr h⟩
    have hss_tt : ∀ i < k, ss (fu i) = tt (fv i) :=
      rogers_prefix_weights_eq hP hs hul hvl (by omega) hpre hinj hinjv
        hss0 htt0 hss1 htt1 hssw httw hcovneg1 hcovneg2
    -- §2' Cover the suffix via normalized `p ∈ voronoiList trunc_k ul ∩ voronoiList trunc_k vl`.
    set Yu := (Finset.range k).image fu; set Ru := (Finset.Ico k 4).image fu
    set Yv := (Finset.range k).image fv; set Rv := (Finset.Ico k 4).image fv
    have hYeq : Yu = Yv := by
      ext z; simp only [Yu, Yv, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j hj).1.symm.trans h⟩,
        fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j hj).1.trans h⟩⟩
    have hptYv : ∀ x ∈ Yv, ss x = tt x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have hik := Finset.mem_range.1 hi
      rw [← (hpre i hik).1, hss_tt i hik, (hpre i hik).1]
    have hdisjU := image_range_Ico_disjoint hinj (m := k) (by omega)
    have hdisjV := image_range_Ico_disjoint hinjv (m := k) (by omega)
    have hu4b := range_union_Ico_image fu (m := k) (by omega)
    have hv4b := range_union_Ico_image fv (m := k) (by omega)
    have hvw2 : ∑ x ∈ (Finset.range 4).image fv, tt x • x = ∑ x ∈ Yv, tt x • x + ∑ x ∈ Rv, tt x •
      x := by
      rw [← hv4b, Finset.sum_union hdisjV]
    have hvt2 : ∑ x ∈ (Finset.range 4).image fv, tt x = ∑ x ∈ Yv, tt x + ∑ x ∈ Rv, tt x := by
      rw [← hv4b, Finset.sum_union hdisjV]
    have hust2 : ∑ x ∈ (Finset.range 4).image fu, ss x = ∑ x ∈ Yu, ss x + ∑ x ∈ Ru, ss x := by
      rw [← hu4b, Finset.sum_union hdisjU]
    have hEqGe : ∑ x ∈ Rv, tt x • x = ∑ x ∈ Ru, ss x • x := by
      have hYsum : ∑ x ∈ Yu, ss x • x = ∑ x ∈ Yv, tt x • x := by
        rw [hYeq]; exact Finset.sum_congr rfl fun x hx => congrArg (· • x) (hptYv x hx)
      have hw : ∑ x ∈ Yu, ss x • x + ∑ x ∈ Ru, ss x • x =
          ∑ x ∈ Yv, tt x • x + ∑ x ∈ Rv, tt x • x := by
        rw [← Finset.sum_union hdisjU, hu4b, ← Finset.sum_union hdisjV, hv4b]; exact hssw.trans
          httw.symm
      rw [hYsum] at hw; linear_combination (norm := module) hw.symm
    set A := ∑ x ∈ Yv, tt x
    have hgeRv : 0 ≤ ∑ x ∈ Rv, tt x := Finset.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact htt0 _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Finset.mem_Ico.1 hi).2, rfl⟩)
    have hAne : 1 - A ≠ 0 := by
      rcases k with _ | m
      · simp [A, Yv]
      · intro h; exact hcovneg2 m (by omega) (by linarith)
    have hAlt1 : A < 1 := lt_of_le_of_ne (by linarith) (fun h => hAne (by linarith))
    set p := (1 - A)⁻¹ • ∑ x ∈ Rv, tt x • x
    have hpXv : p ∈ voronoiList V (truncateSimplex k vl) :=
      suffix_ray_mem_voronoi hP hs hvl hk3 htt0 hAlt1 (by linarith)
    have hpXu : p ∈ voronoiList V (truncateSimplex k ul) := by
      change (1 - A)⁻¹ • ∑ x ∈ Rv, tt x • x ∈ _
      rw [hEqGe]
      have hYsumS : ∑ x ∈ Yu, ss x = A := by
        rw [hYeq]; exact Finset.sum_congr rfl fun x hx => hptYv x hx
      exact suffix_ray_mem_voronoi hP hs hul hk3 hss0 hAlt1 (by linarith)
    have hpXnotY : p ∉ Yu := by
      intro hcon; obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hcon
      have hik := Finset.mem_range.1 hi
      have hmem0 : fv i ∈ voronoiList V (truncateSimplex k vl) := by
        rw [← (hpre i hik).1, hix]; exact hpXv
      exact hinjv (i + 1) (by omega) i (by omega) (by omega)
        (p2g_OMEGA_LIST_N_EQ_GEN V vl 3 i k hP hs hvl hik hk3 hmem0)
    have hsubXX : (↑(Yu ∪ {p}) : Set V3) ⊆ ↑Yu ∪
        (voronoiList V (truncateSimplex k ul) ∩ voronoiList V (truncateSimplex k vl)) := by
      rw [Finset.coe_union, Finset.coe_singleton]
      rintro z (hz | rfl)
      · exact Or.inl hz
      · exact Or.inr ⟨hpXu, hpXv⟩
    refine convexHull_mono hsubXX ((p2g_mem_convexHull_finset (s := Yu ∪ {p}) (x := w)).2
      ⟨fun y => if y = p then 1 - A else tt y, ?_, ?_, ?_⟩)
    · intro y hy; dsimp only
      rcases Finset.mem_union.1 hy with hy | hy
      · have hyne : y ≠ p := fun h => hpXnotY (h ▸ hy)
        simp only [hyne, ↓reduceIte]
        rw [hYeq] at hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
        have hi' := Finset.mem_range.1 hi
        exact htt0 _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)
      · rw [Finset.mem_singleton.1 hy]; simp; linarith
    · have hdisj := (Finset.disjoint_singleton_left.2 hpXnotY).symm
      rw [Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [↓reduceIte]
      have hpt : ∑ x ∈ Yu, (if x = p then 1 - A else tt x) = A := by
        rw [hYeq]; exact Finset.sum_congr rfl fun x hx => by
          have hne : x ≠ p := fun h => hpXnotY (hYeq ▸ h ▸ hx); simp [hne]
      linarith
    · have hdisj := (Finset.disjoint_singleton_left.2 hpXnotY).symm
      rw [Finset.sum_union hdisj, Finset.sum_singleton]
      dsimp only
      simp only [↓reduceIte]
      have hpt : ∑ x ∈ Yu, (if x = p then 1 - A else tt x) • x = ∑ x ∈ Yv, tt x • x := by
        rw [hYeq]; exact Finset.sum_congr rfl fun x hx => by
          have hne : x ≠ p := fun h => hpXnotY (hYeq ▸ h ▸ hx); simp [hne]
      rw [hpt, smul_smul, mul_inv_cancel₀ hAne, one_smul, ← hvw2, httw]

/-- HOL `DUUNHOR_concl` (pack_concl.hl:21-23): distinct Rogers simplices
meet in a coplanar set. -/
theorem DUUNHOR_concl : ∀ (V : Set V3) (ul vl : List V3), Packing V → saturated V →
    barV V 3 ul → barV V 3 vl → rogers V ul ≠ rogers V vl →
    Coplanar (rogers V ul ∩ rogers V vl) := by
  rintro V ul vl hP hs hul hvl hne
  have h4u : ul.length = 4 := by simp [hul.1]
  have h4v : vl.length = 4 := by simp [hvl.1]
  by_cases hdu : affDim (rogers V ul) = 3; swap
  · exact Kepler.Geom.Coplanar.subset Set.inter_subset_left
      (p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by have := affDim_le_three (rogers V ul); omega))
  by_cases hdv : affDim (rogers V vl) = 3; swap
  · exact Kepler.Geom.Coplanar.subset Set.inter_subset_right
      (p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by have := affDim_le_three (rogers V vl); omega))
  classical
  set fu := omegaListN V ul; set fv := omegaListN V vl
  -- §0 Find the smallest divergence index `k < 4`.
  have hAne : ∃ j, j < 4 ∧ ¬(fu j = fv j ∧
      voronoiList V (truncateSimplex j ul) = voronoiList V (truncateSimplex j vl)) := by
    by_contra hall; push Not at hall; apply hne
    have himg : fu '' {j : ℕ | j < 4} = fv '' {j : ℕ | j < 4} := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hall j hj).1.symm.trans h⟩,
        fun ⟨j, hj, h⟩ => ⟨j, hj, (hall j hj).1.trans h⟩⟩
    unfold rogers; rw [h4u, h4v, himg]
  obtain ⟨k, hk4, hkA, hpre⟩ : ∃ k < 4,
      ¬(fu k = fv k ∧ voronoiList V (truncateSimplex k ul) = voronoiList V (truncateSimplex k vl)) ∧
      ∀ i < k, fu i = fv i ∧ voronoiList V (truncateSimplex i ul) = voronoiList V (truncateSimplex i
        vl) :=
    ⟨Nat.find hAne, (Nat.find_spec hAne).1, (Nat.find_spec hAne).2, fun i hi => by
      by_contra h; exact Nat.find_min hAne hi ⟨by have := (Nat.find_spec hAne).1; omega, h⟩⟩
  have hk3 : k ≤ 3 := by omega
  have hvk : voronoiList V (truncateSimplex k ul) ≠ voronoiList V (truncateSimplex k vl) := by
    intro hveq; refine hkA ⟨?_, hveq⟩
    rcases k with _ | m
    · rw [p2g_TRUNCATE_0_EQ_HEAD ul (by omega), p2g_TRUNCATE_0_EQ_HEAD vl (by omega),
        p2g_VORONOI_LIST_SING, p2g_VORONOI_LIST_SING] at hveq
      exact p2g_VORONOI_CLOSED_EQ_LEMMA V (hdV ul) (hdV vl) hP
        (p2g_BARV_SUBSET V 3 ul hul (p2g_HD_IN_SET_OF_LIST ul (by omega)))
        (p2g_BARV_SUBSET V 3 vl hvl (p2g_HD_IN_SET_OF_LIST vl (by omega))) hveq
    · change closestPoint (voronoiList V (truncateSimplex (m + 1) ul)) (fu m) =
        closestPoint (voronoiList V (truncateSimplex (m + 1) vl)) (fv m)
      rw [hveq, (hpre m (by omega)).1]
  have hcover := rogers_overlap_in_prefix_hull hP hs hul hvl hdu hdv hk3 hpre
  -- §3 Dimension finish: `affDim (rogers ul ∩ rogers vl) ≤ 2` implies `Coplanar`.
  rcases Set.eq_empty_or_nonempty (rogers V ul ∩ rogers V vl) with hInt0 | hIntne
  · exact p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by rw [hInt0, affDim_empty]; norm_num)
  have hdimX : affDim (voronoiList V (truncateSimplex k ul) ∩
      voronoiList V (truncateSimplex k vl)) ≤ 2 - (k : ℤ) := by
    rcases Nat.eq_zero_or_pos k with hk0 | kpos
    · rw [hk0]
      have hu0 := p2g_TRUNCATE_0_EQ_HEAD ul (by omega)
      have hv0 := p2g_TRUNCATE_0_EQ_HEAD vl (by omega)
      have hduv : hdV ul ≠ hdV vl := fun h => hvk (by rw [hk0, hu0, hv0, h])
      rw [hu0, hv0, p2g_VORONOI_LIST_SING, p2g_VORONOI_LIST_SING]
      by_cases hX0 : voronoiClosed V (hdV ul) ∩ voronoiClosed V (hdV vl) = ∅
      · rw [hX0, affDim_empty]; norm_num
      · refine (affDim_mono (p2g_INTER_VORONOI_SUBSET_BISECTOR V (hdV ul) (hdV vl)
            (p2g_BARV_SUBSET V 3 ul hul (p2g_HD_IN_SET_OF_LIST ul (by omega)))
            (p2g_BARV_SUBSET V 3 vl hvl (p2g_HD_IN_SET_OF_LIST vl (by omega))))
            (Set.ne_empty_iff_nonempty.mp hX0)).trans ?_
        rw [affDim_hyperplane (smul_ne_zero two_ne_zero (sub_ne_zero.2 hduv))]; omega
    · have hbarP := p2g_TRUNCATE_SIMPLEX_BARV V (k - 1) 3 ul hul (by omega)
      have hbarPv := p2g_TRUNCATE_SIMPLEX_BARV V (k - 1) 3 vl hvl (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      have hFuFace : FacetOf (voronoiList V (truncateSimplex k ul))
          (voronoiList V (truncateSimplex (k - 1) ul)) :=
        (p2g_IDBEZAL V _ (k - 1) _ hs hP hbarP (by omega)).2
          ⟨truncateSimplex k ul, rfl, hk1 ▸ p2g_TRUNCATE_SIMPLEX_BARV V k 3 ul hul (by omega),
            p2g_TRUNCATE_TRUNCATE_SIMPLEX ul (k - 1) k (by omega) (by omega)⟩
      have hFvFace : FacetOf (voronoiList V (truncateSimplex k vl))
          (voronoiList V (truncateSimplex (k - 1) ul)) := by
        rw [(hpre (k - 1) (by omega)).2]
        exact (p2g_IDBEZAL V _ (k - 1) _ hs hP hbarPv (by omega)).2
          ⟨truncateSimplex k vl, rfl, hk1 ▸ p2g_TRUNCATE_SIMPLEX_BARV V k 3 vl hvl (by omega),
            p2g_TRUNCATE_TRUNCATE_SIMPLEX vl (k - 1) k (by omega) (by omega)⟩
      have hXface : FaceOf (voronoiList V (truncateSimplex k ul) ∩
          voronoiList V (truncateSimplex k vl)) (voronoiList V (truncateSimplex k ul)) :=
        (faceOf_face hFuFace.1).2 ⟨faceOf_inter hFuFace.1 hFvFace.1, Set.inter_subset_left⟩
      have hXne : voronoiList V (truncateSimplex k ul) ∩
          voronoiList V (truncateSimplex k vl) ≠ voronoiList V (truncateSimplex k ul) := by
        intro hcon
        have hFF := faceOf_subset hFuFace.1 (hcon ▸ Set.inter_subset_right) hFvFace.1.1
        have := FACE_OF_AFF_DIM_LT (FaceOf.imp_convex hFvFace.1) hFF hvk
        linarith [hFuFace.2.2, hFvFace.2.2]
      have hPdim := p2g_AFF_DIM_VORONOI_LIST V (truncateSimplex (k - 1) ul) (k - 1) hbarP
      have := FACE_OF_AFF_DIM_LT (FaceOf.imp_convex hFuFace.1) hXface hXne
      have := hFuFace.2.2
      omega
  have hYcard' : (Nat.card (((Finset.range k).image fu : Finset V3) : Set V3) : ℤ) ≤ (k : ℤ) := by
    have h1 : Nat.card (((Finset.range k).image fu : Finset V3) : Set V3) = ((Finset.range k).image
      fu).card :=
      Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
    rw [h1]; exact Nat.cast_le.2 (Finset.card_image_le.trans (by simp))
  have h1 := affDim_mono (fun w (hw : w ∈ rogers V ul ∩ rogers V vl) => hcover w hw.1 hw.2) hIntne
  rw [affDim_convexHull] at h1
  have h2 := affDim_union_le
    (((Finset.range k).image fu : Finset V3) : Set V3)
    (voronoiList V (truncateSimplex k ul) ∩ voronoiList V (truncateSimplex k vl))
    (Finset.finite_toSet _)
  exact p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by linarith)

/-- HOL `CIRCUMCENTER_LEMMA` (`Rogers.hl:3816`): a nonempty affinely independent
set has a unique equidistant point in its affine span, selected by `circumcenter`/`radV`. -/
private theorem circumcenterRadVUnique_p2 (S : Set V3) (hne : S.Nonempty)
    (hind : ¬affineDependent S) :
    ∃ q : V3, circumcenter S = q ∧ q ∈ (affineSpan ℝ S : Set V3) ∧
      (∀ z ∈ S, radV S = dist q z) ∧
      (∀ q' : V3, q' ∈ (affineSpan ℝ S : Set V3) →
        (∃ c : ℝ, ∀ z ∈ S, dist q' z = c) → q' = q) := by
  have : Nonempty ↥S := hne.to_subtype
  have hai : AffineIndependent ℝ (fun x : S => (x : V3)) := not_not.mp hind
  have : Finite ↥S := (finite_vectorSpan_iff_finite ℝ hai).mp inferInstance
  have hrange : Set.range (fun x : S => (x : V3)) = S := Subtype.range_coe
  obtain ⟨cs, ⟨hcmem, hcontains⟩, hcsuniq⟩ := hai.existsUnique_dist_eq
  rw [hrange] at hcmem hcontains
  have hdist' : ∀ z ∈ S, cs.radius = dist cs.center z := fun z hz => by
    rw [dist_comm]; exact (hcontains hz).symm
  have huniq : ∀ q' c', q' ∈ (affineSpan ℝ S : Set V3) → (∀ z ∈ S, dist q' z = c') → q' = cs.center
    :=
    fun q' c' hqm hc => congrArg EuclideanGeometry.Sphere.center
      (hcsuniq ⟨q', c'⟩ ⟨hrange.symm ▸ hqm, by
        rintro _ ⟨z, rfl⟩
        exact (dist_comm (z : V3) q').trans (hc z z.property)⟩)
  have hccp : circumcenter S = cs.center := by
    obtain ⟨hcpred1, c₀, hc₀⟩ := Classical.epsilon_spec
      (p := fun v : V3 => v ∈ (affineSpan ℝ S : Set V3) ∧ ∃ c : ℝ, ∀ z ∈ S, c = dist v z)
      ⟨cs.center, hcmem, cs.radius, hdist'⟩
    exact huniq _ c₀ hcpred1 fun z hz => (hc₀ z hz).symm
  have hrad : radV S = cs.radius := by
    obtain ⟨z0, hz0⟩ := hne
    have hspec : ∀ z ∈ S, radV S = dist (circumcenter S) z := Classical.epsilon_spec
      (p := fun c : ℝ => ∀ z ∈ S, c = dist (circumcenter S) z)
      ⟨cs.radius, fun z hz => hccp ▸ hdist' z hz⟩
    rw [hspec z0 hz0, hccp, dist_comm]; exact hcontains hz0
  exact ⟨cs.center, hccp, hcmem, fun z hz => hrad.trans (hdist' z hz),
    fun q' hqm' ⟨c', hc'⟩ => huniq q' c' hqm' hc'⟩

/-- HOL `OAPVION1_concl` (pack_concl.hl:35-36): the circumcenter lies on the affine hull. -/
theorem OAPVION1_concl : ∀ S : Set V3, S ≠ ∅ → ¬affineDependent S →
    circumcenter S ∈ (affineSpan ℝ S : Set V3) := fun S h1 h2 => by
  obtain ⟨q, hccp, hqm, -, -⟩ := circumcenterRadVUnique_p2 S (Set.ne_empty_iff_nonempty.mp h1) h2
  exact hccp ▸ hqm

/-- HOL `OAPVION2_concl` (pack_concl.hl:38-39): all points are at circumradius distance. -/
theorem OAPVION2_concl : ∀ S : Set V3, ¬affineDependent S →
    ∀ w ∈ S, radV S = dist (circumcenter S) w := fun S h2 w hw => by
  obtain ⟨q, hccp, -, hd, -⟩ := circumcenterRadVUnique_p2 S ⟨w, hw⟩ h2
  exact hccp ▸ hd w hw

/-- HOL `OAPVION3_concl` (pack_concl.hl:41-42): characterization of the circumcenter. -/
theorem OAPVION3_concl : ∀ S : Set V3, ¬affineDependent S →
    ∀ p : V3, p ∈ (affineSpan ℝ S : Set V3) → (∃ c : ℝ, ∀ w ∈ S, dist p w = c) →
      p = circumcenter S := fun S h2 p hspan hc => by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [AffineSubspace.span_empty] at hspan
  · obtain ⟨q, hccp, -, -, hu⟩ := circumcenterRadVUnique_p2 S hne h2
    exact (hu p hspan hc).trans hccp.symm

end Kepler.Text
end
