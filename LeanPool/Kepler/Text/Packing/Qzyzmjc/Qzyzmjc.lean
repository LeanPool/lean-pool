/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Qzyzmjc, Kizhltl
module

public import LeanPool.Kepler.Text.Packing.Grutoti.Capstone
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellCovering
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.GammaXBounds
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import LeanPool.Kepler.Text.Packing.MarchalCells.SmallestAngle
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.Voronoi.OmegaList

/-!
# Kepler.Text.Packing.Qzyzmjc.Qzyzmjc

Marchal-cell finiteness and ball-packing volume-sum identity `QZYZMJC`
(covering `ball 0 r` by Marchal cells up to an `O(r²)` boundary layer).

HOL provenance: `packing/QZYZMJC.hl`.
-/

@[expose] public section

/-! ### Section: `Qzyzmjc` -/
section
namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Private support chain (QZYZMJC.hl:43-496) -/

/-- HOL `mcell_set_2` (QZYZMJC.hl:43-58): `mcell_set` = the cells `mcell i V ul`
over `barV V 3` lists with `i <= 4` (the `i > 4` duplicates fold onto `mcell 4`
by `MCELL_EXPLICIT`). -/
private theorem mcellSet2 (V : Set V3) :
    mcellSet V = {X | ∃ i ul, X = mcell i V ul ∧ barV V 3 ul ∧ i ≤ 4} := by
  ext X
  simp only [mcellSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, ul, rfl, hb⟩
    rcases le_or_gt i 4 with hi | hi
    · exact ⟨i, ul, rfl, hb, hi⟩
    · refine ⟨4, ul, ?_, hb, le_refl 4⟩
      simp only [mcell, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
        show i ≠ 3 by omega, ↓reduceIte]
      rfl
  · rintro ⟨i, ul, rfl, hb, _hi⟩
    exact ⟨i, ul, rfl, hb⟩

/-- NEEDS: marchal2.hl:2231 `VORONOI_LIST_3_SINGLETON_EXPLICIT` — SHIM
(2026-09-19): the parallel PackingAuto12 olean HAS landed in this checkout,
so the private `_p16` copy discharges to
`Kepler.Text.PackingAuto12.VORONOI_LIST_3_SINGLETON_EXPLICIT`
(statement-identical; still `sorry`ed upstream in Auto12 — a documented
transitive shim, deleting the statement duplication; delete the copy at
merge when Auto12's giant lands). -/
private theorem voronoiList3SingletonExplicit_p16 (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ∃ a, voronoiList V ul = {a} ∧ a = circumcenter (ul.toFinset : Set V3) ∧
      hl ul = dist (hdV ul) a :=
  VORONOI_LIST_3_SINGLETON_EXPLICIT V ul _hp _hs _hb

/-- HOL `BARV_3_IMP_FINITE_lemma1` (QZYZMJC.hl:62-100): two list points of a
`barV V 3` simplex over a saturated packing are less than `4` apart (the
circumcenter of the simplex sees every list point at distance `< 2` by
saturatedness, so the diameter is `< 4`). -/
private theorem barV3ImpFinite1 {V : Set V3} {ul : List V3} {u v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (huv : {u, v} ⊆ (ul.toFinset : Set V3)) : dist u v < 4 := by
  obtain ⟨a, ha1, _ha2, _ha3⟩ := voronoiList3SingletonExplicit_p16 V ul hp hs hb
  have hamem : a ∈ voronoiList V ul := by rw [ha1]; exact rfl
  have key : ∀ s ∈ (ul.toFinset : Set V3), dist a s < 2 := by
    intro s hsmem
    obtain ⟨y, hyV, hyd⟩ := hs a
    have hmem : a ∈ ⋂₀ {voronoiClosed V w | w ∈ (ul.toFinset : Set V3)} := hamem
    have has : a ∈ voronoiClosed V s :=
      Set.mem_sInter.mp hmem (voronoiClosed V s) ⟨s, hsmem, rfl⟩
    have h1 : dist a s ≤ dist a y := by
      simpa only [voronoiClosed, Set.mem_ofPred_eq] using has y hyV
    calc dist a s ≤ dist a y := h1
      _ < 2 := hyd
  have hdu : dist a u < 2 := key u (huv (by simp))
  have hdv : dist a v < 2 := key v (huv (by simp))
  calc dist u v ≤ dist u a + dist a v := dist_triangle u a v
    _ < 4 := by rw [dist_comm u a]; linarith

/-- HOL `BARV_3_IMP_FINITE_lemma2` (QZYZMJC.hl:104-110): the whole list sits
in the radius-`4` ball around any of its points. -/
private theorem barV3ImpFinite2 {V : Set V3} {ul : List V3} {v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hv : v ∈ (ul.toFinset : Set V3)) :
    (ul.toFinset : Set V3) ⊆ Metric.ball v 4 := by
  intro s hsmem
  refine barV3ImpFinite1 hp hs hb ?_
  intro x hx
  rcases (by simpa using hx : x = s ∨ x = v) with hx1 | hx1
  · rw [hx1]
    exact hsmem
  · rw [hx1]
    exact hv

/-! ### p16q helpers for the QZYZMJC fill-in (2026-11-03 lane; all placed
before their first consumer, `p16q_` prefix, zero new imports) -/

/-- HOL `FINITE_SET_LIST_LEMMA` at length `4`: `4`-term lists drawn from a
finite point set form a finite set. -/
private theorem p16q_finite_lists4 {s : Set V3} (hfin : s.Finite) :
    {ul : List V3 | ∃ u0 : V3, u0 ∈ s ∧ ∃ u1 : V3, u1 ∈ s ∧ ∃ u2 : V3, u2 ∈ s ∧
      ∃ u3 : V3, u3 ∈ s ∧ ul = [u0, u1, u2, u3]}.Finite := by
  classical
  have hprod : ((s ×ˢ s) ×ˢ (s ×ˢ s)).Finite := (hfin.prod hfin).prod (hfin.prod hfin)
  have himg : ((fun q : (V3 × V3) × (V3 × V3) => [q.1.1, q.1.2, q.2.1, q.2.2]) ''
      ((s ×ˢ s) ×ˢ (s ×ˢ s))).Finite :=
    hprod.image (fun q : (V3 × V3) × (V3 × V3) => [q.1.1, q.1.2, q.2.1, q.2.2])
  refine Set.Finite.subset himg ?_
  rintro ul ⟨u0, h0, u1, h1, u2, h2, u3, h3, rfl⟩
  exact ⟨((u0, u1), (u2, u3)), ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, rfl⟩

/-- A `barV V 3` list rooted at `v` (via `truncateSimplex 0`) has head `v`
(`HD_TRUNCATE_SIMPLEX`, PackingAuto5). -/
private theorem p16q_hd_of_trunc0 {ul : List V3} {v : V3} (hlen : 1 ≤ ul.length)
    (htr : truncateSimplex 0 ul = [v]) : hdV ul = v := by
  have h1 := HD_TRUNCATE_SIMPLEX ul 0 hlen
  rw [htr] at h1
  have h2 : hdV [v] = v := by simp [hdV]
  rw [h2] at h1
  exact h1.symm

/-- The `barV V 3` lists rooted at `v` are finite: their points lie in
`V ∩ ball v 4` (`BARV_SUBSET` + `BARV_3_IMP_FINITE_lemma2`), so the list
family injects into the finite `4`-list family over that set. -/
private theorem p16q_rooted_lists_finite (V : Set V3) (v : V3) (hs : saturated V)
    (hp : Packing V) :
    {ul : List V3 | barV V 3 ul ∧ truncateSimplex 0 ul = [v]}.Finite := by
  refine Set.Finite.subset (p16q_finite_lists4 (KIUMVTC v 4 V hp)) ?_
  rintro ul ⟨hb, htr⟩
  have hlen4 : ul.length = 4 := hb.1
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  have hvsl : v ∈ (ul.toFinset : Set V3) := by
    refine (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul 0 (by omega)) ?_
    rw [htr]
    simp
  have hV := BARV_SUBSET V 3 ul hb
  have hB := barV3ImpFinite2 hp hs hb hvsl
  subst hul
  refine ⟨u0, ⟨hV (by simp), hB (by simp)⟩,
    u1, ⟨hV (by simp), hB (by simp)⟩,
    u2, ⟨hV (by simp), hB (by simp)⟩,
    u3, ⟨hV (by simp), hB (by simp)⟩, rfl⟩

/-- HOL `VOLUME_BALL` in `volume.real` form (`q ≥ 0`). -/
theorem p16_volume_ball_real {c : V3} {q : ℝ} (hq : 0 ≤ q) :
    volume.real (Metric.ball c q) = 4 * Real.pi / 3 * q ^ 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hq,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ Real.pi * 4 / 3)]
  ring

/-- A Rogers simplex has finite volume: it is the compact convex hull of a
finite point family (the `MEASURABLE_ROGERS` construction in PackingAuto12),
hence bounded, and `volume` is finite on bounded measurable sets. -/
private theorem p16q_rogers_vol_lt_top (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    volume (rogers V ul) < ⊤ := by
  have hcomp : IsCompact (rogers V ul) := by
    rw [rogers]
    exact Set.Finite.isCompact_convexHull ℝ
      (Set.Finite.image (fun j : ℕ => omegaListN V ul j) (Set.finite_lt_nat ul.length))
  exact hcomp.measure_lt_top

/-- DISCHARGED — HOL `MCELL_SET_NOT_EMPTY` (QZYZMJC.hl:137-496): a packing
point lies in a non-null Marchal cell.

Port of the HL refinement chain, by contradiction on the two-leaf case split:
either every candidate sliver `mcell i V ul` (`1 ≤ i ≤ 4`, root list
`truncateSimplex 0 ul = [v]`) is null — then each `rogers V ul ∩ ball v √2` is
null (volume monotonicity over the cell covering `SLTSTLO1` plus the
`mcell 0 = rogers DIFF ball` decomposition and `volume`-additivity on the
disjoint measurable split, with `hdV ul = v` from `HD_TRUNCATE_SIMPLEX`), so
`voronoi_closed V v ∩ ball v √2` is a finite union of nulls (GLTVHUM +
finiteness of the rooted-list family via KIUMVTC), so `ball v 1` is null
(packing: every other center is `≥ 2` away) — contradicting
`volume(ball v 1) = 4π/3 > 0`; or some sliver is non-null and it is the
witness cell: `mcell_set` membership is `mcellSet2`, and
`v ∈ V ∩ mcell i V ul` follows from LEPJBDJ (the non-null cell is nonempty)
plus `set_of_list (truncate_simplex 0 ul) = {v} ⊆ set_of_list
(truncate_simplex (i - 1) ul)` (TRUNCATE_SIMPLEX_SUBSET). -/
private theorem p16q_ball_sub_voronoi {V : Set V3} {v : V3} {r : ℝ}
    (hp : Packing V) (hv : v ∈ V) (hr : r ≤ 1) :
    Metric.ball v r ⊆ voronoiClosed V v := fun x hx w hw => by
  by_cases hwv : w = v
  · subst hwv; exact le_rfl
  · have hbx : dist x v < r := Metric.mem_ball.mp hx
    linarith [hp.dist_ge_two hw hv hwv, dist_triangle v x w, dist_comm v x, dist_comm v w]

private theorem mcellSetNotEmpty (V : Set V3) (v : V3) (hs : saturated V)
    (hp : Packing V) (hv : v ∈ V) :
    {X | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X} ≠ ∅ := by
  classical
  by_cases hall : ∀ (i : ℕ) (ul : List V3), 1 ≤ i → i ≤ 4 → barV V 3 ul →
      truncateSimplex 0 ul = [v] → nullSet (mcell i V ul)
  · -- Case 1: all candidate slivers null ⟹ ball v 1 null ⟹ contradiction
    exfalso
    have hsqrt2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    -- (a) each rooted Rogers simplex cut by ball v √2 is null
    have hnullR : ∀ ul, barV V 3 ul → truncateSimplex 0 ul = [v] →
        nullSet (rogers V ul ∩ Metric.ball v (Real.sqrt 2)) := by
      intro ul hb htr
      have hlen : ul.length = 4 := hb.1
      -- covering: rogers ⊆ ⋃_{i ∈ range 5} mcell i V ul (SLTSTLO1)
      have hcov : rogers V ul ⊆ ⋃ i ∈ (Finset.range 5 : Finset ℕ), mcell i V ul := by
        intro x hx
        obtain ⟨i, hi, hxm⟩ := SLTSTLO1 V ul x hs hp hb hx
        exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hxm
      -- the 1..4 subunion is null (hall)
      have hBnull : volume (⋃ i ∈ (((Finset.range 5).filter (fun i : ℕ => 1 ≤ i) : Finset ℕ) :
          Set ℕ), mcell i V ul) = 0 := by
        rw [MeasureTheory.measure_biUnion_null_iff (Set.Finite.countable
          ((Finset.range 5).filter (fun i : ℕ => 1 ≤ i)).finite_toSet)]
        intro i hi
        have hf := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
        exact hall i ul hf.2 (by have := Finset.mem_range.mp hf.1; omega) hb htr
      -- vol of the 5-cell union collapses to vol of the mcell 0 sliver
      have hAeq : volume (⋃ i ∈ (Finset.range 5 : Finset ℕ), mcell i V ul)
          = volume (mcell 0 V ul) := by
        refine le_antisymm ?_
          (measure_mono (fun x hx => Set.mem_biUnion
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by norm_num : (0:ℕ) < 5))) hx))
        have hsub : (⋃ i ∈ (Finset.range 5 : Finset ℕ), mcell i V ul)
            ⊆ mcell 0 V ul ∪ (⋃ i ∈ (((Finset.range 5).filter (fun i : ℕ => 1 ≤ i) :
              Finset ℕ) : Set ℕ), mcell i V ul) := by
          intro x hx
          rw [Set.mem_iUnion₂] at hx
          obtain ⟨i, hi, hxm⟩ := hx
          rcases Nat.eq_zero_or_pos i with hi0 | hi1
          · subst hi0
            exact Or.inl hxm
          · exact Or.inr (Set.mem_iUnion₂.mpr
              ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, hi1⟩), hxm⟩)
        calc volume (⋃ i ∈ (Finset.range 5 : Finset ℕ), mcell i V ul)
            ≤ volume (mcell 0 V ul) + volume (⋃ i ∈
                (((Finset.range 5).filter (fun i : ℕ => 1 ≤ i) : Finset ℕ) : Set ℕ),
                mcell i V ul) := (measure_mono hsub).trans (measure_union_le _ _)
          _ = volume (mcell 0 V ul) := by rw [hBnull, add_zero]
      -- the mcell 0 sliver is rogers minus the √2-ball around v
      have hhd : hdV ul = v := p16q_hd_of_trunc0 (by omega) htr
      have hm0 : mcell 0 V ul = rogers V ul \ Metric.ball v (Real.sqrt 2) := by
        have h0 : mcell 0 V ul = mcell0 V ul := by simp [mcell]
        rw [h0, mcell0, hhd]
      -- volumes: vol(rogers) ≤ vol(rogers \ ball v √2) ...
      have hvolle : volume (rogers V ul)
          ≤ volume (rogers V ul \ Metric.ball v (Real.sqrt 2)) := by
        calc volume (rogers V ul)
            ≤ volume (⋃ i ∈ (Finset.range 5 : Finset ℕ), mcell i V ul) :=
              measure_mono hcov
          _ = volume (mcell 0 V ul) := hAeq
          _ = volume (rogers V ul \ Metric.ball v (Real.sqrt 2)) := by rw [hm0]
      -- ... and vol(rogers) = vol(rogers ∩ ball) + vol(rogers \ ball) (additivity)
      have hmeasR : MeasurableSet (rogers V ul) := MEASURABLE_ROGERS V ul hs hp hb
      have hmeasB : MeasurableSet (Metric.ball v (Real.sqrt 2)) :=
        Metric.isOpen_ball.measurableSet
      have hsunion : rogers V ul ∩ Metric.ball v (Real.sqrt 2)
            ∪ (rogers V ul \ Metric.ball v (Real.sqrt 2)) = rogers V ul := by
        ext x; simp
      have hdisj : rogers V ul ∩ Metric.ball v (Real.sqrt 2)
            ∩ (rogers V ul \ Metric.ball v (Real.sqrt 2)) = ∅ := by
        ext x
        constructor
        · rintro ⟨⟨-, hb2⟩, -, hn2⟩
          exact hn2 hb2
        · exact fun h => absurd h (Set.notMem_empty x)
      have hun := measure_union_add_inter (μ := volume)
        (rogers V ul ∩ Metric.ball v (Real.sqrt 2)) (hmeasR.diff hmeasB)
      rw [hsunion, hdisj, measure_empty, add_zero] at hun
      -- real arithmetic forces vol(rogers ∩ ball) = 0
      have hXfin : volume (rogers V ul ∩ Metric.ball v (Real.sqrt 2)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
          (p16q_rogers_vol_lt_top V ul hs hp hb))
      have hYfin : volume (rogers V ul \ Metric.ball v (Real.sqrt 2)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
          (p16q_rogers_vol_lt_top V ul hs hp hb))
      have hre := congrArg ENNReal.toReal hun
      rw [ENNReal.toReal_add hXfin hYfin] at hre
      have hRfin : volume (rogers V ul) ≠ ⊤ :=
        ne_of_lt (p16q_rogers_vol_lt_top V ul hs hp hb)
      have hle := (ENNReal.toReal_le_toReal hRfin hYfin).mpr hvolle
      have hnpos : 0 ≤ (volume (rogers V ul ∩ Metric.ball v (Real.sqrt 2))).toReal :=
        ENNReal.toReal_nonneg
      have hX0 : (volume (rogers V ul ∩ Metric.ball v (Real.sqrt 2))).toReal = 0 := by
        linarith
      have hXeq0 : volume (rogers V ul ∩ Metric.ball v (Real.sqrt 2)) = 0 := by
        rcases eq_zero_or_pos (volume (rogers V ul ∩ Metric.ball v (Real.sqrt 2)))
          with h6 | h6
        · exact h6
        · exact absurd hX0 (by
            have hpos := ENNReal.toReal_pos (ne_of_gt h6) hXfin
            linarith)
      exact hXeq0
    -- (b) voronoiClosed V v ∩ ball v √2 is a finite union of such nulls
    have hnullVC : nullSet (voronoiClosed V v ∩ Metric.ball v (Real.sqrt 2)) := by
      have hcore := p16q_rooted_lists_finite V v hs hp
      have heq : voronoiClosed V v ∩ Metric.ball v (Real.sqrt 2)
          = ⋃ ul ∈ {ul : List V3 | barV V 3 ul ∧ truncateSimplex 0 ul = [v]},
              rogers V ul ∩ Metric.ball v (Real.sqrt 2) := by
        ext x
        rw [Set.mem_iUnion₂]
        constructor
        · rintro ⟨hxv, hxb⟩
          obtain ⟨ul, hb, hxr, htr⟩ := (GLTVHUM V v x ⟨hp, hs⟩ hv).mp hxv
          exact ⟨ul, ⟨hb, htr⟩, hxr, hxb⟩
        · rintro ⟨ul, ⟨hb, htr⟩, hxr, hxb⟩
          exact ⟨(GLTVHUM V v x ⟨hp, hs⟩ hv).mpr ⟨ul, hb, hxr, htr⟩, hxb⟩
      show volume (voronoiClosed V v ∩ Metric.ball v (Real.sqrt 2)) = 0
      rw [heq, MeasureTheory.measure_biUnion_null_iff hcore.countable]
      rintro ul ⟨hb, htr⟩
      exact hnullR ul hb htr
    -- (c) ball v 1 ⊆ voronoiClosed V v ∩ ball v √2, hence null
    have hsubB1 : Metric.ball v 1 ⊆ voronoiClosed V v ∩ Metric.ball v (Real.sqrt 2) := fun x hx =>
      ⟨p16q_ball_sub_voronoi hp hv le_rfl hx,
        Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx)
          ((Real.lt_sqrt zero_le_one).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)))⟩
    -- (d) ball v 1 is null but has volume 4π/3 > 0
    have hnullB1 : volume (Metric.ball v 1) = 0 :=
      measure_mono_null hsubB1 hnullVC
    have hrealB1 : volume.real (Metric.ball v 1) = 0 := by
      rw [Measure.real_def, hnullB1, ENNReal.toReal_zero]
    rw [p16_volume_ball_real (by norm_num : (0:ℝ) ≤ 1)] at hrealB1
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    linarith
  · -- Case 2: some candidate sliver is non-null — it is the witness
    obtain ⟨i, ul, hi1, hi4, hb, htr, hnull⟩ :
        ∃ i ul, 1 ≤ i ∧ i ≤ 4 ∧ barV V 3 ul ∧ truncateSimplex 0 ul = [v] ∧
          ¬nullSet (mcell i V ul) :=
      Classical.byContradiction fun hc =>
        hall fun i ul hi1 hi4 hb htr =>
          Classical.byContradiction fun hnn =>
            (hc ⟨i, ul, hi1, hi4, hb, htr, hnn⟩).elim
    have hlen4 : ul.length = 4 := hb.1
    have hcellset : mcell i V ul ∈ mcellSet V := by
      rw [mcellSet2 V]
      exact ⟨i, ul, rfl, hb, hi4⟩
    have hv1 : v ∈ V ∩ mcell i V ul := by
      have hne0 : mcell i V ul ≠ ∅ := fun hc => hnull (by rw [hc]; exact measure_empty)
      have hL := LEPJBDJ V ul i hs hp hb hi1 hi4 hne0
      rw [hL]
      have h0mem : v ∈ ((truncateSimplex 0 ul).toFinset : Set V3) := by rw [htr]; simp
      exact TRUNCATE_SIMPLEX_SUBSET ul (i - 1) 0 (by omega) (by omega) h0mem

    exact Set.nonempty_iff_ne_empty.mp ⟨mcell i V ul, hcellset, hnull, hv1⟩

/-! ## QZYZMJC (QZYZMJC.hl:36-39, 503-1108) -/


/-- Radiality shrinks to smaller radii: a radial set at radius `s` is radial at
any smaller radius, intersected with the smaller ball. -/
private theorem p16q_radial_shrink {x : V3} {C : Set V3} {s r : ℝ}
    (hs : radialNorm s x C) (hrle : r ≤ s) : radialNorm r x (C ∩ Metric.ball x r) := by
  refine ⟨fun u hu => hu.2, ?_⟩
  intro u hu t ht0 htr
  refine ⟨hs.2 u hu.1 t ht0 (lt_of_lt_of_le htr hrle), ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht0]
  exact htr

/-- setSum congruence (localized copy of the later `p16_setSumCongr`). -/
private theorem p16q_setSumCongr {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : setSum s f = setSum s g := by
  classical
  by_cases hs0 : s.Finite <;> simp only [setSum, hs0, ↓reduceDIte]
  exact Finset.sum_congr rfl fun a ha => h a (hs0.mem_toFinset.mp ha)

/-- setSum superset transfer. -/
private theorem p16q_setSum_superset_eq {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ)
    (hz : ∀ a ∈ t, a ∉ s → f a = 0) : setSum s f = setSum t f := by
  have hsplit : ∑ x ∈ ht.toFinset \ hs.toFinset, f x + ∑ x ∈ hs.toFinset, f x
      = ∑ x ∈ ht.toFinset, f x := Finset.sum_sdiff
      fun a ha => ht.mem_toFinset.mpr (hsub (hs.mem_toFinset.mp ha))
  have hzero : ∑ x ∈ ht.toFinset \ hs.toFinset, f x = 0 :=
    Finset.sum_eq_zero fun x hx =>
      hz x (ht.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)
        fun hcon => (Finset.mem_sdiff.mp hx).2 (hs.mem_toFinset.mpr hcon)
  simp only [setSum, hs, ht, ↓reduceDIte]
  linarith [hsplit, hzero]

/-- setSum scalar. -/
private theorem p16q_setSum_lmull {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ)
    (f : α → ℝ) : setSum s (fun x => c * f x) = c * setSum s f := by
  simp only [setSum, hs, ↓reduceDIte, Finset.mul_sum]

/-- The `volume.real` form of the a.e.-disjoint finite union identity. -/
private theorem p16q_vol_biUnion_finset_real {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → Set V3) (hm : ∀ i ∈ s, MeasurableSet (f i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (f i ∩ f j) = 0)
    (htop : ∀ i ∈ s, volume (f i) ≠ ⊤) :
    volume.real (⋃ i ∈ s, f i) = ∑ i ∈ s, volume.real (f i) := by
  have hd : Set.Pairwise (↑s) (Function.onFun (AEDisjoint volume) f) :=
    fun i hi j hj hij => hpair i hi j hj hij
  have hm' : ∀ i ∈ s, NullMeasurableSet (f i) volume := fun i hi => (hm i hi).nullMeasurableSet
  show (volume (⋃ i ∈ s, f i)).toReal = ∑ i ∈ s, (volume (f i)).toReal
  rw [MeasureTheory.measure_biUnion_finset₀ hd hm', ENNReal.toReal_sum htop]

/-- A ball has finite volume (localized copy of the later
`p16_volume_ball_lt_top`, hypothesis-free so it adds no linter noise). -/
private theorem p16q_ball_lt_top {c : V3} {q : ℝ} :
    volume (Metric.ball c q) < ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top

/-- DISCHARGED — HOL `QZYZMJC` (QZYZMJC.hl:503-1108, concl `QZYZMJC1_concl`
HL:36-39): the solid angles of the non-null Marchal cells around a packing
point sum to `4π`. Port of the HL refinement chain: the summation domain
`{X | mcell_set V X /\ v IN VX V X}` is rewritten to the non-null cells `S`
(`VX` of a null cell is empty by definition; `HDTFNFZ` identifies `VX V X`
with `V ∩ X` otherwise); `S` sits inside the finite set `F` of all mcell-set
cells containing `v` (pairs `(i, ul)`, `i ≤ 4`, over the finite `4`-lists
from `V ∩ ball v 4` — `KIUMVTC` + `BARV_3_EXPLICIT` + `BARV_SUBSET` +
`BARV_3_IMP_FINITE_lemma2` + `LEPJBDJ`/`LEPJBDJ_0` +
`SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`); `URRPHBZ2` + choice select a positive
radiality radius `f t` per cell, and the uniform small radius `r' ≤ f t`
(`min` of the finite image, nonemptiness by `MCELL_SET_NOT_EMPTY`) feeds
`sol_spec` through the radial-shrink lemma, so every summand is
`3 / r'^3 * vol(t ∩ ball v r')`; null cells contribute zero
(`p16q_setSum_superset_eq`), the sum collapses to
`(3/r'^3) * vol((⋃ F) ∩ ball v r')` (a.e.-disjointness of distinct cells by
`AJRIPQN` uniqueness + `MEASURABLE_MCELL`), and the covering
`ball v r' ⊆ voronoiClosed V v ⊆ ⋃ F` (`GLTVHUM` + `SLTSTLO1` + `LEPJBDJ`,
the `mcell 0` branch killed by `hdV ul = v` and `r' < 1 < √2`) makes the
union-meet-ball equal the ball, giving `(3/r'^3) * (4π/3 * r'^3) = 4π`.

Consumed sorried-in-tree giants (existing cone members, no new sources):
`URRPHBZ2`, `SLTSTLO1` (PackingAuto13), `LEPJBDJ`/`LEPJBDJ_0` internals
(PackingAuto11), `AJRIPQN` internals (PackingAuto17), `VORONOI_LIST_3_
SINGLETON_EXPLICIT` shim (PackingAuto12, via `mcellSetNotEmpty`'s port) —
same flow the discharged `KIZHLTL1`/`KIZHLTL2`/`KIZHLTL4` already consume.

DISCHARGES: PackingAuto2.QZYZMJC_concl (PackingAuto2.lean:803). -/
theorem QZYZMJC : ∀ (V : Set V3) (v : V3), saturated V → Packing V → v ∈ V →
    setSum {X | X ∈ mcellSet V ∧ v ∈ VX V X} (fun t => sol v t) = 4 * Real.pi := by
  classical
  intro V v hs hp hv
  -- Step A: rewrite the summation domain to the non-null cells around v
  have hAS : {X | X ∈ mcellSet V ∧ v ∈ VX V X}
      = {X | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hvx⟩
      by_cases hnull : nullSet X
      · exfalso
        simp only [VX, hnull, ↓reduceIte] at hvx
        exact absurd hvx (Set.notMem_empty v)
      · have hm' := hm
        rw [mcellSet2 V] at hm'
        obtain ⟨i, ul, rflX, hb, -⟩ := hm'
        rw [HDTFNFZ (V := V) (v := v) hs hp hb rflX hnull] at hvx
        exact ⟨hm, hnull, hvx⟩
    · rintro ⟨hm, hnn, hmem⟩
      have hm' := hm
      rw [mcellSet2 V] at hm'
      obtain ⟨i, ul, rflX, hb, -⟩ := hm'
      rw [HDTFNFZ (V := V) (v := v) hs hp hb rflX hnn]
      exact ⟨hm, hmem⟩
  rw [hAS]
  -- Step B: the ambient finite family F of cells containing v
  have hFfin : {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X}.Finite := by
    have hs4 : (V ∩ Metric.ball v 4).Finite := KIUMVTC v 4 V hp
    have hlistfin := p16q_finite_lists4 hs4
    have hI4 : ({i : ℕ | i ≤ 4} : Set ℕ).Finite := Set.finite_Iic 4
    have hpairs : ({p : ℕ × List V3 |
        p.1 ≤ 4 ∧ barV V 3 p.2 ∧ v ∈ V ∩ mcell p.1 V p.2} : Set (ℕ × List V3)).Finite := by
      refine Set.Finite.subset (hI4.prod hlistfin) ?_
      rintro ⟨i, ul⟩ hp
      simp only [Set.mem_ofPred_eq] at hp
      obtain ⟨hi4, hb, hvcell⟩ := hp
      have hlen4 : ul.length = 4 := hb.1
      obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
      have hvsl : v ∈ (ul.toFinset : Set V3) := by
        rcases Nat.eq_zero_or_pos i with hi0 | hi1
        · subst hi0
          rw [LEPJBDJ_0 V ul hs hp hb] at hvcell
          exact absurd hvcell (Set.notMem_empty v)
        · rw [LEPJBDJ V ul i hs hp hb hi1 (by omega)
            (Set.nonempty_iff_ne_empty.mp (Set.nonempty_of_mem hvcell.2))] at hvcell
          exact (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul (i - 1) (by omega)) hvcell
      have hV := BARV_SUBSET V 3 ul hb
      have hB := barV3ImpFinite2 hp hs hb hvsl
      subst hul
      exact ⟨hi4, u0, ⟨hV (by simp), hB (by simp)⟩,
        u1, ⟨hV (by simp), hB (by simp)⟩,
        u2, ⟨hV (by simp), hB (by simp)⟩,
        u3, ⟨hV (by simp), hB (by simp)⟩, rfl⟩
    refine Set.Finite.subset
      (Set.Finite.image (fun p : ℕ × List V3 => mcell p.1 V p.2) hpairs) ?_
    rintro X ⟨hm, hvX⟩
    have hm' := hm
    rw [mcellSet2 V] at hm'
    obtain ⟨i, ul, rfl, hb, hi4⟩ := hm'
    exact ⟨(i, ul), ⟨hi4, hb, hvX⟩, rfl⟩
  have hSfin : {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X}.Finite :=
    hFfin.subset (fun X hX => ⟨hX.1, hX.2.2⟩)
  -- Step C: SKOLEM choice of a radiality radius per cell (URRPHBZ2)
  have hsk : ∀ X : Set V3, ∃ c : ℝ, X ∈ {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧
      v ∈ V ∩ X} → 0 < c ∧ radialNorm c v (X ∩ Metric.ball v c) := by
    intro X
    by_cases hX : X ∈ {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X}
    · have hXm := hX.1
      rw [mcellSet2 V] at hXm
      obtain ⟨i, ul, rfl, hb, -⟩ := hXm
      obtain ⟨c, hc0, hcr⟩ := URRPHBZ2 V ul i v hs hp hb hv
      exact ⟨c, fun _ => ⟨hc0, hcr⟩⟩
    · exact ⟨1, fun hn => absurd hn hX⟩
  choose f hf using hsk
  -- Step E: uniform small radius r' (nonemptiness: mcellSetNotEmpty)
  have hneS : {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X} ≠ ∅ :=
    mcellSetNotEmpty V v hs hp hv
  obtain ⟨r₀, hr₀pos, hr₀min⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ X ∈
      {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X}, r₀ ≤ f X := by
    have hne : ((hFfin.toFinset.filter fun X : Set V3 =>
        X ∈ {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X} : Finset (Set V3))).Nonempty :=
          by
      obtain ⟨X, hXS⟩ := Set.nonempty_iff_ne_empty.mpr hneS
      exact ⟨X, Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset hFfin).mpr ⟨hXS.1, hXS.2.2⟩, hXS⟩⟩
    have himg : (((hFfin.toFinset.filter fun X : Set V3 =>
        X ∈ {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X}).image f : Finset ℝ)).Nonempty :=
          by
      obtain ⟨X, hXm⟩ := hne
      exact ⟨f X, Finset.mem_image_of_mem f hXm⟩
    refine ⟨Finset.min' _ himg, ?_, ?_⟩
    · obtain ⟨X, hXp, hfX⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
      rw [← hfX]
      exact (hf X (Finset.mem_filter.mp hXp).2).1
    · intro Y hYS
      exact Finset.min'_le _ _
        (Finset.mem_image_of_mem f
          (Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset hFfin).mpr ⟨hYS.1, hYS.2.2⟩, hYS⟩))
  set r' := min r₀ (1 / 2) with hr'def
  have hr'pos : 0 < r' := lt_min hr₀pos (by norm_num)
  have hr'lt1 : r' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr'ne : r' ≠ 0 := ne_of_gt hr'pos
  have hr'min : ∀ X ∈ {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X},
      r' ≤ f X := fun X hX => le_trans (min_le_left _ _) (hr₀min X hX)
  -- Step D: sol v t is the scaled truncated volume of t
  have hsol : ∀ t ∈ {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X},
      sol v t = 3 / r' ^ 3 * volume.real (t ∩ Metric.ball v r') := by
    intro t ht
    obtain ⟨hc0, hcr⟩ := hf t ht
    have hshr := p16q_radial_shrink hcr (hr'min t ht)
    have heq : (t ∩ Metric.ball v (f t)) ∩ Metric.ball v r' = t ∩ Metric.ball v r' := by
      ext x
      constructor
      · rintro ⟨⟨hxt, -⟩, hx2⟩
        exact ⟨hxt, hx2⟩
      · rintro ⟨hxt, hx2⟩
        exact ⟨⟨hxt, by simpa using lt_of_lt_of_le (by simpa using hx2) (hr'min t ht)⟩,
          hx2⟩
    rw [heq] at hshr
    have hm' := ht.1
    rw [mcellSet2 V] at hm'
    obtain ⟨i, ul, rfl, hb, -⟩ := hm'
    have hmT : MeasurableSet (mcell i V ul ∩ Metric.ball v r') :=
      (MEASURABLE_MCELL V ul i hs hp hb).inter Metric.isOpen_ball.measurableSet
    rw [sol_spec hr'pos hmT hshr]
    ring
  -- Step D': transfer the sum from the non-null family S to the finite F,
  -- null cells contributing zero
  have hsum1 : setSum {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X}
        (fun t => sol v t)
      = setSum {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X}
          (fun t => 3 / r' ^ 3 * volume.real (t ∩ Metric.ball v r')) := by
    rw [p16q_setSumCongr (s := {X : Set V3 | X ∈ mcellSet V ∧ ¬nullSet X ∧ v ∈ V ∩ X})
      (f := fun t => sol v t)
      (g := fun t => 3 / r' ^ 3 * volume.real (t ∩ Metric.ball v r')) hsol]
    refine p16q_setSum_superset_eq hSfin hFfin (fun X hX => ⟨hX.1, hX.2.2⟩)
      (fun t => 3 / r' ^ 3 * volume.real (t ∩ Metric.ball v r')) ?_
    intro a haF hnaS
    obtain ⟨hma, hva⟩ := haF
    have hnull : nullSet a := by
      by_contra hnn
      exact absurd ⟨hma, hnn, hva⟩ hnaS
    have h0r : volume.real (a ∩ Metric.ball v r') = 0 := by
      rw [Measure.real_def, measure_mono_null Set.inter_subset_left hnull,
        ENNReal.toReal_zero]
    rw [h0r, mul_zero]
  -- Step G: scalar out; collapse the a.e.-disjoint finite union
  have hmeasF : ∀ t ∈ {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X}, MeasurableSet t := by
    intro t ht
    obtain ⟨hm, -⟩ := ht
    rw [mcellSet2 V] at hm
    obtain ⟨i, ul, rfl, hb, -⟩ := hm
    exact MEASURABLE_MCELL V ul i hs hp hb
  have htopF : ∀ t ∈ {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X},
      volume (t ∩ Metric.ball v r') ≠ ⊤ := fun t _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) p16q_ball_lt_top)
  have hpairF : ∀ a ∈ {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X},
      ∀ b ∈ {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X}, a ≠ b →
        volume ((a ∩ Metric.ball v r') ∩ (b ∩ Metric.ball v r')) = 0 := by
    intro a haF b hbF hne
    have hab : volume (a ∩ b) = 0 := by
      by_contra hpos
      obtain ⟨ha1, -⟩ := haF
      obtain ⟨hb1, -⟩ := hbF
      rw [mcellSet2 V] at ha1 hb1
      obtain ⟨i, ul, rfl, hba, hia⟩ := ha1
      obtain ⟨j, wl, rfl, hbw, hjb⟩ := hb1
      exact hne (AJRIPQN V ul wl i j hs hp hba hbw
        (by simp; omega) (by simp; omega) hpos).2
    exact measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) hab
  have hsumdef : setSum {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X}
        (fun t => volume.real (t ∩ Metric.ball v r'))
      = ∑ t ∈ hFfin.toFinset, volume.real (t ∩ Metric.ball v r') := by
    simp only [setSum, hFfin, ↓reduceDIte]
  -- Step I/J/K: the union of the cells meets the small ball in the whole ball
  have hcover : Metric.ball v r' ⊆
      ⋃₀ {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X} := by
    intro x hx
    have hbx : dist x v < r' := Metric.mem_ball.mp hx
    have hvc : x ∈ voronoiClosed V v := p16q_ball_sub_voronoi hp hv hr'lt1.le hx
    obtain ⟨ul, hb, hxr, htr⟩ := (GLTVHUM V v x ⟨hp, hs⟩ hv).mp hvc
    have hlen : ul.length = 4 := hb.1
    obtain ⟨i, hi4, hxm⟩ := SLTSTLO1 V ul x hs hp hb hxr
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0
      exfalso
      have hm0 : x ∈ rogers V ul \ Metric.ball (hdV ul) (Real.sqrt 2) := by
        simpa [mcell, mcell0] using hxm
      have hhd : hdV ul = v := p16q_hd_of_trunc0 (by omega) htr
      rw [hhd] at hm0
      obtain ⟨-, hxnb⟩ := hm0
      have hx2 : x ∈ Metric.ball v (Real.sqrt 2) := by
        simpa using lt_trans (lt_trans hbx hr'lt1)
          ((Real.lt_sqrt (by norm_num : (0:ℝ) ≤ (1:ℝ))).mpr
            (by norm_num : (1:ℝ) ^ 2 < 2))
      exact hxnb hx2
    · have hne0 : mcell i V ul ≠ ∅ := fun hc =>
        absurd hxm (by rw [hc]; exact Set.notMem_empty x)
      have hL := LEPJBDJ V ul i hs hp hb hi1 hi4 hne0
      have hmemv : v ∈ V ∩ mcell i V ul := by
        rw [hL]
        have h0mem : v ∈ ((truncateSimplex 0 ul).toFinset : Set V3) := by
          rw [htr]
          simp
        exact TRUNCATE_SIMPLEX_SUBSET ul (i - 1) 0 (by omega) (by omega) h0mem
      refine Set.mem_sUnion.mpr ⟨mcell i V ul, ⟨⟨i, ul, rfl, hb⟩, hmemv⟩, hxm⟩
  have hunion : ⋃ t ∈ hFfin.toFinset, t ∩ Metric.ball v r'
      = ⋃₀ {X : Set V3 | X ∈ mcellSet V ∧ v ∈ V ∩ X} ∩ Metric.ball v r' := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨T, hTF, hTx⟩
      exact ⟨⟨T, (Set.Finite.mem_toFinset hFfin).mp hTF, hTx.1⟩, hTx.2⟩
    · rintro ⟨⟨T, hTF, hTx⟩, hxb⟩
      exact ⟨T, (Set.Finite.mem_toFinset hFfin).mpr hTF, ⟨hTx, hxb⟩⟩
  -- Step L: final arithmetic
  rw [hsum1, p16q_setSum_lmull hFfin, hsumdef,
    ← p16q_vol_biUnion_finset_real (hFfin.toFinset)
      (fun t => t ∩ Metric.ball v r')
      (fun t ht => (hmeasF t ((Set.Finite.mem_toFinset hFfin).mp ht)).inter
        Metric.isOpen_ball.measurableSet)
      (fun a ha b hb hne =>
        hpairF a ((Set.Finite.mem_toFinset hFfin).mp ha) b
          ((Set.Finite.mem_toFinset hFfin).mp hb) hne)
      (fun t ht => htopF t ((Set.Finite.mem_toFinset hFfin).mp ht)),
    hunion, Set.inter_eq_right.mpr hcover,
    p16_volume_ball_real (le_of_lt hr'pos)]
  field_simp [hr'ne]


end Kepler.Text
end

/-! ### Section: `Kizhltl` -/
section
/-!
# Kepler.Text.Packing.Qzyzmjc.Kizhltl

Open Voronoi cell kit, almost-everywhere disjoint finite-union volume
identities, and the `KIZHLTL1`/`KIZHLTL2`/`KIZHLTL4` ball-sum theorems.

HOL provenance: `packing/KIZHLTL.hl`.
-/


namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Open Voronoi Cell Kit -/

/-- HOL `voronoi_open` (sphere.hl:304; pack1.hl:153). -/
def voronoiOpenP16 (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, w ≠ v → dist x v < dist x w}

private theorem p16_voronoi_in_ball {V : Set V3} {x v : V3} (hsat : saturated V)
    (hx : x ∈ voronoiOpenP16 V v) : dist x v < 2 := by
  obtain ⟨y, hyV, hyd⟩ := hsat x
  by_cases hyv : y = v
  · exact hyv ▸ hyd
  · exact (hx y hyV hyv).trans hyd

private theorem p16_open_voronoi (v : V3) (V : Set V3) (hV : Packing V) (hs : saturated V) :
    IsOpen (voronoiOpenP16 V v) := by
  classical
  rw [Metric.isOpen_iff]
  rintro x₀ hx₀
  have hD : dist x₀ v < 2 := p16_voronoi_in_ball hs hx₀
  set F : Set V3 := (V ∩ Metric.ball v 4) \ {v}
  have hFfin : F.Finite := (hV.finite_inter_ball (‖v‖ + 4)).subset fun w ⟨⟨hwS, hwb⟩, _⟩ => by
    refine ⟨hwS, Metric.mem_ball.2 ?_⟩
    have htri := dist_triangle 0 v w
    rw [dist_zero_right]; rw [Metric.mem_ball, dist_comm] at hwb
    simp only [dist_zero_left] at htri; linarith
  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ F, dist x₀ v + m ≤ dist x₀ w := by
    by_cases hFe : F = ∅
    · exact ⟨1, one_pos, fun w hw => (hFe ▸ hw).elim⟩
    · have hne : hFfin.toFinset.Nonempty := by
        obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hFe
        exact ⟨w, hFfin.mem_toFinset.mpr hw⟩
      have htne := hne.image (fun w => dist x₀ w - dist x₀ v)
      refine ⟨(hFfin.toFinset.image (fun w => dist x₀ w - dist x₀ v)).min' htne, ?_, ?_⟩
      · rcases Finset.mem_image.mp (Finset.min'_mem _ htne) with ⟨w₀, hw₀, hw₀eq⟩
        obtain ⟨⟨hwS, -⟩, hwv⟩ := hFfin.mem_toFinset.mp hw₀
        linarith [hx₀ w₀ hwS hwv]
      · intro w hw
        have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun w => dist x₀ w - dist x₀ v)
          (hFfin.mem_toFinset.mpr hw))
        linarith
  obtain ⟨m, hmpos, hmle⟩ := hmin
  refine ⟨min (m / 3) ((2 - dist x₀ v) / 3), lt_min (by linarith) (by linarith), fun y hy w hwS hwv
    => ?_⟩
  rw [Metric.mem_ball] at hy
  have hy1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 := lt_of_lt_of_le hy (min_le_right _ _)
  by_cases hwF : w ∈ F
  · linarith [hmle w hwF, dist_triangle x₀ y w, dist_triangle y x₀ v, dist_comm x₀ y]
  · have hw4 : (4 : ℝ) ≤ dist v w := by
      by_contra hc
      exact hwF ⟨⟨hwS, Metric.mem_ball.2 (by rw [dist_comm]; linarith)⟩, hwv⟩
    linarith [dist_triangle v y w, dist_triangle y x₀ v, dist_comm v y]

private theorem p16_tie_not_interior {V : Set V3} {v w x : V3} {ε : ℝ}
    (hpack : Packing V) (hv : v ∈ V) (hwV : w ∈ V) (hwv : w ≠ v)
    (htie : dist x w = dist x v) (hball : Metric.ball x ε ⊆ voronoiClosed V v) (hε : 0 < ε) :
    False := by
  have hd2 : (2 : ℝ) ≤ ‖v - w‖ := by simpa [dist_eq_norm] using hpack.dist_ge_two hv hwV hwv.symm
  set s : ℝ := ε / (2 * ‖v - w‖ ^ 2)
  have spos : 0 < s := by positivity
  set z : V3 := x - s • (v - w)
  have hzball : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, show z - x = -(s • (v - w)) by simp only [z]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos spos, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v - w‖ ^ 2)]
    exact mul_lt_mul_of_pos_left (by nlinarith) hε
  have hle : ‖z - v‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    have := hball hzball w hwV
    rw [dist_eq_norm, dist_eq_norm] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hkey : inner ℝ (x - v) (v - w) - inner ℝ (x - w) (v - w) = -‖v - w‖ ^ 2 := by
    rw [← inner_sub_left, show (x - v) - (x - w) = -(v - w) by abel,
      inner_neg_left, real_inner_self_eq_norm_sq]
  have hnormeq : ‖x - w‖ ^ 2 = ‖x - v‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, htie]
  have hzv : ‖z - v‖ ^ 2 = ‖x - v‖ ^ 2 - 2 * s * inner ℝ (x - v) (v - w) + s ^ 2 * ‖v - w‖ ^ 2 := by
    rw [show z - v = (x - v) - s • (v - w) by simp only [z]; abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hzw : ‖z - w‖ ^ 2 = ‖x - w‖ ^ 2 - 2 * s * inner ℝ (x - w) (v - w) + s ^ 2 * ‖v - w‖ ^ 2 := by
    rw [show z - w = (x - w) - s • (v - w) by simp only [z]; abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  nlinarith [mul_pos spos (show (0 : ℝ) < ‖v - w‖ ^ 2 by nlinarith)]

private theorem p16_volume_ball_lt_top (c : V3) (q : ℝ) : volume (Metric.ball c q) < ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top

private theorem p16_measure_voronoi_closed_open (V : Set V3) (v : V3)
    (hpack : Packing V) (hsat : saturated V) (hv : v ∈ V) :
    volume.real (voronoiClosed V v) = volume.real (voronoiOpenP16 V v) := by
  have hsub : voronoiOpenP16 V v ⊆ voronoiClosed V v := fun x hx w hw => by
    by_cases h : w = v
    · subst h; simp
    · exact (hx w hw h).le
  have hmeasO : MeasurableSet (voronoiOpenP16 V v) := (p16_open_voronoi v V hpack
    hsat).measurableSet
  have hclos : IsClosed (voronoiClosed V v) := CLOSED_VORONOI_CLOSED V v
  have hint : interior (voronoiClosed V v) ⊆ voronoiOpenP16 V v := fun x hx w hw hwv => by
    by_contra hcon
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    exact p16_tie_not_interior hpack hv hw hwv
      (le_antisymm (not_lt.mp hcon) (interior_subset hx w hw)) (hball.trans interior_subset) hε
  have hnull : volume (voronoiClosed V v \ voronoiOpenP16 V v) = 0 :=
    measure_mono_null (by
      rw [hclos.frontier_eq]; exact fun x ⟨hx1, hx2⟩ => ⟨hx1, fun hm => hx2 (hint hm)⟩)
      (Convex.addHaar_frontier volume (CONVEX_VORONOI_CLOSED V v))
  have hltO : volume (voronoiOpenP16 V v) < ⊤ :=
    (measure_mono (hsub.trans (VORONOI_BALL2 V v hsat))).trans_lt (p16_volume_ball_lt_top v 2)
  have hadd := measure_union_add_inter (μ := volume) (voronoiClosed V v \ voronoiOpenP16 V v) hmeasO
  rw [Set.sdiff_union_of_subset hsub, Set.sdiff_inter_self, measure_empty, add_zero, hnull,
    zero_add] at hadd
  simp only [Measure.real_def, hadd]

/-! ## a.e.-disjoint finite unions & hyperplane nullity -/

private theorem p16_ae_biUnion {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Set V3)
    (hm : ∀ i ∈ s, MeasurableSet (f i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (f i ∩ f j) = 0) :
    volume (⋃ i ∈ s, f i) = ∑ i ∈ s, volume (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hms : MeasurableSet (⋃ j ∈ s, f j) :=
      MeasurableSet.biUnion s.countable_toSet fun j hj => hm j (Finset.mem_insert_of_mem hj)
    have hnull : volume (f i ∩ ⋃ j ∈ s, f j) = 0 := by
      rw [Set.inter_iUnion₂, show (⋃ j ∈ s, f i ∩ f j) = ⋃ j ∈ (s : Set ι), (f i ∩ f j) from rfl,
        measure_biUnion_null_iff s.countable_toSet]
      exact fun j hj => hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun hc => hi (hc ▸ hj))
    have hadd := measure_union_add_inter (μ := volume) (f i) hms
    rw [hnull, add_zero] at hadd
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, hadd,
      ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk hjk => hpair j (Finset.mem_insert_of_mem hj) k
          (Finset.mem_insert_of_mem hk) hjk)]

private theorem p16_measure_setSum_image {α : Type} {S : Set α} (hS : S.Finite) (g : α → Set V3)
    (hm : ∀ t ∈ S, MeasurableSet (g t))
    (hginj : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b)
    (hd : ∀ a ∈ S, ∀ b ∈ S, g a ≠ g b → volume (g a ∩ g b) = 0)
    (htop : ∀ t ∈ S, volume (g t) ≠ ⊤) :
    volume.real (⋃₀ (g '' S)) = setSum S (fun t => volume.real (g t)) := by
  classical
  simp only [setSum, hS, ↓reduceDIte]
  rw [show ⋃₀ (g '' S) = ⋃ t ∈ hS.toFinset, g t by ext x; simp]
  have hae := p16_ae_biUnion hS.toFinset g
    (fun t ht => hm t (hS.mem_toFinset.mp ht))
    (fun a ha b hb hne => hd a (hS.mem_toFinset.mp ha) b (hS.mem_toFinset.mp hb)
      (fun hc => hne (hginj a (hS.mem_toFinset.mp ha) b (hS.mem_toFinset.mp hb) hc)))
  simpa only [Measure.real_def, hae] using
    ENNReal.toReal_sum (fun t ht => htop t (hS.mem_toFinset.mp ht))

private theorem p16_closed_voronoi_inter_null (V : Set V3) {s t : V3}
    (hs : s ∈ V) (ht : t ∈ V) (hne : s ≠ t) :
    volume (voronoiClosed V s ∩ voronoiClosed V t) = 0 := by
  set a : V3 := t - s
  set b : ℝ := (‖t‖ ^ 2 - ‖s‖ ^ 2) / 2
  have ha : a ≠ 0 := sub_ne_zero.mpr hne.symm
  have haa : (inner ℝ a a : ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  set p : V3 := (b / inner ℝ a a) • a
  have hpin : inner ℝ p a = b := by
    simp only [p, real_inner_smul_left, div_mul_cancel₀ b haa]
  set H : AffineSubspace ℝ V3 := AffineSubspace.mk' p (Submodule.span ℝ {a})ᗮ
  have hcoe : (H : Set V3) = {x : V3 | inner ℝ x a = b} := by
    ext x; simp only [H, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal,
      vsub_eq_sub, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have := hx a (Submodule.subset_span rfl)
      rw [inner_sub_right, real_inner_comm x a, real_inner_comm p a, hpin] at this; linarith
    · intro hx u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [real_inner_smul_left, inner_sub_right, real_inner_comm x a, real_inner_comm p a,
        hx, hpin, sub_self, mul_zero]
  have hneTop : H ≠ ⊤ := fun h => by
    have hx : p + a ∈ (H : Set V3) := h ▸ trivial
    rw [hcoe, Set.mem_ofPred_eq, inner_add_left, hpin] at hx; exact haa (by linarith)
  refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_)
    (hcoe ▸ Measure.addHaar_affineSubspace volume H hneTop)
  have hsq : ‖x - s‖ ^ 2 = ‖x - t‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, le_antisymm (hx1 t ht) (hx2 s hs)]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  simp only [a, b, Set.mem_ofPred_eq, inner_sub_right]; linarith

private theorem p16_mcell_cap4 (V : Set V3) (ul : List V3) (i : ℕ) :
    mcell i V ul = mcell (min i 4) V ul := by
  rcases lt_or_ge i 4 with h | h
  · rw [min_eq_left h.le]
  · rw [min_eq_right h, (MCELL_EXPLICIT i V ul).2.2.2.2 h, ← (MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl]

private theorem p16_setSumCongr {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : setSum s f = setSum s g := by
  classical
  by_cases hs : s.Finite
  · simp only [setSum, hs, ↓reduceDIte]
    exact Finset.sum_congr rfl fun a ha => h a (hs.mem_toFinset.mp ha)
  · simp only [setSum, hs, ↓reduceDIte]

/-! ## `KIZHLTL1` -/

/-- HOL `KIZHLTL1` (KIZHLTL.hl:46-279). -/
theorem KIZHLTL1 : ∀ V : Set V3, ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V →
    1 ≤ r →
    setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} volume.real +
        c * r ^ 2 ≤
      setSum (V ∩ Metric.ball 0 r) (fun u => volume.real (voronoiOpenP16 V u)) := by
  intro V
  by_cases hmain : saturated V ∧ Packing V
  · obtain ⟨hs, hp⟩ := hmain
    refine ⟨-((24 : ℝ) / 3) * Real.pi, fun r _ _ hr => ?_⟩
    classical
    have hr0 : (0 : ℝ) ≤ r := by linarith
    set S : Set (Set V3) := {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
    have hSfin : S.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
    have hmeas : ∀ X ∈ S, MeasurableSet X := fun X hX => by
      obtain ⟨i, ul, rfl, hb⟩ := hX.2; exact MEASURABLE_MCELL V ul i hs hp hb
    have hpair : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → volume (s ∩ t) = 0 := fun s hs' t ht' hne => by
      obtain ⟨i, ul, rfl, hb⟩ := hs'.2
      obtain ⟨i', ul', rfl, hb'⟩ := ht'.2
      by_contra hnn
      have hm : ∀ k : ℕ, min k 4 ∈ ({0, 1, 2, 3, 4} : Set ℕ) := fun k => by
        rcases Nat.lt_or_ge k 4 with h4 | h4
        · rw [min_eq_left h4.le]; simp; omega
        · rw [min_eq_right h4]; simp
      have hv : ¬nullSet (mcell (min i 4) V ul ∩ mcell (min i' 4) V ul') := by
        rw [← p16_mcell_cap4, ← p16_mcell_cap4]; exact hnn
      obtain ⟨_, heq⟩ := AJRIPQN V ul ul' (min i 4) (min i' 4) hs hp hb hb' (hm i) (hm i') hv
      exact hne (by rw [p16_mcell_cap4 V ul i, p16_mcell_cap4 V ul' i', heq])
    have hstepA : setSum S volume.real = volume.real (⋃₀ S) := by
      have h := p16_measure_setSum_image hSfin id hmeas (fun _ _ _ _ h => h) hpair
        (fun X hX => ((measure_mono hX.1).trans_lt (p16_volume_ball_lt_top 0 r)).ne)
      simpa using h.symm
    have hD1 : setSum S volume.real ≤ volume.real (Metric.ball (0 : V3) r) :=
      hstepA ▸ ENNReal.toReal_mono (p16_volume_ball_lt_top 0 r).ne
        (measure_mono fun x ⟨X, hX, hxX⟩ => hX.1 hxX)
    have hA : (V ∩ Metric.ball 0 r).Finite := hp.finite_inter_ball r
    have hC0 : setSum (V ∩ Metric.ball 0 r) (fun u => volume.real (voronoiOpenP16 V u)) =
        setSum (V ∩ Metric.ball 0 r) (fun u => volume.real (voronoiClosed V u)) :=
      p16_setSumCongr fun u hu => (p16_measure_voronoi_closed_open V u hp hs hu.1).symm
    have hC1 : volume.real (⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r))) =
        setSum (V ∩ Metric.ball 0 r) (fun u => volume.real (voronoiClosed V u)) :=
      p16_measure_setSum_image hA (voronoiClosed V)
        (fun t _ => (CLOSED_VORONOI_CLOSED V t).measurableSet)
        (fun a ha b _ hab => by
          have hm : a ∈ voronoiClosed V b := by
            rw [← hab]; exact fun w _ => by rw [dist_self]; exact dist_nonneg
          exact dist_eq_zero.mp (le_antisymm (by simpa using hm a ha.1) dist_nonneg))
        (fun a ha b hb hne => p16_closed_voronoi_inter_null V ha.1 hb.1 fun hc => hne (hc ▸ rfl))
        (fun t _ => ((measure_mono (VORONOI_BALL2 V t hs)).trans_lt
          (p16_volume_ball_lt_top t 2)).ne)
    have hC2sub : Metric.ball (0 : V3) (r - 2) ⊆
        ⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r)) := fun x hx => by
      obtain ⟨v, hvV, hxv⟩ := TIWWFYQ V x hp hs
      obtain ⟨y, hyV, hyd⟩ := hs x
      refine ⟨voronoiClosed V v, ⟨v, ⟨hvV, Metric.mem_ball.2 ?_⟩, rfl⟩, hxv⟩
      linarith [Metric.mem_ball.1 hx, hxv y hyV, dist_triangle v x 0, dist_comm v x]
    have hC2sub' : ⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r)) ⊆
        Metric.ball (0 : V3) (r + 2) := by
      rintro x ⟨_, ⟨u, hu, rfl⟩, hxY⟩
      obtain ⟨y, hyV, hyd⟩ := hs x
      exact Metric.mem_ball.2 (by
        linarith [Metric.mem_ball.1 hu.2, hxY y hyV, dist_triangle 0 u x,
          dist_comm u x, dist_comm u 0, dist_comm x 0])
    have hC2top : volume (⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r))) ≠ ⊤ :=
      ((measure_mono hC2sub').trans_lt (p16_volume_ball_lt_top 0 (r + 2))).ne
    have hC2 : volume.real (Metric.ball (0 : V3) (r - 2)) ≤
        volume.real (⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r))) :=
      ENNReal.toReal_mono hC2top (measure_mono hC2sub)
    rw [hC0, ← hC1]
    rcases lt_or_ge r 6 with h6 | h6
    · have hmono : Real.pi * r ^ 3 ≤ 6 * Real.pi * r ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (show (0:ℝ) ≤ 6 - r by linarith))
          (sq_nonneg r)]
      rw [p16_volume_ball_real hr0] at hD1
      linarith [measureReal_nonneg (μ := volume)
        (s := ⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r)))]
    · rw [p16_volume_ball_real hr0] at hD1
      rw [p16_volume_ball_real (by linarith : (0 : ℝ) ≤ r - 2)] at hC2
      have hexp : (r - 2) ^ 3 = r ^ 3 - 6 * r ^ 2 + 12 * r - 8 := by ring
      rw [hexp] at hC2
      nlinarith [Real.pi_pos]
  · exact ⟨0, fun _ hs' hp' _ => absurd ⟨hs', hp'⟩ hmain⟩

/-! ## `setSum` & Constant Helpers for `KIZHLTL2` / `KIZHLTL4` -/

private theorem p16_setSum_mono {α : Type*} {s : Set α} (hs : s.Finite) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : setSum s f ≤ setSum s g := by
  simp only [setSum, hs, ↓reduceDIte]
  exact Finset.sum_le_sum fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p16_setSum_le_of_subset {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ) (hnn : ∀ a ∈ t, 0 ≤ f a) :
    setSum s f ≤ setSum t f := by
  simp only [setSum, hs, ht, ↓reduceDIte]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => ht.mem_toFinset.mpr (hsub (hs.mem_toFinset.mp ha)))
    (fun a ha _ => hnn a (ht.mem_toFinset.mp ha))

private theorem p16_sol_nonneg (x : V3) (C : Set V3) : 0 ≤ sol x C := by
  unfold sol; split
  · rename_i h
    exact div_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)
      (pow_nonneg (Classical.choose_spec h).1.le 3)
  · exact le_rfl

private theorem p16_setSum_const {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = (Nat.card s : ℝ) * c := by
  simp only [setSum, hs, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s hs]

private theorem p16_setSum_fubini {α β : Type*} {B : Set α} {A : Set β}
    (hB : B.Finite) (hA : A.Finite) (f : α → β → ℝ) :
    setSum B (fun X => setSum A (fun u => f X u)) =
      setSum A (fun u => setSum B (fun X => f X u)) := by
  simp only [setSum, hB, hA, ↓reduceDIte]; exact Finset.sum_comm

private theorem p16_setSum_filter {α : Type*} {A : Set α} (hA : A.Finite)
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    setSum {u | u ∈ A ∧ P u} f = setSum A (fun u => if P u then f u else 0) := by
  have hfin : ({u | u ∈ A ∧ P u} : Set α).Finite := hA.subset fun _ hu => hu.1
  simp only [setSum, hfin, hA, ↓reduceDIte]
  rw [show hfin.toFinset = hA.toFinset.filter P by ext; simp, Finset.sum_filter]

private theorem p16_setSum_superset_eq {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ) (hz : ∀ a ∈ t, a ∉ s → f a = 0) :
    setSum s f = setSum t f := by
  simp only [setSum, hs, ht, ↓reduceDIte]
  exact Finset.sum_subset (fun a ha => ht.mem_toFinset.mpr (hsub (hs.mem_toFinset.mp ha)))
    fun a ha hns => hz a (ht.mem_toFinset.mp ha) (fun hc => hns (hs.mem_toFinset.mpr hc))

private theorem p16_setSum_lmull {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ) (f : α → ℝ) :
    setSum s (fun x => c * f x) = c * setSum s f := by
  simp only [setSum, hs, ↓reduceDIte, Finset.mul_sum]

private theorem p16_setSum_prod {A U : Set V3} (hA : A.Finite) (hU : U.Finite) (F : V3 × V3 → ℝ) :
    setSum (A ×ˢ U) F = setSum A (fun u => setSum U (fun v => F (u, v))) := by
  simp only [setSum, hA.prod hU, hA, hU, ↓reduceDIte, ← Set.Finite.toFinset_prod hA hU]
  exact Finset.sum_product _ _ _

private theorem p16_vx_finite (V X : Set V3) : (VX V X).Finite := by
  unfold VX; split
  · exact Set.finite_empty
  · simp only []; split
    · exact Set.finite_empty
    · exact Finset.finite_toSet _

private theorem p16_vx_sub {V : Set V3} (hs : saturated V) (hp : Packing V)
    {X : Set V3} (hm : X ∈ mcellSet V) : VX V X ⊆ V ∩ X := fun z hz => by
  obtain ⟨i, ul, hXm, hb⟩ := hm
  by_cases hnull : nullSet X
  · simp [VX, hnull] at hz
  · rwa [@HDTFNFZ V ul i z X hs hp hb hXm hnull] at hz

private theorem p16_tau0_pos : 0 < tau0 := by
  have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five, div_pow]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hsqrt5 : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have hkey : Real.arccos (1 / 3) < 2 * Real.pi / 5 := calc
    Real.arccos (1 / 3) < Real.arccos (Real.cos (2 * Real.pi / 5)) :=
      Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith) (by norm_num)
    _ = 2 * Real.pi / 5 := Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold tau0 sol0; linarith

private theorem p16_mm1_nonneg : 0 ≤ mm1 := by
  have hsol0 : 0 ≤ sol0 := by
    have h1 := Real.arccos_le_arccos (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num)
    rw [Real.arccos_eq_of_eq_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      Real.cos_pi_div_three.symm] at h1
    unfold sol0; linarith
  exact div_nonneg (mul_nonneg hsol0 (Real.sqrt_nonneg 8)) p16_tau0_pos.le

private theorem p16_mm2_nonneg : 0 ≤ mm2 := by
  have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).le
  have hval : Real.sqrt 3 / 2 = 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 := by
    rw [← Real.sin_pi_div_three, show Real.pi / 3 = 3 * (Real.pi / 9) by ring, Real.sin_three_mul]
  have hsq3 : (23 : ℝ) / 27 < Real.sqrt 3 / 2 := by
    have h46 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ ((46 : ℝ) / 27) ^ 2) (by norm_num : ((46
      : ℝ) / 27) ^ 2 < 3)
    rw [Real.sqrt_sq (by norm_num)] at h46; linarith
  have hge : (1 : ℝ) / 3 ≤ Real.sin (Real.pi / 9) := by
    by_contra hcon
    set s := Real.sin (Real.pi / 9)
    have hs1 : s < 1 / 3 := lt_of_not_ge hcon
    have hfac : 23 / 27 - (3 * s - 4 * s ^ 3) = (1 / 3 - s) * (3 - 4 * (s ^ 2 + s / 3 + 1 / 9)) :=
      by ring
    have hpos2 : 0 < (1 / 3 - s) * (3 - 4 * (s ^ 2 + s / 3 + 1 / 9)) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  have hkey : 7 * Real.pi / 18 ≤ Real.arccos (1 / 3) := by
    have h1 := Real.arccos_le_arccos (show (1 : ℝ) / 3 ≤ Real.cos (7 * Real.pi / 18) by
      rw [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]; exact
        hge)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
  unfold mm2 sol0
  exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg 2)) (by linarith [p16_tau0_pos])

/-! ## `KIZHLTL2` -/

/-- HOL `KIZHLTL2` (KIZHLTL.hl:285-527). -/
theorem KIZHLTL2 : ∀ V : Set V3, ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V →
    1 ≤ r →
    ((Nat.card ((V ∩ Metric.ball 0 r : Set V3)) : ℕ) : ℝ) * 8 * mm1 + c * r ^ 2 ≤
      (2 * mm1 / Real.pi) *
        setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} (totalSolid V) := by
  intro V
  by_cases hmain : saturated V ∧ Packing V
  · obtain ⟨hs, hp⟩ := hmain
    obtain ⟨C, hCB⟩ := PACKING_BALL_BOUNDARY V 0 0 8 hp
    refine ⟨(2 * mm1 / Real.pi) * (4 * Real.pi) * (-C), fun r _ _ hr => ?_⟩
    classical
    set B : Set (Set V3) := {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
    have hBfin : B.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
    have hA1fin : (V ∩ Metric.ball 0 r).Finite := hp.finite_inter_ball r
    have hA2fin : (V ∩ Metric.ball 0 (r - 8)).Finite := hp.finite_inter_ball (r - 8)
    have hA2sub : V ∩ Metric.ball 0 (r - 8) ⊆ V ∩ Metric.ball 0 r := fun u hu =>
      ⟨hu.1, Metric.mem_ball.2 (by linarith [Metric.mem_ball.1 hu.2])⟩
    have hcard : ((Nat.card ↑(V ∩ Metric.ball 0 r) - Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ)
      ≤
        C * r ^ 2 := by
      have hdiff : Nat.card ↑(V ∩ Metric.ball 0 r) - Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) =
          Nat.card ↑((V ∩ Metric.ball 0 r) \ (V ∩ Metric.ball 0 (r - 8))) := by
        have hsd := hA1fin.sdiff (t := V ∩ Metric.ball 0 (r - 8))
        have hsubF : hA2fin.toFinset ⊆ hA1fin.toFinset := fun a ha =>
          hA1fin.mem_toFinset.mpr (hA2sub (hA2fin.mem_toFinset.mp ha))
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
          Set.ncard_eq_toFinset_card _ hA1fin, Set.ncard_eq_toFinset_card _ hA2fin,
          Set.ncard_eq_toFinset_card _ hsd, Set.Finite.toFinset_sdiff hA1fin hA2fin hsd,
          Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr hsubF]
      rw [hdiff]; simpa using hCB r hr
    have e8set : ∀ u ∈ V ∩ Metric.ball 0 (r - 8),
        {X : Set V3 | X ∈ B ∧ u ∈ VX V X} = {X : Set V3 | X ∈ mcellSet V ∧ u ∈ VX V X} := by
      intro u hu; ext X; constructor
      · rintro ⟨hXB, huX⟩; exact ⟨hXB.2, huX⟩
      · rintro ⟨hXm, huX⟩
        refine ⟨⟨fun z hz => ?_, hXm⟩, huX⟩
        obtain ⟨p, hp4⟩ := MCELL_SUBSET_BALL_4 V X hp hs hXm
        exact Metric.mem_ball.2 (by
          linarith [Metric.mem_ball.1 (hp4 (p16_vx_sub hs hp hXm huX).2),
            Metric.mem_ball.1 (hp4 hz), Metric.mem_ball.1 hu.2,
            dist_triangle 0 u z, dist_triangle u p z, dist_comm u 0, dist_comm z 0, dist_comm p z])
    have hchain : ((Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) * (4 * Real.pi) ≤
        setSum B (totalSolid V) := by
      rw [← p16_setSum_const hA2fin (4 * Real.pi)]
      calc setSum (V ∩ Metric.ball 0 (r - 8)) (fun _ => 4 * Real.pi)
          = setSum (V ∩ Metric.ball 0 (r - 8))
              (fun u => setSum {X : Set V3 | X ∈ B ∧ u ∈ VX V X} (fun X => sol u X)) :=
            p16_setSumCongr fun u hu => by rw [e8set u hu, QZYZMJC V u hs hp hu.1]
        _ = setSum (V ∩ Metric.ball 0 (r - 8))
              (fun u => setSum B (fun X => if u ∈ VX V X then sol u X else 0)) :=
            p16_setSumCongr fun u _ => p16_setSum_filter hBfin _ _
        _ = setSum B (fun X => setSum (V ∩ Metric.ball 0 (r - 8))
              (fun u => if u ∈ VX V X then sol u X else 0)) :=
            (p16_setSum_fubini hBfin hA2fin _).symm
        _ = setSum B (fun X => setSum {u : V3 | u ∈ V ∩ Metric.ball 0 (r - 8) ∧ u ∈ VX V X}
              (fun u => sol u X)) :=
            p16_setSumCongr fun X _ => (p16_setSum_filter hA2fin _ _).symm
        _ ≤ setSum B (totalSolid V) :=
            p16_setSum_mono hBfin _ _ fun X _ => p16_setSum_le_of_subset
              (s := {u : V3 | u ∈ V ∩ Metric.ball 0 (r - 8) ∧ u ∈ VX V X})
              (hA2fin.subset fun _ hu => hu.1) (p16_vx_finite V X) (fun _ hu => hu.2)
              _ (fun u _ => p16_sol_nonneg u X)
    have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmm1 : 0 ≤ mm1 := p16_mm1_nonneg
    have hN2N1 : Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) ≤ Nat.card ↑(V ∩ Metric.ball 0 r) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact Set.ncard_le_ncard hA2sub hA1fin
    rw [Nat.cast_sub hN2N1] at hcard
    have hkeyeq : (2 * mm1 / Real.pi) * (4 * Real.pi) = 8 * mm1 := by field_simp; ring
    have h1 := mul_le_mul_of_nonneg_left hchain
      (div_nonneg (show (0 : ℝ) ≤ 2 * mm1 by linarith) Real.pi_pos.le)
    have h2 : (2 * mm1 / Real.pi) * (((Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) * (4 *
      Real.pi)) =
        ((Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) * 8 * mm1 := by field_simp; ring
    rw [h2] at h1
    rw [hkeyeq]
    nlinarith [mul_le_mul_of_nonneg_right (show ((Nat.card ↑(V ∩ Metric.ball 0 r) : ℕ) : ℝ) ≤
      ((Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) + C * r ^ 2 by linarith)
      (show (0 : ℝ) ≤ 8 * mm1 by linarith)]
  · exact ⟨0, fun _ hs' hp' _ => absurd ⟨hs', hp'⟩ hmain⟩

/-! ## `KIZHLTL4` -/

private theorem p16_epsilon_pair {e : Set V3} (h : ∃ p : V3 × V3, e = {p.1, p.2}) :
    {(Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).1,
      (Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).2} = e :=
  (Classical.epsilon_spec_aux inferInstance (fun w : V3 × V3 => e = {w.1, w.2}) h).symm

private noncomputable def p16_gammaE (V X : Set V3) (f : ℝ → ℝ) (e : Set V3) : ℝ :=
  if e ∈ edgeX V X then
    dihX V X ((Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).1,
      (Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).2) *
      f (hl [(Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).1,
        (Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).2])
  else 0

private theorem p16_radV_pair (u v : V3) : radV {u, v} = hl [u, v] := by
  unfold hl; congr 1; ext; simp

/-- HOL `KIZHLTL4` (KIZHLTL.hl:533-1032). -/
theorem KIZHLTL4 : ∀ V : Set V3, ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V →
    1 ≤ r →
    (8 * mm2 / Real.pi) *
        setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
          (fun X => setSum (edgeX V X) fun e =>
            let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
            if {q.1, q.2} ∈ edgeX V X then
              dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
            else 0)
      + c * r ^ 2 ≤
      8 * mm2 * setSum (V ∩ Metric.ball 0 r)
        (fun u => setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
          (fun v => lmfun (hl [u, v]))) := by
  intro V
  by_cases hmain : saturated V ∧ Packing V
  · obtain ⟨hs, hp⟩ := hmain
    refine ⟨0, fun r _ _ _ => ?_⟩
    classical
    set S1 : Set (Set V3) := {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
    set V1 : Set V3 := V ∩ Metric.ball 0 r
    set T1 : Set (Set V3) := {e : Set V3 | ∃ u ∈ V1, ∃ v ∈ V1, e = {u, v}}
    set T2 : Set (Set V3) :=
      {e : Set V3 | ∃ m ∈ V1, ∃ n ∈ V1, m ≠ n ∧ dist m n ≤ 2 * h0 ∧ e = {m, n}}
    have hS1fin : S1.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
    have hV1fin : V1.Finite := hp.finite_inter_ball r
    have hT1fin : T1.Finite := FINITE_SET_PRODUCT_KY_LEMMA V1 hV1fin
    have hT2sub : T2 ⊆ T1 := fun _ ⟨m, hm, n, hn, _, _, hme⟩ => ⟨m, hm, n, hn, hme⟩
    have hT2fin : T2.Finite := hT1fin.subset hT2sub
    have hEsubT1 : ∀ X ∈ S1, ∀ e ∈ edgeX V X, e ∈ T1 := fun X hX e ⟨u, v, huv, hu, hv, _⟩ => by
      have huVX := p16_vx_sub hs hp hX.2 hu
      have hvVX := p16_vx_sub hs hp hX.2 hv
      exact ⟨u, ⟨huVX.1, hX.1 huVX.2⟩, v, ⟨hvVX.1, hX.1 hvVX.2⟩, huv⟩
    have hstep12 : setSum S1 (fun X => setSum (edgeX V X) fun e =>
          let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
          if {q.1, q.2} ∈ edgeX V X then dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0) =
        setSum T1 (fun e => setSum {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) := by
      have h1 : setSum S1 (fun X => setSum (edgeX V X) fun e =>
            let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
            if {q.1, q.2} ∈ edgeX V X then dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0) =
          setSum S1 (fun X => setSum {e : Set V3 | e ∈ T1 ∧ e ∈ edgeX V X}
            (fun e => p16_gammaE V X lmfun e)) := p16_setSumCongr fun X hX => by
        nth_rw 1 [show edgeX V X = {e | e ∈ T1 ∧ e ∈ edgeX V X} by
          ext e; exact ⟨fun he => ⟨hEsubT1 X hX e he, he⟩, And.right⟩]
        refine p16_setSumCongr fun e he => ?_
        rcases he with ⟨_, he⟩
        obtain ⟨u, v, huv, _, _, _⟩ := id he
        have hguard : {(Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).1,
            (Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).2} ∈ edgeX V X :=
          (p16_epsilon_pair ⟨(u, v), huv⟩).symm ▸ he
        simp only [p16_gammaE, hguard, he, ↓reduceIte]
      rw [h1, p16_setSumCongr fun X _ => p16_setSum_filter hT1fin _ _,
        p16_setSum_fubini hS1fin hT1fin _,
        p16_setSumCongr fun e _ => (p16_setSum_filter hS1fin _ _).symm]
    have hstep3 : setSum T1 (fun e => setSum {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) =
        setSum T2 (fun e => setSum {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) := by
      refine (p16_setSum_superset_eq hT2fin hT1fin hT2sub _ fun e ⟨u, hu, v, hv, huv⟩ he2 =>
        ?_).symm
      have hfin : ({X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}).Finite := hS1fin.subset fun _ h => h.1
      simp only [setSum, hfin, ↓reduceDIte]
      refine Finset.sum_eq_zero fun X hX => ?_
      obtain ⟨_, hed⟩ := hfin.mem_toFinset.mp hX
      by_cases hcuv : u = v
      · obtain ⟨p, q, hpq, _, _, hpqne⟩ := hed
        rw [huv, hcuv] at hpq
        rcases Set.pair_eq_pair_iff.mp hpq with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · exact (hpqne (r1.symm.trans r2)).elim
        · exact (hpqne (r2.symm.trans r1)).elim
      · have hdist : 2 * h0 < dist u v := lt_of_not_ge fun hle => he2 ⟨u, hu, v, hv, hcuv, hle, huv⟩
        have hlE : hl [(Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).1,
            (Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).2] = dist u v / 2 := by
          rw [HL_2]
          rcases Set.pair_eq_pair_iff.mp ((p16_epsilon_pair ⟨(u, v), huv⟩).trans huv) with ⟨r1, r2⟩
            | ⟨r1, r2⟩
          · rw [r1, r2]
          · rw [r1, r2, dist_comm]
        simp only [p16_gammaE, hed, ↓reduceIte, hlE, lmfun, show ¬ dist u v / 2 ≤ h0 by linarith,
          mul_zero]
    have hstep4 : setSum T2 (fun e => setSum {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) ≤
        setSum T2 (fun e => setSum {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) :=
      p16_setSum_mono hT2fin _ _ fun e ⟨m, _, n, _, _, _, hme⟩ =>
        p16_setSum_le_of_subset (s := {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X})
          (t := {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X})
          (hS1fin.subset fun _ h => h.1) (FINITE_EDGE_X2 V e m n hp hs hme)
          (fun _ h => ⟨h.1.2, h.2⟩) _ fun X hX => by
            simp only [p16_gammaE, hX.2, ↓reduceIte]
            exact mul_nonneg (DIHX_RANGE V X _ _).1 (lmfun_pos_le _)
    have hstep5 : setSum T2 (fun e => setSum {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) =
        setSum T2 (fun e => 2 * Real.pi * lmfun (radV e)) :=
      p16_setSumCongr fun e ⟨m, hm, n, hn, hne, hdist, hme⟩ => by
        subst hme
        have hXfin := FINITE_EDGE_X2 V {m, n} m n hp hs rfl
        have hperX : ∀ X ∈ {X : Set V3 | X ∈ mcellSet V ∧ {m, n} ∈ edgeX V X},
            p16_gammaE V X lmfun {m, n} = lmfun (hl [m, n]) * dihX V X (m, n) := fun X ⟨hmset, hed⟩
              => by
          simp only [p16_gammaE, hed, ↓reduceIte]; rw [mul_comm]
          obtain ⟨p, q, hpq, _, _, _⟩ := id hed
          rcases Set.pair_eq_pair_iff.mp (p16_epsilon_pair (e := {m, n}) ⟨(p, q), hpq⟩) with
            ⟨r1, r2⟩ | ⟨r1, r2⟩
          · rw [r1, r2]
          · rw [r1, r2, DIHX_SYM V X m n hp hs hmset hed, HL_2, HL_2, dist_comm]
        rw [p16_setSumCongr hperX, p16_setSum_lmull hXfin,
          GRUTOTI V m n {m, n} hs hp hm.1 hn.1 hne
            (by rw [HL_2]; linarith [H0_LT_SQRT2, hdist]) rfl, p16_radV_pair]
        ring
    have hball_shift : ∀ {u v : V3}, u ∈ V1 → dist u v ≤ 2 * h0 →
        v ∈ Metric.ball 0 (r + 2 * h0) := fun {u v} hu hd =>
      Metric.mem_ball.2 (by
        linarith [Metric.mem_ball.1 hu.2, dist_triangle 0 u v, dist_comm u 0, dist_comm v 0])
    have hV2fin : (V ∩ Metric.ball 0 (r + 2 * h0)).Finite := hp.finite_inter_ball _
    set OPB : Set (V3 × V3) := {p | p.1 ∈ V1 ∧ p.2 ∈ V ∧ p.2 ≠ p.1 ∧ dist p.1 p.2 ≤ 2 * h0}
    have hOPB_eq : OPB = {p | p ∈ V1 ×ˢ (V ∩ Metric.ball 0 (r + 2 * h0)) ∧
        p.2 ≠ p.1 ∧ dist p.1 p.2 ≤ 2 * h0} := by
      ext p; exact ⟨fun h => ⟨⟨h.1, h.2.1, hball_shift h.1 h.2.2.2⟩, h.2.2⟩,
        fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
    have hOPB_fin : OPB.Finite := by
      rw [hOPB_eq]; exact (hV1fin.prod hV2fin).subset fun _ hp => hp.1
    have hfinalkey : 2 * setSum T2 (fun e => lmfun (radV e)) ≤
        setSum V1 (fun u => setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
          (fun v => lmfun (hl [u, v]))) := by
      rw [show T2 = {e | ∃ m ∈ V1, ∃ n ∈ V1, m ≠ n ∧ dist m n ≤ 2 * h0 ∧ e = {m, n}} from rfl,
        ← SUM_PAIR_2_SET (fun e => lmfun (radV e)) V1 (2 * h0) hV1fin]
      refine (p16_setSum_le_of_subset
        (s := {p : V3 × V3 | p.1 ∈ V1 ∧ p.2 ∈ V1 ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * h0}) (t := OPB)
        ((hV1fin.prod hV1fin).subset fun _ hp => ⟨hp.1, hp.2.1⟩) hOPB_fin
        (fun _ hp => ⟨hp.1, hp.2.1.1, hp.2.2.1.symm, hp.2.2.2⟩) _
        (fun _ _ => lmfun_pos_le _)).trans ?_
      rw [hOPB_eq, p16_setSum_filter (hV1fin.prod hV2fin), p16_setSum_prod hV1fin hV2fin]
      refine le_of_eq (p16_setSumCongr fun u hu => ?_)
      rw [← p16_setSum_filter hV2fin,
        show {v | v ∈ V ∩ Metric.ball 0 (r + 2 * h0) ∧ v ≠ u ∧ dist u v ≤ 2 * h0} =
          {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0} by
          ext v; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hball_shift hu h.2.2⟩, h.2⟩⟩]
      exact p16_setSumCongr fun v _ => congrArg lmfun (p16_radV_pair u v)
    have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmm2 : 0 ≤ mm2 := p16_mm2_nonneg
    have hstep6 : (8 * mm2 / Real.pi) * setSum T2 (fun e => 2 * Real.pi * lmfun (radV e)) =
        8 * mm2 * (2 * setSum T2 (fun e => lmfun (radV e))) := by
      rw [p16_setSum_lmull hT2fin (2 * Real.pi)]; field_simp
    rw [zero_mul, add_zero, hstep12, hstep3]
    exact ((mul_le_mul_of_nonneg_left (hstep4.trans hstep5.le)
      (div_nonneg (by linarith) Real.pi_pos.le)).trans_eq hstep6).trans
      (mul_le_mul_of_nonneg_left hfinalkey (by linarith))
  · exact ⟨0, fun _ hs' hp' _ => absurd ⟨hs', hp'⟩ hmain⟩

end Kepler.Text
end
