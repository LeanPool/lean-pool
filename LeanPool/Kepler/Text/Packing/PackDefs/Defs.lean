/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: PackingJGXZYGW, Defs
module

public import LeanPool.Kepler.Statement
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Fan.Polytope
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.RealSqrt

/-! ### Section: `PackingJGXZYGW` -/

@[expose] public section

section
namespace Kepler.Text

open Set Metric MeasureTheory Filter Topology

noncomputable section

/-- Classical equality decision procedure on Euclidean three-space. -/
local instance : DecidableEq Space3 := Classical.decEq Space3

/-! ### Private environment: cells, saturation, finiteness -/

/-- HOL `voronoi_open` (pack1.hl:153; the `IN`-form of pack2.hl:25). -/
private def jg_voronoi_open (S : Set Space3) (v : Space3) : Set Space3 :=
  {x | ∀ w, w ∈ S → w ≠ v → dist x v < dist x w}

/-- HOL `saturated` (pack1.hl:159). -/
private def jg_saturated (S : Set Space3) : Prop := ∀ x : Space3, ∃ y ∈ S, dist x y < 2

/-- Distance to the origin is translation-equivariant (center transfer for
Lemma 5.1). -/
private theorem jg_dist_sub_right (x p : Space3) : dist (x - p) 0 = dist x p := by
  rw [dist_zero_right, dist_eq_norm]

/-- HOL Lemma 5.1 `KIUMVTC` (pack1.hl:140), arbitrary center: a packing
inside any ball is finite. -/
private theorem jg_set_finite_inter_ball (S : Set Space3) (hV : Packing S) (p : Space3)
    (r : ℝ) : (S ∩ Metric.ball p r).Finite := by
  classical
  -- Translate the packing to the origin, apply `Packing.finite_inter_ball`,
  -- translate back.
  have hTsub : ((fun x => x - p) '' (S ∩ Metric.ball p r)) ⊆ Metric.ball 0 r := by
    rintro x ⟨y, ⟨-, hy⟩, rfl⟩
    rw [Metric.mem_ball, jg_dist_sub_right]
    exact Metric.mem_ball.mp hy
  have hTpack : Packing ((fun x => x - p) '' (S ∩ Metric.ball p r)) := by
    intro u hu v hv hlt
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    have hd : dist (a - p) (b - p) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hd] at hlt
    rw [hV a ha.1 b hb.1 hlt]
  have hTfin : ((fun x => x - p) '' (S ∩ Metric.ball p r)).Finite := by
    have h1 : ((fun x => x - p) '' (S ∩ Metric.ball p r)) ∩ Metric.ball 0 r =
        (fun x => x - p) '' (S ∩ Metric.ball p r) :=
      Set.inter_eq_self_of_subset_left hTsub
    rw [← h1]
    exact hTpack.finite_inter_ball r
  have him2 : ((fun x => x + p) '' ((fun x => x - p) '' (S ∩ Metric.ball p r))).Finite :=
    Finite.image (fun x : Space3 => x + p) hTfin
  refine Set.Finite.subset him2 fun x hx => ⟨x - p, ⟨x, hx, rfl⟩, by abel_nf⟩

/-! ### The density chain on open cells (pack1.hl:329-:592) -/

/-- HOL `negligible_fun_p` (pack1.hl:329): `f` is negligible on `S` at `p`. -/
private def jg_negligible_fun_p (f : Space3 → ℝ) (S : Set Space3) (p : Space3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ h : (S ∩ Metric.ball p r).Finite,
    (∑ v ∈ Set.Finite.toFinset h, f v) ≤ C * r ^ 2

/-- HOL `fcc_compatible` (pack1.hl:332), open-cell form. -/
private def jg_fcc_compatible (f : Space3 → ℝ) (S : Set Space3) : Prop :=
  ∀ v ∈ S, Real.sqrt 32 ≤ (volume (jg_voronoi_open S v)).toReal + f v

/-- HOL `packing_subset_unions_ball` (pack1.hl:335). -/
private theorem jg_packing_subset_unions_ball (S : Set Space3) (p : Space3) (r : ℝ) :
    ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r) ⊆
      ⋃ v ∈ (S ∩ Metric.ball p (r + 1)), Metric.ball v 1 := by
  intro x hx
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx.1
  have hxp := hx.2
  refine Set.mem_iUnion₂.mpr ⟨v, ⟨hv, ?_⟩, hxv⟩
  have hlt1 : dist x v < 1 := Metric.mem_ball.mp hxv
  have hlt2 : dist x p < r := Metric.mem_ball.mp hxp
  have h1 : dist v p ≤ dist x p + dist x v := by
    have h2 : dist p v ≤ dist p x + dist x v := dist_triangle p x v
    linarith [dist_comm p v, dist_comm p x]
  rw [Metric.mem_ball]
  linarith

/-- Rewrite of a finite-set-indexed union as a `Finset`-indexed union. -/
private theorem jg_biUnion_toFinset_eq {α ι : Type*} {t : Set ι}
    (ht : t.Finite) (f : ι → Set α) : (⋃ i ∈ t, f i) = ⋃ i ∈ Set.Finite.toFinset ht, f i := by
  ext x
  simp

/-- The volume of a ball in `Space3` is finite. -/
private theorem jg_volume_ball_ne_top (c : Space3) (q : ℝ) : volume (Metric.ball c q) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- The volume of a unit ball in `Space3`. -/
private theorem jg_volume_ball_one (c : Space3) :
    (volume (Metric.ball c 1)).toReal = 4 * Real.pi / 3 := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The real volume of a ball of radius `q ≥ 0` in `Space3`. -/
private theorem jg_volume_ball (c : Space3) (q : ℝ) (hq : 0 ≤ q) :
    (volume (Metric.ball c q)).toReal = 4 * Real.pi / 3 * q ^ 3 := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hq,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg Real.pi_pos.le (by norm_num)) (by norm_num))]
  ring

/-- HOL `measure_ineq_lm53_1` (pack1.hl:357). -/
private theorem jg_measure_ineq_lm53_1 (S : Set Space3) (p : Space3) (r : ℝ) :
    (volume ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r)).toReal ≤
      (volume (⋃ v ∈ (S ∩ Metric.ball p (r + 1)), Metric.ball v 1)).toReal := by
  have hsub := jg_packing_subset_unions_ball S p r
  have hsub2 : (⋃ v ∈ (S ∩ Metric.ball p (r + 1)), Metric.ball v 1) ⊆ Metric.ball p (r + 3) := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rw [Metric.mem_ball] at hxv ⊢
    linarith [dist_triangle x v p, Metric.mem_ball.mp hv.2]
  have hR : volume (⋃ v ∈ (S ∩ Metric.ball p (r + 1)), Metric.ball v 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (jg_volume_ball_ne_top p (r + 3)) (measure_mono hsub2)
  have hL : volume ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r) ≠ ⊤ :=
    ne_top_of_le_ne_top hR (measure_mono hsub)
  exact (ENNReal.toReal_le_toReal hL hR).mpr (measure_mono hsub)

/-- HOL `card_eq_ball_point` (pack1.hl:371). -/
private theorem jg_card_eq_ball_point (S : Set Space3) (p : Space3) (r : ℝ) (hV : Packing S) :
    ({q : Set Space3 | ∃ x ∈ (S ∩ Metric.ball p (r + 1)), q = Metric.ball x 1}).ncard =
      (S ∩ Metric.ball p (r + 1)).ncard := by
  classical
  have hinj : Set.InjOn (fun x : Space3 => Metric.ball x 1) (S ∩ Metric.ball p (r + 1)) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 : x ∈ Metric.ball y 1 := by simpa only [← hxy] using Metric.mem_ball_self one_pos
    rw [Metric.mem_ball] at h1
    linarith [hV.dist_ge_two hx.1 hy.1 hne, dist_comm x y]
  have hEq : {q : Set Space3 | ∃ x ∈ (S ∩ Metric.ball p (r + 1)), q = Metric.ball x 1} =
      (fun x : Space3 => Metric.ball x 1) '' (S ∩ Metric.ball p (r + 1)) := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_image]; tauto
  rw [hEq, Set.InjOn.ncard_image hinj]

/-- HOL `measure_ineq_lm53_2` (pack1.hl:363), Step 1. -/
private theorem jg_measure_ineq_lm53_2 (S : Set Space3) (p : Space3) (r : ℝ) (hV : Packing S) :
    (volume ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r)).toReal ≤
      (({q : Set Space3 |
        ∃ v ∈ (S ∩ Metric.ball p (r + 1)), q = Metric.ball v 1}).ncard : ℝ) *
        4 * Real.pi / 3 := by
  classical
  have hfin : (S ∩ Metric.ball p (r + 1)).Finite := jg_set_finite_inter_ball S hV p (r + 1)
  have hsub : (⋃ v ∈ Set.Finite.toFinset hfin, Metric.ball v 1) ⊆ Metric.ball p (r + 2) := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    rw [Metric.mem_ball] at hxv ⊢
    have hvb : dist v p < r + 1 := Metric.mem_ball.mp ((Set.Finite.mem_toFinset hfin).mp hv).2
    linarith [dist_triangle x v p]
  have hU : (volume (⋃ v ∈ (S ∩ Metric.ball p (r + 1)), Metric.ball v 1)).toReal ≤
      ((Set.Finite.toFinset hfin).card : ℝ) * 4 * Real.pi / 3 := by
    rw [jg_biUnion_toFinset_eq hfin (fun v => Metric.ball v 1)]
    have hneU : volume (⋃ v ∈ Set.Finite.toFinset hfin, Metric.ball v 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (jg_volume_ball_ne_top p (r + 2)) (measure_mono hsub)
    have hle1 := (ENNReal.toReal_le_toReal hneU
      (ENNReal.sum_ne_top.mpr fun v _ => jg_volume_ball_ne_top v 1)).mpr
      (measure_biUnion_finset_le (Set.Finite.toFinset hfin) (fun v => Metric.ball v 1))
    have hle2 : (∑ v ∈ Set.Finite.toFinset hfin, volume (Metric.ball v 1)).toReal =
        ((Set.Finite.toFinset hfin).card : ℝ) * 4 * Real.pi / 3 := by
      rw [ENNReal.toReal_sum fun v _ => jg_volume_ball_ne_top v 1,
        Finset.sum_congr rfl fun v _ => jg_volume_ball_one v, Finset.sum_const, nsmul_eq_mul]
      ring
    exact hle1.trans hle2.le
  calc (volume ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r)).toReal
      ≤ (volume (⋃ v ∈ (S ∩ Metric.ball p (r + 1)), Metric.ball v 1)).toReal :=
        jg_measure_ineq_lm53_1 S p r
    _ ≤ ((Set.Finite.toFinset hfin).card : ℝ) * 4 * Real.pi / 3 := hU
    _ = ((S ∩ Metric.ball p (r + 1)).ncard : ℝ) * 4 * Real.pi / 3 := by
        rw [Set.ncard_eq_toFinset_card _ hfin]
    _ = ({q : Set Space3 |
          ∃ v ∈ (S ∩ Metric.ball p (r + 1)), q = Metric.ball v 1}.ncard : ℝ) *
          4 * Real.pi / 3 := by
        rw [jg_card_eq_ball_point S p r hV]

/-- HOL `voronoi_in_ball` (pack1.hl:285). -/
private theorem jg_voronoi_in_ball (x v : Space3) (S : Set Space3)
    (hs : jg_saturated S) (hx : x ∈ jg_voronoi_open S v) : dist x v < 2 := by
  obtain ⟨y, hyS, hxy⟩ := hs x
  rcases eq_or_ne y v with rfl | hyv
  · exact hxy
  · linarith [hx y hyS hyv]

/-- HOL `open_voronoi` (pack1.hl:297), proved directly by a uniform-gap
argument over the finitely many centers within distance 4. -/
private theorem jg_open_voronoi (v : Space3) (S : Set Space3) (hV : Packing S)
    (hs : jg_saturated S) : IsOpen (jg_voronoi_open S v) := by
  classical
  rw [Metric.isOpen_iff]
  rintro x₀ hx₀
  have hD : dist x₀ v < 2 := jg_voronoi_in_ball x₀ v S hs hx₀
  set F : Set Space3 := (S ∩ Metric.ball v 4) \ {v}
  have hFfin : F.Finite := (jg_set_finite_inter_ball S hV v 4).sdiff
  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ F, dist x₀ v + m ≤ dist x₀ w := by
    by_cases hFe : F = ∅
    · exact ⟨1, one_pos, fun w hw => absurd hw (hFe ▸ Set.notMem_empty w)⟩
    · have hne : Set.Finite.toFinset hFfin |>.Nonempty :=
        let ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hFe
        ⟨w, hFfin.mem_toFinset.mpr hw⟩
      have htne : ((hFfin.toFinset).image (fun w => dist x₀ w - dist x₀ v)).Nonempty :=
        hne.image _
      refine ⟨(hFfin.toFinset.image (fun w : Space3 => dist x₀ w - dist x₀ v)).min' htne, ?_, ?_⟩
      · rcases Finset.mem_image.mp (Finset.min'_mem _ htne) with ⟨w₀, hw₀, hw₀eq⟩
        obtain ⟨⟨hwS, -⟩, hwv⟩ := hFfin.mem_toFinset.mp hw₀
        rw [← hw₀eq]
        linarith [hx₀ w₀ hwS (by simpa using hwv)]
      · intro w hw
        have hle := Finset.min'_le (hFfin.toFinset.image (fun w : Space3 => dist x₀ w - dist x₀ v))
          (dist x₀ w - dist x₀ v)
          (Finset.mem_image.mpr ⟨w, hFfin.mem_toFinset.mpr hw, rfl⟩)
        linarith
  obtain ⟨m, hmpos, hmle⟩ := hmin
  refine ⟨min (m / 3) ((2 - dist x₀ v) / 3), lt_min (by linarith) (by linarith), ?_⟩
  intro y hy w hwS hwv
  rw [Metric.mem_ball] at hy
  have hy1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 := lt_of_lt_of_le hy (min_le_right _ _)
  by_cases hwF : w ∈ F
  · linarith [hmle w hwF, dist_triangle x₀ y w, dist_triangle y x₀ v, dist_comm x₀ y]
  · have hw4 : (4 : ℝ) ≤ dist v w := by
      by_contra hc
      exact hwF ⟨⟨hwS, by rw [Metric.mem_ball]; linarith [lt_of_not_ge hc, dist_comm v w]⟩,
        by simpa using hwv⟩
    linarith [dist_triangle v y w, dist_triangle y x₀ v, dist_comm v y]

/-- HOL `measurable_voronoi` (pack1.hl:322). -/
private theorem jg_measurable_voronoi (v : Space3) (S : Set Space3) (hV : Packing S)
    (hs : jg_saturated S) : MeasurableSet (jg_voronoi_open S v) :=
  (jg_open_voronoi v S hV hs).measurableSet

/-- HOL `voronoi_subset_ball` (pack1.hl:380). -/
private theorem jg_voronoi_subset_ball (v : Space3) (S : Set Space3)
    (hs : jg_saturated S) : jg_voronoi_open S v ⊆ Metric.ball v 2 :=
  fun x hx => Metric.mem_ball.mpr (jg_voronoi_in_ball x v S hs hx)

/-- HOL `unions_voronoi_center_in_ball_subset_ball` (pack1.hl:385). -/
private theorem jg_unions_voronoi_center_in_ball_subset_ball (S : Set Space3) (p : Space3)
    (r : ℝ) (hs : jg_saturated S) :
    (⋃ v ∈ (S ∩ Metric.ball p (r + 1)), jg_voronoi_open S v) ⊆ Metric.ball p (r + 3) := by
  intro x hx
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
  rw [Metric.mem_ball]
  linarith [dist_triangle x v p, Metric.mem_ball.mp hv.2, jg_voronoi_in_ball x v S hs hxv]

/-- The volume of an open cell is finite (it sits inside `ball v 2`). -/
private theorem jg_volume_cell_ne_top (v : Space3) (S : Set Space3)
    (hs : jg_saturated S) : volume (jg_voronoi_open S v) ≠ ⊤ :=
  ne_top_of_le_ne_top (jg_volume_ball_ne_top v 2) (measure_mono (jg_voronoi_subset_ball v S hs))

/-- HOL `measure_unions_sum_voronoi` (pack1.hl:417), open-cell form. -/
private theorem jg_measure_unions_sum_voronoi (S : Set Space3) (p : Space3) (r : ℝ)
    (hV : Packing S) (hs : jg_saturated S) (hfin : (S ∩ Metric.ball p (r + 1)).Finite) :
    (volume (⋃ v ∈ (S ∩ Metric.ball p (r + 1)), jg_voronoi_open S v)).toReal =
      ∑ v ∈ Set.Finite.toFinset hfin, (volume (jg_voronoi_open S v)).toReal := by
  classical
  rw [jg_biUnion_toFinset_eq hfin (fun v => jg_voronoi_open S v)]
  have hdisj : Set.PairwiseDisjoint ((hfin.toFinset : Finset Space3) : Set Space3)
      (fun v => jg_voronoi_open S v) := by
    intro v hv w hw hne
    change Disjoint (jg_voronoi_open S v) (jg_voronoi_open S w)
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro x hx
    linarith [hx.1 w (hfin.mem_toFinset.mp hw).1 hne.symm, hx.2 v (hfin.mem_toFinset.mp hv).1 hne]
  rw [MeasureTheory.measure_biUnion_finset hdisj fun v _ => jg_measurable_voronoi v S hV hs]
  exact ENNReal.toReal_sum fun v _ => jg_volume_cell_ne_top v S hs

/-- HOL `sum_measure_voronoi_le_ball` (pack1.hl:470), open-cell form. -/
private theorem jg_sum_measure_voronoi_le_ball (S : Set Space3) (p : Space3) (r : ℝ)
    (hV : Packing S) (hs : jg_saturated S) (hfin : (S ∩ Metric.ball p (r + 1)).Finite) :
    ∑ v ∈ Set.Finite.toFinset hfin, (volume (jg_voronoi_open S v)).toReal ≤
      (volume (Metric.ball p (r + 3))).toReal := by
  have hsubT : (⋃ v ∈ (S ∩ Metric.ball p (r + 1)), jg_voronoi_open S v) ⊆ Metric.ball p (r + 3) :=
    jg_unions_voronoi_center_in_ball_subset_ball S p r hs
  have hneUT := ne_top_of_le_ne_top (jg_volume_ball_ne_top p (r + 3)) (measure_mono hsubT)
  rw [← jg_measure_unions_sum_voronoi S p r hV hs hfin]
  exact (ENNReal.toReal_le_toReal hneUT (jg_volume_ball_ne_top p (r + 3))).mpr (measure_mono hsubT)

/-- HOL `ineq_lm5_3_step3` (pack1.hl:476), open-cell form. -/
private theorem jg_ineq_lm5_3_step3 (S : Set Space3) (p : Space3) (r : ℝ) (A : Space3 → ℝ)
    (hfcc : jg_fcc_compatible A S) (hfin : (S ∩ Metric.ball p (r + 1)).Finite) :
    Real.sqrt 32 * ((S ∩ Metric.ball p (r + 1)).ncard : ℝ) ≤
      ∑ v ∈ Set.Finite.toFinset hfin, (A v + (volume (jg_voronoi_open S v)).toReal) := by
  have h1 : ∑ v ∈ Set.Finite.toFinset hfin, Real.sqrt 32 ≤
      ∑ v ∈ Set.Finite.toFinset hfin, (A v + (volume (jg_voronoi_open S v)).toReal) :=
    Finset.sum_le_sum fun v hv => by linarith [hfcc v (hfin.mem_toFinset.mp hv).1]
  have h2 : Real.sqrt 32 * ((S ∩ Metric.ball p (r + 1)).ncard : ℝ) =
      ∑ v ∈ Set.Finite.toFinset hfin, Real.sqrt 32 := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rwa [h2]

/-- HOL `ineq_lm5_3_step4` (pack1.hl:485): for every `c ≥ 0` the constant
`c' = 63π/√18 + 4c/√32` absorbs the `(1 + 3/r)³` and packing-count error
terms. -/
private theorem jg_ineq_lm5_3_step4 (c : ℝ) (hc : 0 ≤ c) :
    ∃ c' : ℝ, ∀ r : ℝ, 1 ≤ r →
      Real.pi / Real.sqrt 18 * (1 + 3 / r) ^ 3 +
          c * (r + 1) ^ 2 / (r ^ 3 * Real.sqrt 32) ≤
        Real.pi / Real.sqrt 18 + c' / r := by
  refine ⟨63 * Real.pi / Real.sqrt 18 + 4 * c / Real.sqrt 32, fun r hr => ?_⟩
  have hr1 : 0 ≤ r - 1 := by linarith
  have hr3 : 0 < r ^ 3 := pow_pos (by linarith : (0:ℝ) < r) 3
  have hsq18 : 0 < Real.sqrt 18 := Real.sqrt_pos.mpr (by norm_num)
  have hsq32 : 0 < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
  have hk : 0 < r ^ 3 * Real.sqrt 18 * Real.sqrt 32 :=
    mul_pos (mul_pos hr3 hsq18) hsq32
  have exppow : (1 + 3 / r) ^ 3 = 1 + 9 / r + 27 / r ^ 2 + 27 / r ^ 3 := by
    field_simp
    ring
  have sq1 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
  have cube1 : (r + 3) ^ 3 = r ^ 3 + 9 * r ^ 2 + 27 * r + 27 := by ring
  have hK1 : (0:ℝ) ≤ (2 * r + 1) * (r - 1) :=
    mul_nonneg (by linarith) hr1
  have hK2 : (0:ℝ) ≤ (3 * r + 1) * (r - 1) :=
    mul_nonneg (by linarith) hr1
  have hclearedL : (Real.pi / Real.sqrt 18 * (1 + 3 / r) ^ 3 +
        c * (r + 1) ^ 2 / (r ^ 3 * Real.sqrt 32)) * (r ^ 3 * Real.sqrt 18 * Real.sqrt 32)
      = Real.pi * Real.sqrt 32 * (r + 3) ^ 3 + c * Real.sqrt 18 * (r + 1) ^ 2 := by
    rw [exppow, sq1]
    field_simp
    ring
  have hclearedR : (Real.pi / Real.sqrt 18 +
        (63 * Real.pi / Real.sqrt 18 + 4 * c / Real.sqrt 32) / r) *
        (r ^ 3 * Real.sqrt 18 * Real.sqrt 32)
      = Real.pi * Real.sqrt 32 * r ^ 3 + 63 * Real.pi * Real.sqrt 32 * r ^ 2 +
        4 * c * Real.sqrt 18 * r ^ 2 := by
    field_simp
    ring
  have hpol : Real.pi * Real.sqrt 32 * (r + 3) ^ 3 + c * Real.sqrt 18 * (r + 1) ^ 2 ≤
      Real.pi * Real.sqrt 32 * r ^ 3 + 63 * Real.pi * Real.sqrt 32 * r ^ 2 +
        4 * c * Real.sqrt 18 * r ^ 2 := by
    have hpi32 : (0:ℝ) ≤ Real.pi * Real.sqrt 32 := mul_nonneg Real.pi_pos.le hsq32.le
    have hc18 : (0:ℝ) ≤ c * Real.sqrt 18 := mul_nonneg hc hsq18.le
    rw [cube1, sq1]
    linarith [hK1, hK2, mul_nonneg hpi32 hK1, mul_nonneg hc18 hK2]
  have hkey : (Real.pi / Real.sqrt 18 * (1 + 3 / r) ^ 3 +
        c * (r + 1) ^ 2 / (r ^ 3 * Real.sqrt 32)) * (r ^ 3 * Real.sqrt 18 * Real.sqrt 32) ≤
      (Real.pi / Real.sqrt 18 +
        (63 * Real.pi / Real.sqrt 18 + 4 * c / Real.sqrt 32) / r) *
        (r ^ 3 * Real.sqrt 18 * Real.sqrt 32) := by
    rw [hclearedL, hclearedR]
    exact hpol
  exact le_of_mul_le_mul_right hkey hk

/-! ### The capstone -/

/-- HOL `JGXZYGW` (pack1.hl:519): the density bound conditional on an
`fcc_compatible` and `negligible_fun_p` functional, with `p` explicit.

All definitions (`saturated`, the open Voronoi cell, `negligible_fun_p`)
are inlined in the statement so that consumers with their own encodings
(`volume.real`, `voronoiOpen`, `setSum` in PackingAuto2/PackingAuto19) can
bridge by `rfl`-level conversions. -/
theorem jgxzygw_p (S : Set Space3) (p : Space3) (hV : Packing S)
    (hs : ∀ x : Space3, ∃ y ∈ S, dist x y < 2)
    (hA : ∃ A : Space3 → ℝ,
      (∀ v ∈ S, Real.sqrt 32 ≤
          (volume {x : Space3 | ∀ w, w ∈ S → w ≠ v → dist x v < dist x w}).toReal + A v) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ h : (S ∩ Metric.ball p r).Finite,
        (∑ v ∈ Set.Finite.toFinset h, A v) ≤ C * r ^ 2)) :
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      (volume ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r)).toReal /
        (volume (Metric.ball p r)).toReal ≤
        Real.pi / Real.sqrt 18 + c / r := by
  obtain ⟨A, hfcc, hneg⟩ := hA
  obtain ⟨C, hC0, hC⟩ := hneg
  obtain ⟨c', hc'⟩ := jg_ineq_lm5_3_step4 C hC0
  refine ⟨c', fun r hr => ?_⟩
  classical
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have hr1 : 0 ≤ r + 1 := by linarith
  have hr3 : 0 ≤ r + 3 := by linarith
  have hM : (volume (Metric.ball p r)).toReal = 4 * Real.pi / 3 * r ^ 3 :=
    jg_volume_ball p r hr0
  have hMpos : 0 < (volume (Metric.ball p r)).toReal := by
    rw [hM]
    exact mul_pos (by linarith [Real.pi_pos]) (pow_pos (by linarith) 3)
  have hfin : (S ∩ Metric.ball p (r + 1)).Finite := jg_set_finite_inter_ball S hV p (r + 1)
  have hneg' : (∑ v ∈ Set.Finite.toFinset hfin, A v) ≤ C * (r + 1) ^ 2 :=
    hC (r + 1) (by linarith) hfin
  have hstep3 := jg_ineq_lm5_3_step3 S p r A hfcc hfin
  have hsum := jg_sum_measure_voronoi_le_ball S p r hV hs hfin
  -- √32 · n ≤ C (r+1)² + (1 + 3/r)³ · vol(ball p r)
  have hrne : (r : ℝ) ≠ 0 := by linarith
  have hsq18 : (0:ℝ) < Real.sqrt 18 := Real.sqrt_pos.mpr (by norm_num)
  have hsq32 : (0:ℝ) < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtle : Real.sqrt 32 * ((S ∩ Metric.ball p (r + 1)).ncard : ℝ) ≤
      C * (r + 1) ^ 2 + (1 + 3 / r) ^ 3 * (volume (Metric.ball p r)).toReal := by
    have hvol3 : (volume (Metric.ball p (r + 3))).toReal =
        (1 + 3 / r) ^ 3 * (volume (Metric.ball p r)).toReal := by
      rw [jg_volume_ball p (r + 3) hr3, jg_volume_ball p r hr0]
      field_simp
    calc Real.sqrt 32 * ((S ∩ Metric.ball p (r + 1)).ncard : ℝ)
        ≤ ∑ v ∈ Set.Finite.toFinset hfin, (A v + (volume (jg_voronoi_open S v)).toReal) :=
          hstep3
      _ = ∑ v ∈ Set.Finite.toFinset hfin, A v +
            ∑ v ∈ Set.Finite.toFinset hfin, (volume (jg_voronoi_open S v)).toReal :=
            Finset.sum_add_distrib
      _ ≤ C * (r + 1) ^ 2 + (volume (Metric.ball p (r + 3))).toReal :=
          add_le_add hneg' hsum
      _ = C * (r + 1) ^ 2 + (1 + 3 / r) ^ 3 * (volume (Metric.ball p r)).toReal :=
          by rw [hvol3]
  -- 4π/(3·√32) = π/√18
  have h2sqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h18 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 from by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 from by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h43 : (4:ℝ) * Real.sqrt 18 = 3 * Real.sqrt 32 := by rw [h18, h32]; ring
  have hpidiv : 4 * Real.pi / (3 * Real.sqrt 32) = Real.pi / Real.sqrt 18 := by
    have kpos : (0:ℝ) < 3 * Real.sqrt 32 * Real.sqrt 18 := by positivity
    have hL : (3 * Real.sqrt 32 * Real.sqrt 18) * (4 * Real.pi / (3 * Real.sqrt 32))
        = 4 * Real.pi * Real.sqrt 18 := by
      field_simp [hsq32.ne']
    have hR : (3 * Real.sqrt 32 * Real.sqrt 18) * (Real.pi / Real.sqrt 18)
        = 3 * Real.sqrt 32 * Real.pi := by
      field_simp [hsq18.ne']
    have hcong : (4 * Real.sqrt 18) * Real.pi = (3 * Real.sqrt 32) * Real.pi := by
      rw [h43]
    refine mul_left_cancel₀ (ne_of_gt kpos) (hL.trans ?_)
    rw [show (4:ℝ) * Real.pi * Real.sqrt 18 = (4 * Real.sqrt 18) * Real.pi from by ring,
      hcong]
    exact hR.symm
  have hKpos : 0 ≤ 4 * Real.pi / (3 * Real.sqrt 32) := by
    refine div_nonneg (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos)) ?_
    exact le_of_lt (mul_pos (by norm_num) hsq32)
  have h1 := jg_measure_ineq_lm53_2 S p r hV
  rw [jg_card_eq_ball_point S p r hV] at h1
  have h3 : (C * (r + 1) ^ 2 + (1 + 3 / r) ^ 3 * (volume (Metric.ball p r)).toReal) *
        (4 * Real.pi / (3 * Real.sqrt 32)) =
      (volume (Metric.ball p r)).toReal *
        (Real.pi / Real.sqrt 18 * (1 + 3 / r) ^ 3 +
          C * (r + 1) ^ 2 / (r ^ 3 * Real.sqrt 32)) := by
    have e1 : (1 + 3 / r) ^ 3 = 1 + 9 / r + 27 / r ^ 2 + 27 / r ^ 3 := by
      field_simp; ring
    rw [hpidiv, hM, e1]
    field_simp [hrne, hsq18.ne', hsq32.ne', h2sqrt.ne']
    have hCres : (3:ℝ) * Real.sqrt 32 * (C * (r + 1) ^ 2)
        = 4 * Real.sqrt 18 * (C * (r + 1) ^ 2) := by rw [h43.symm]
    linarith [hCres]
  have hbound : (volume ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r)).toReal ≤
      (Real.pi / Real.sqrt 18 + c' / r) * (volume (Metric.ball p r)).toReal := by
    have hrw : ((S ∩ Metric.ball p (r + 1)).ncard : ℝ) * 4 * Real.pi / 3 =
        (Real.sqrt 32 * ((S ∩ Metric.ball p (r + 1)).ncard : ℝ)) *
          (4 * Real.pi / (3 * Real.sqrt 32)) := by
      field_simp [hsq32.ne', h2sqrt.ne']
    calc (volume ((⋃ v ∈ S, Metric.ball v 1) ∩ Metric.ball p r)).toReal
        ≤ ((S ∩ Metric.ball p (r + 1)).ncard : ℝ) * 4 * Real.pi / 3 := h1
      _ ≤ (volume (Metric.ball p r)).toReal *
            (Real.pi / Real.sqrt 18 * (1 + 3 / r) ^ 3 +
              C * (r + 1) ^ 2 / (r ^ 3 * Real.sqrt 32)) := by
          rw [hrw]
          exact le_trans (mul_le_mul_of_nonneg_right hsqrtle hKpos) h3.le
      _ ≤ (volume (Metric.ball p r)).toReal * (Real.pi / Real.sqrt 18 + c' / r) :=
          mul_le_mul_of_nonneg_left (hc' r hr) hMpos.le
      _ ≤ (Real.pi / Real.sqrt 18 + c' / r) * (volume (Metric.ball p r)).toReal := by
          rw [mul_comm]
  exact (div_le_iff₀ hMpos).mpr hbound

end

end Kepler.Text
end

/-! ### Section: `Defs` -/
noncomputable section
/-!
# Packing Core Definitions (`pack_defs.hl` & `sphere.hl`)

Core sphere-packing primitives, Voronoi cells, Rogers simplices, Marchal `mcell`
decomposition, dihedral/solid-angle functionals (`dihX`, `totalSolid`, `gammaX`),
critical edge weights, cell clusters, and `TSKAJXY_statement`.
-/



namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-! ## Support conventions -/

/-- HOL `sum S f` for a set `S` (junk on infinite sets; here `0`, same
convention as `Kepler.Geom.linCombo`, Kepler/Geom/Aff.lean:28). -/
def setSum {α : Type*} (s : Set α) (f : α → ℝ) : ℝ := by
  classical
  exact if h : Set.Finite s then ∑ w ∈ h.toFinset, f w else 0

/-- HOL `HD` on `real^3` lists (junk on `[]`; here `0`). -/
def hdV (ul : List V3) : V3 := ul.headD 0

/-- HOL `EL i ul` on `real^3` lists (junk out of range; here `0`). -/
def elV (ul : List V3) (i : ℕ) : V3 := ul.getD i 0

/-- HOL `REVERSE_TABLE` (pack_defs.hl:28-29), by primitive recursion. -/
def reverseTable {α : Type*} (f : ℕ → α) : ℕ → List α
  | 0 => []
  | i + 1 => f i :: reverseTable f i

/-- HOL `TABLE` (pack_defs.hl:31): `TABLE f k = REVERSE (REVERSE_TABLE f k)`. -/
def table {α : Type*} (f : ℕ → α) (k : ℕ) : List α := (reverseTable f k).reverse

/-- HOL `DROP` (pack_defs.hl:37): removes the `i`-th element
(`DROP ul 0 = TL ul`, `DROP ul (SUC i) = HD ul :: DROP (TL ul) i`).
Distinct from `List.drop`. -/
def dropIth {α : Type*} [Inhabited α] (ul : List α) : ℕ → List α
  | 0 => ul.tail
  | i + 1 => ul.headD default :: dropIth ul.tail i

/-- HOL `left_action_list` (pack_defs.hl:35):
`TABLE (\i. EL (inverse p i) ul) (LENGTH ul)`. The `Inhabited` default only
affects out-of-range indices (HOL junk), never the in-range behavior used by
the chapter (permutations of `0..LENGTH ul - 1`). -/
def leftActionList {α : Type*} [Inhabited α] (p : Equiv.Perm ℕ) (ul : List α) : List α :=
  (List.range ul.length).map fun i => ul.getD (p.symm i) default

/-- HOL Light `p permutes s`: `!x. x IN s <=> p x IN s` (with `p` a typed
permutation `Equiv.Perm ℕ`, matching flyspeck's usage `p permutes (0..k)`
together with `inverse p`). -/
def permutes (p : Equiv.Perm ℕ) (s : Set ℕ) : Prop := ∀ x, x ∈ s ↔ p x ∈ s

/-- HOL `affine_dependent S` for a set (Mathlib's `AffineIndependent` is
family-indexed; we index by the coercion `↥S`). -/
def affineDependent (S : Set V3) : Prop :=
  ¬ AffineIndependent ℝ (fun x : S => (x : V3))

/-- Flyspeck `NULLSET X`: measure zero. Rendered as `volume X = 0` in
`ℝ≥0∞`; for Lebesgue measure this entails `MeasurableSet X` by completeness. -/
def nullSet (X : Set V3) : Prop := volume X = 0

/-- HOL Light `closest_point K x` (used at sphere.hl:332):
`@y. y IN K /\ !z. z IN K ==> dist(x,y) <= dist(x,z)`. -/
def closestPoint (K : Set V3) (x : V3) : V3 :=
  Classical.epsilon fun y => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z

/-! ## Sphere-chapter primitives (general/sphere.hl) -/

/-- HOL `initial_sublist` (sphere.hl:321): `?yl. zl = APPEND xl yl`. -/
def initialSublist (xl zl : List V3) : Prop := ∃ yl, zl = xl ++ yl

/-- HOL `voronoi_open` (sphere.hl:304; also pack1.hl:153).
NEEDS: PackingAuto1.voronoi_open — private copy, delete when PackingAuto1
lands (parallel worker owns pack1.hl). -/
private def voronoiOpen (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, w ≠ v → dist x v < dist x w}

/-- HOL `voronoi_closed` (sphere.hl:307). -/
def voronoiClosed (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, dist x v ≤ dist x w}

/-- HOL `voronoi_set` (sphere.hl:310): `INTERS {voronoi_closed V v | v IN W}`. -/
def voronoiSet (V W : Set V3) : Set V3 := ⋂₀ {voronoiClosed V v | v ∈ W}

/-- HOL `voronoi_list` (sphere.hl:314): `voronoi_set V (set_of_list wl)`. -/
def voronoiList (V : Set V3) (ul : List V3) : Set V3 := voronoiSet V (ul.toFinset : Set V3)

/-- HOL `voronoi_nondg` (sphere.hl:317). -/
def voronoiNondg (V : Set V3) (ul : List V3) : Prop :=
  ul.length < 5 ∧ (ul.toFinset : Set V3) ⊆ V ∧ affDim (voronoiList V ul) + (ul.length : ℤ) = 4

/-- HOL `barV` (sphere.hl:324): `LENGTH ul = k+1 /\ !vl. initial_sublist vl ul /\
0 < LENGTH vl ==> voronoi_nondg V vl`. -/
def barV (V : Set V3) (k : ℕ) (ul : List V3) : Prop :=
  ul.length = k + 1 ∧ ∀ vl, initialSublist vl ul ∧ 0 < vl.length → voronoiNondg V vl

/-- HOL `truncate_simplex` (sphere.hl:327): the prefix of length `j+1`,
selected by `@vl. LENGTH vl = j+1 /\ initial_sublist vl ul`. -/
def truncateSimplex (j : ℕ) (ul : List V3) : List V3 :=
  Classical.epsilon fun vl => vl.length = j + 1 ∧ initialSublist vl ul

/-- HOL `omega_list_n` (sphere.hl:331, recursive): `omega_list_n V ul 0 = HD ul`,
`omega_list_n V ul (SUC i) = closest_point (voronoi_list V
(truncate_simplex (SUC i) ul)) (omega_list_n V ul i)`. -/
def omegaListN (V : Set V3) (ul : List V3) : ℕ → V3
  | 0 => hdV ul
  | i + 1 => closestPoint (voronoiList V (truncateSimplex (i + 1) ul)) (omegaListN V ul i)

/-- HOL `omega_list` (sphere.hl:335): `omega_list_n V ul (LENGTH ul - 1)`. -/
def omegaList (V : Set V3) (ul : List V3) : V3 := omegaListN V ul (ul.length - 1)

/-- HOL `rogers` (sphere.hl:338): `convex hull (IMAGE (omega_list_n V ul)
{j | j < LENGTH ul})` — the hull of the successive closest-point projections
(the Rogers simplex of this formalization). -/
def rogers (V : Set V3) (ul : List V3) : Set V3 :=
  convexHull ℝ (omegaListN V ul '' {j : ℕ | j < ul.length})

/-- HOL `bis_le` (sphere.hl:362). -/
def bisLe (u v : V3) : Set V3 := {x | dist x u ≤ dist x v}

/-- HOL `circumcenter` (sphere.hl:369): `@v. (affine hull S) v /\
(?c. !w. S w ==> c = dist(v,w))`. -/
def circumcenter (S : Set V3) : V3 :=
  Classical.epsilon fun v =>
    v ∈ (affineSpan ℝ S : Set V3) ∧ ∃ c : ℝ, ∀ w ∈ S, c = dist v w

/-- HOL `radV` (sphere.hl:371): `@c. !w. S w ==> c = dist(circumcenter S,w)`
(the circumradius: distance from the circumcenter; `d/2` for pairs,
`0` for singletons). -/
def radV (S : Set V3) : ℝ :=
  Classical.epsilon fun c => ∀ w ∈ S, c = dist (circumcenter S) w

/-- HOL `rconesgn`-based `rcone_ge` (sphere.hl:454/456): `rconesgn sgn v w h =
{x | sgn ((x-v) dot (w-v)) (dist(x,v)*dist(w,v)*h)}`, here with `≥`. -/
def rconeGe (v w : V3) (h : ℝ) : Set V3 :=
  {x | (x - v) ⬝ᵥ (w - v) ≥ dist x v * dist w v * h}

/-- HOL `rcone_gt` (sphere.hl:454/458), with `>`. -/
def rconeGt (v w : V3) (h : ℝ) : Set V3 :=
  {x | (x - v) ⬝ᵥ (w - v) > dist x v * dist w v * h}

/-- HOL `saturated` (sphere.hl:439; pack1.hl:159). Ported in THIS wave per
docs/packing-manifest.md §3 ("not yet on Lean side — port with pack_defs
wave"); if PackingAuto1 also defines it, keep one copy at merge time. -/
def saturated (V : Set V3) : Prop := ∀ x, ∃ y ∈ V, dist x y < 2

/-- HOL `wedge_ge` (REUHADY.hl:51): `{z | 0 <= azim v0 v1 w1 z /\
azim v0 v1 w1 z <= azim v0 v1 w1 w2}` (the closed wedge; equals
`Kepler.Text.Fan.cwedge`). -/
def wedgeGe (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

/-- HOL `hl` (pack_defs.hl:26): `radV (set_of_list ul)`; half-length for
pairs, circumradius for simplices. -/
def hl (ul : List V3) : ℝ := radV (ul.toFinset : Set V3)

/-! ## pack_defs.hl: the 51 definitions -/

/-- HOL `negligible_fun_p` (pack_defs.hl:18). NOTE: pack1.hl:329 carries a
duplicate; the pack_defs copy is canonical (merge-time cleanup). -/
def negligibleFunP (f : V3 → ℝ) (S : Set V3) (p : V3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → setSum (S ∩ Metric.ball p r) f ≤ C * r ^ 2

/-- HOL `negligible_fun_0` (pack_defs.hl:20): `negligible_fun_p f S 0`. -/
def negligibleFun0 (f : V3 → ℝ) (S : Set V3) : Prop := negligibleFunP f S 0

/-- HOL `fcc_compatible` (pack_defs.hl:22). NOTE: pack1.hl:332 carries a
duplicate; the pack_defs copy is canonical. -/
def fccCompatible (f : V3 → ℝ) (S : Set V3) : Prop :=
  ∀ v ∈ S, Real.sqrt 32 ≤ volume.real ({x | ∀ w ∈ S, w ≠ v → dist x v < dist x w} : Set V3) + f v

/-- HOL `kepler_conjecture` (pack_defs.hl:24). -/
def keplerConjecture : Prop :=
  ∀ V : Set V3, Packing V ∧ saturated V →
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      volume.real (((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 r : Set V3)) /
        volume.real (Metric.ball (0 : V3) r) ≤ Real.pi / Real.sqrt 18 + c / r

/-- HOL `mxi` (pack_defs.hl:39-44): the point at distance `sqrt 2` from
`HD ul` on the segment joining `omega_list_n V ul 2` and `omega_list_n V ul 3`
(chosen by `@` when `hl (truncate_simplex 2 ul) < sqrt 2`). -/
def mxi (V : Set V3) (ul : List V3) : V3 :=
  if Real.sqrt 2 ≤ hl (truncateSimplex 2 ul) then omegaListN V ul 2
  else
    Classical.epsilon fun p =>
      p ∈ convexHull ℝ {omegaListN V ul 2, omegaListN V ul 3} ∧
        dist p (hdV ul) = Real.sqrt 2

/-- HOL `mcell0` (pack_defs.hl:46-47): `rogers V ul DIFF ball(HD ul, sqrt 2)`
— the part of the Rogers simplex outside the `sqrt 2`-ball around its first
vertex (the "radial" annular sliver). -/
def mcell0 (V : Set V3) (ul : List V3) : Set V3 :=
  rogers V ul \ Metric.ball (hdV ul) (Real.sqrt 2)

/-- HOL `mcell1` (pack_defs.hl:49-55): for `sqrt 2 <= hl ul`, the Rogers
simplex inside `cball(HD ul, sqrt 2)` minus the strict radial cone towards
`HD (TL ul)` scaled by `hl (truncate_simplex 1 ul)/sqrt 2`; empty otherwise. -/
def mcell1 (V : Set V3) (ul : List V3) : Set V3 :=
  if Real.sqrt 2 ≤ hl ul then
    (rogers V ul ∩ Metric.closedBall (hdV ul) (Real.sqrt 2)) \
      rconeGt (hdV ul) (hdV ul.tail) (hl (truncateSimplex 1 ul) / Real.sqrt 2)
  else ∅

/-- HOL `mcell2` (pack_defs.hl:57-64): for `hl (truncate_simplex 1 ul) < sqrt 2`
and `sqrt 2 <= hl ul`, the edge cell along `{HD ul, HD (TL ul)}` cut by the two
mutual `rcone_ge`s at `a = hl (truncate_simplex 1 ul)/sqrt 2` and the wedge
`aff_ge {HD ul, HD (TL ul)} {mxi V ul, omega_list_n V ul 3}`; empty otherwise. -/
def mcell2 (V : Set V3) (ul : List V3) : Set V3 :=
  if hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul then
    let a := hl (truncateSimplex 1 ul) / Real.sqrt 2
    (rconeGe (hdV ul) (hdV ul.tail) a ∩ rconeGe (hdV ul.tail) (hdV ul) a) ∩
      affGe {hdV ul, hdV ul.tail} {mxi V ul, omegaListN V ul 3}
  else ∅

/-- HOL `mcell3` (pack_defs.hl:66-69): for `hl (truncate_simplex 2 ul) < sqrt 2`
and `sqrt 2 <= hl ul`, the convex hull of the first three points together with
`mxi V ul`; empty otherwise. -/
def mcell3 (V : Set V3) (ul : List V3) : Set V3 :=
  if hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul then
    convexHull ℝ (((truncateSimplex 2 ul).toFinset : Set V3) ∪ {mxi V ul})
  else ∅

/-- HOL `mcell4` (pack_defs.hl:71-74): for `hl ul < sqrt 2`, the convex hull
of all four points (the Delaunay tetrahedron itself); empty otherwise. -/
def mcell4 (_V : Set V3) (ul : List V3) : Set V3 :=
  if hl ul < Real.sqrt 2 then convexHull ℝ (ul.toFinset : Set V3) else ∅

/-- HOL `mcell` (pack_defs.hl:76-78): dispatch on `i` (anything `> 3` gives
`mcell4`). -/
def mcell (i : ℕ) (V : Set V3) (ul : List V3) : Set V3 :=
  if i = 0 then mcell0 V ul
  else if i = 1 then mcell1 V ul
  else if i = 2 then mcell2 V ul
  else if i = 3 then mcell3 V ul
  else mcell4 V ul

/-- HOL `mcell_set` (pack_defs.hl:80-81): all Marchal cells over `barV V 3`
lists. -/
def mcellSet (V : Set V3) : Set (Set V3) :=
  {X | ∃ i ul, X = mcell i V ul ∧ barV V 3 ul}

/-- HOL `cell_params` (pack_defs.hl:84-85): `@(k,ul). k <= 4 /\ ul IN barV V 3
/\ X = mcell k V ul`. -/
def cellParams (V : Set V3) (X : Set V3) : ℕ × List V3 :=
  Classical.epsilon fun p => p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2

/-- HOL `VX` (pack_defs.hl:87-94): the vertices of cell `X` — the first
`k` points of the parameter list (empty for null cells and `k = 0`). -/
def VX (V : Set V3) (X : Set V3) : Set V3 := by
  classical
  exact if nullSet X then ∅
  else
    let p := cellParams V X
    if p.1 = 0 then ∅ else ((truncateSimplex (p.1 - 1) p.2).toFinset : Set V3)

/-- HOL `edgeX` (pack_defs.hl:96): `{ {u,v} | VX V X u /\ VX V X v /\ u ≠ v }`. -/
def edgeX (V : Set V3) (X : Set V3) : Set (Set V3) :=
  {e | ∃ u v : V3, e = {u, v} ∧ u ∈ VX V X ∧ v ∈ VX V X ∧ u ≠ v}

/-- HOL `total_solid` (pack_defs.hl:98): `sum (VX V X) (\x. sol x X)`. -/
def totalSolid (V : Set V3) (X : Set V3) : ℝ := setSum (VX V X) fun x => sol x X

/-- HOL `dihu2` (pack_defs.hl:106-107): the dihedral across edge `{u0,u1}`
at the `mxi` level. -/
def dihu2 (V : Set V3) (ul : List V3) : ℝ :=
  dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3)

/-- HOL `dihu3` (pack_defs.hl:109-110): the dihedral across edge `{u0,u1}`
between `EL 2 ul` and `mxi`. -/
def dihu3 (V : Set V3) (ul : List V3) : ℝ :=
  dihV (elV ul 0) (elV ul 1) (elV ul 2) (mxi V ul)

/-- HOL `dihu4` (pack_defs.hl:112-113): the plain tetrahedral dihedral. -/
def dihu4 (ul : List V3) : ℝ :=
  dihV (elV ul 0) (elV ul 1) (elV ul 2) (elV ul 3)

/-- HOL `cell_params_d` (pack_defs.hl:115-117): like `cell_params` but the
witness list must also have `vl` as an initial sublist. -/
def cellParamsD (V : Set V3) (X : Set V3) (vl : List V3) : ℕ × List V3 :=
  Classical.epsilon fun p =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ initialSublist vl p.2

/-- HOL `dihX` (pack_defs.hl:119-125): the dihedral angle of cell `X` across
the oriented edge `(v0, v1)`, read off from `cell_params_d` at `k = 2,3,4`
(`0` for null cells and `k ≤ 1`). -/
def dihX (V : Set V3) (X : Set V3) (p : V3 × V3) : ℝ := by
  classical
  exact if nullSet X then 0
  else
    let q := cellParamsD V X [p.1, p.2]
    if q.1 = 2 then dihu2 V q.2
    else if q.1 = 3 then dihu3 V q.2
    else if q.1 = 4 then dihu4 q.2
    else 0

/-- HOL `sol0` (pack_defs.hl:128): the regular-tetrahedron solid angle. -/
def sol0 : ℝ := 3 * Real.arccos (1 / 3) - Real.pi

/-- HOL `tau0` (pack_defs.hl:129). -/
def tau0 : ℝ := 4 * Real.pi - 20 * sol0

/-- HOL `mm1` (pack_defs.hl:130). -/
def mm1 : ℝ := sol0 * Real.sqrt 8 / tau0

/-- HOL `mm2` (pack_defs.hl:131). -/
def mm2 : ℝ := (6 * sol0 - Real.pi) * Real.sqrt 2 / (6 * tau0)

/-- HOL `hplus` (pack_defs.hl:132). -/
def hplus : ℝ := 1.3254

/-- HOL `marchal_quartic` (sphere.hl:519; the commented draft at
pack_defs.hl:134-138 differs — this ACTIVE version is ported). -/
def marchalQuartic (h : ℝ) : ℝ :=
  (Real.sqrt 2 - h) * (h - hplus) * (9 * h ^ 2 - 17 * h + 3) /
    ((Real.sqrt 2 - 1) * 5 * (hplus - 1))

/-- HOL `gammaX` (pack_defs.hl:143-145): the weighted cell deficit
`vol X - (2 mm1/pi) total_solid + (8 mm2/pi) sum over edges`. The HL
pattern-lambda `\{u,v}. ...` is rendered by `Classical.epsilon` on the
unfolding `e = {u,v}` (HOL's own pattern abstraction is a choice; the
chapter proves the value order-independent). -/
def gammaX (V : Set V3) (X : Set V3) (f : ℝ → ℝ) : ℝ := by
  classical
  exact volume.real X - (2 * mm1 / Real.pi) * totalSolid V X +
    (8 * mm2 / Real.pi) *
      setSum (edgeX V X) fun e =>
        if e ∈ edgeX V X then
          let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
          dihX V X (q.1, q.2) * f (hl [q.1, q.2])
        else 0

/-- HOL `h0` (pack_defs.hl:147). -/
def h0 : ℝ := 1.26

/-- HOL `lfun` (pack_defs.hl:149). -/
def lfun (h : ℝ) : ℝ := (h0 - h) / (h0 - 1)

/-- HOL `lmfun` (pack_defs.hl:151): `lfun` cut off at `h0`. -/
def lmfun (h : ℝ) : ℝ := if h ≤ h0 then (h0 - h) / (h0 - 1) else 0

/-- HOL `hminus` (pack_defs.hl:153): `@x. 1.2 <= x /\ x < 1.3 /\
marchal_quartic x = lmfun x`. -/
def hminus : ℝ :=
  Classical.epsilon fun x => 1.2 ≤ x ∧ x < 1.3 ∧ marchalQuartic x = lmfun x

/-- HOL `critical_edgeX` (pack_defs.hl:155-157): edges with length in
`[hminus, hplus]`. -/
def criticalEdgeX (V : Set V3) (X : Set V3) : Set (Set V3) :=
  {e | ∃ u v : V3, e = {u, v} ∧ e ∈ edgeX V X ∧
    hminus ≤ hl [u, v] ∧ hl [u, v] ≤ hplus}

/-- HOL `subcritical_edgeX` (pack_defs.hl:159-160): edges shorter than
`hminus`. -/
def subcriticalEdgeX (V : Set V3) (X : Set V3) : Set (Set V3) :=
  {e | ∃ u v : V3, e = {u, v} ∧ e ∈ edgeX V X ∧ hl [u, v] < hminus}

/-- HOL `critical_weight` (pack_defs.hl:162-163): `1/CARD(critical_edgeX)`. -/
def criticalWeight (V : Set V3) (X : Set V3) : ℝ :=
  1 / (Nat.card (criticalEdgeX V X) : ℝ)

/-- HOL `bump` (pack_defs.hl:165). -/
def bump (h : ℝ) : ℝ :=
  0.005 * (1 - (h - h0) ^ 2 / (hplus - h0) ^ 2)

/-- HOL `critical_edge_y` (pack_defs.hl:167). -/
def criticalEdgeY (y : ℝ) : Prop := 2 * hminus ≤ y ∧ y ≤ 2 * hplus

/-- HOL `wtcount3_y` (pack_defs.hl:169-172). -/
def wtcount3Y (y1 y2 y3 : ℝ) : ℕ := by
  classical
  exact (if criticalEdgeY y1 then 1 else 0) +
    (if criticalEdgeY y2 then 1 else 0) +
    (if criticalEdgeY y3 then 1 else 0)

/-- HOL `wtcount6_y` (pack_defs.hl:174-175). -/
def wtcount6Y (y1 y2 y3 y4 y5 y6 : ℝ) : ℕ :=
  wtcount3Y y1 y2 y3 + wtcount3Y y4 y5 y6

/-- HOL `cell_cluster` (pack_defs.hl:177-178): all cells having `e` as a
critical edge. -/
def cellCluster (V : Set V3) (e : Set V3) : Set (Set V3) :=
  {X | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V}

/-- HOL `beta_bump_v1` (pack_defs.hl:180-187): the bump correction
`bump (radV e) - bump (radV e')` on the critical-edge pair `(e, e')` of a
cell whose other edges are subcritical. -/
def betaBumpV1 (V : Set V3) (e : Set V3) (X : Set V3) : ℝ := by
  classical
  exact let e' := VX V X \ e
  if X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      e' ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = e' ∨ f ∈ subcriticalEdgeX V X then
    bump (radV e) - bump (radV e')
  else 0

/-- HOL `cluster_gamma` (pack_defs.hl:189-190). -/
def clusterGamma (V : Set V3) (e : Set V3) (Z : Set (Set V3)) : ℝ :=
  setSum Z fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X

/-- HOL `cell_cluster_inequality` (pack_defs.hl:192-193). -/
def cellClusterInequality (V : Set V3) : Prop :=
  ∀ e : Set V3, 0 ≤ clusterGamma V e (cellCluster V e)

/-- HOL `lmfun_inequality` (pack_defs.hl:195-197). -/
def lmfunInequality (V : Set V3) : Prop :=
  ∀ u ∈ V, setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
      (fun v => lmfun (hl [u, v])) ≤ 12

/-- HOL `ball_annulus` (pack_defs.hl:199-200). -/
def ballAnnulus : Set V3 := Metric.closedBall 0 (2 * h0) \ Metric.ball 0 2

/-- HOL `local_annulus_inequality` (pack_defs.hl:202-203). -/
def localAnnulusInequality (V : Set V3) : Prop :=
  setSum V (fun v => lmfun (hl [0, v])) ≤ 12


/-- HOL `TSKAJXY_statement` (pack_concl.hl:224-231, a `new_definition` of a
proposition). -/
def TSKAJXY_statement : Prop :=
  ∀ (V : Set V3) (X : Set V3), saturated V → Packing V → X ∈ mcellSet V →
    criticalEdgeX V X = ∅ → gammaX V X lmfun ≥ 0

end Kepler.Text
end
