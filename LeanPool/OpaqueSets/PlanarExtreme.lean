/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarContactMass
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.Convex.Between

/-! The part of a planar body away from an extreme point has a compact
convex hull missing that point. Its nearest point gives a whole strip of
test lines forcing mass in any prescribed small disk about the extreme
point. This argument applies to extreme points on a flat face endpoint. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace

/-- The convex hull of a compact planar set is compact. By Carathéodory
it is the finite union of the compact images of at most three vertices
and their barycentric coordinates. -/
theorem planar_compact_convexHull {S : Set (Space 2)} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let C (n : ℕ) := {a : Fin n → Space 2 | ∀ i, a i ∈ S}
  let f (n : ℕ) (z : (Fin n → ℝ) × (Fin n → Space 2)) := ∑ i, z.1 i • z.2 i
  let simplex (n : ℕ) := {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hsimp (n : ℕ) : IsCompact (simplex n) := by
    have hrange : (Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) => t.weights)
        : Set (Fin n → ℝ)) = simplex n := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      ext w
      simp [simplex]
    rw [← hrange]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  let M (n : ℕ) := f n '' (simplex n ×ˢ C n)
  have hm (n : ℕ) : IsCompact (M n) := by
    have hC : IsCompact (C n) := isCompact_pi_infinite (fun _ => hS)
    apply ((hsimp n).prod hC).image
    dsimp [f]
    fun_prop
  have hset : convexHull ℝ S = ⋃ n : Fin 4, M n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, fi, z, w, hz, hi, hw, hs, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let := fi
      have hn : Fintype.card ι ≤ 3 := by
        have h := hi.card_le_finrank_succ
        have h' := (vectorSpan ℝ (range z)).finrank_le
        have hd : Module.finrank ℝ (Space 2) = 2 := by simp [Space]
        omega
      let e := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨⟨Fintype.card ι, by omega⟩, (w ∘ e, z ∘ e), ⟨?_,?_⟩,?_⟩
      · exact ⟨fun i => (hw (e i)).le, (e.sum_comp w).trans hs⟩
      · exact fun i => hz ⟨e i, rfl⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans hx
    · intro hx
      obtain ⟨n, ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩⟩ := mem_iUnion.mp hx
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ S (hz i))
  rw [hset]
  exact isCompact_iUnion fun n => hm n.val

/-- Three distinct extreme points of a convex planar set are noncollinear. -/
theorem extreme_noncollinear {K : Set (Space 2)} {x y z : Space 2}
    (hx : x ∈ K.extremePoints ℝ) (hy : y ∈ K.extremePoints ℝ) (hz : z ∈ K.extremePoints ℝ)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : ¬ Collinear ℝ ({x, y, z} : Set (Space 2)) := by
  intro h
  obtain ⟨hx', hx''⟩ := mem_extremePoints_iff_forall_segment.mp hx
  obtain ⟨hy', hy''⟩ := mem_extremePoints_iff_forall_segment.mp hy
  obtain ⟨hz', hz''⟩ := mem_extremePoints_iff_forall_segment.mp hz
  have hyx := hxy.symm
  have hzy := hyz.symm
  have hzx := hxz.symm
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · rcases hy'' x hx' z hz' h.mem_segment with h | h <;> tauto
  · rcases hz'' y hy' x hx' h.mem_segment with h | h <;> tauto
  · rcases hx'' z hz' y hy' h.mem_segment with h | h <;> tauto

/-- Every nonempty compact convex set that is not the hull of three
points has four distinct extreme points. Every triple of the four is in
general position. This includes bodies with infinitely many extreme points. -/
theorem four_extreme_of_nontriangle {K : Set (Space 2)} (hK : IsCompact K)
    (hc : Convex ℝ K) (hn : K.Nonempty)
    (hnot : ∀ a b c : Space 2, K ≠ convexHull ℝ {a, b, c}) :
    ∃ x : Fin 4 → Space 2, Function.Injective x ∧ (∀ i, x i ∈ K.extremePoints ℝ) ∧
      ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ ({x i, x j, x k} : Set (Space 2)) := by
  classical
  have fresh (a b c : Space 2) (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ)
      (hc' : c ∈ K.extremePoints ℝ) : ∃ x ∈ K.extremePoints ℝ, x ∉ ({a, b, c} : Set (Space 2)) := by
    by_contra! hin
    have hs : ({a, b, c} : Set (Space 2)).Finite := by simp
    have hsub := closure_minimal (convexHull_mono (𝕜 := ℝ) hin) (hs.isCompact_convexHull ℝ).isClosed
    rw [closure_convexHull_extremePoints hK hc] at hsub
    apply hnot a b c
    apply Set.Subset.antisymm hsub (convexHull_min _ hc)
    intro q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> exact extremePoints_subset (by assumption)
  obtain ⟨a, ha⟩ := hK.extremePoints_nonempty hn
  obtain ⟨b, hb, hb'⟩ := fresh a a a ha ha ha
  obtain ⟨c, hc', hc''⟩ := fresh a b b ha hb hb
  obtain ⟨d, hd, hd'⟩ := fresh a b c ha hb hc'
  simp at hb' hc'' hd'
  let x : Fin 4 → Space 2 := ![a, b, c, d]
  have hi : Function.Injective x := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [x, eq_comm]
  have hx (i : Fin 4) : x i ∈ K.extremePoints ℝ := by fin_cases i <;> assumption
  refine ⟨x, hi, hx,?_⟩
  intro i j k hij hjk hik
  exact extreme_noncollinear (hx i) (hx j) (hx k) (hi.ne hij) (hi.ne hjk) (hi.ne hik)

/-- At every extreme point and on every disk with a point of the body
outside its concentric half-sized disk, there is a test strip of positive
width ending at the extreme point. All sufficiently deep projected offsets
within that strip come only from the half-sized disk. -/
theorem extreme_test_strip {K : Set (Space 2)} (hK : IsCompact K) (hc : Convex ℝ K)
    {p : Space 2} (hp : p ∈ K.extremePoints ℝ) {r : ℝ} (hr : 0 < r)
    (hn : (K \ Metric.ball p (r / 2)).Nonempty) :
    ∃ α d : ℝ, 0 < d ∧ Icc (proj α p - d) (proj α p) ⊆ proj α '' K ∧
      ∀ q ∈ K, proj α p - proj α q < d → dist q p < r / 2 := by
  let S := K \ Metric.ball p (r / 2)
  let C := convexHull ℝ S
  have hpc := (hc.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hp).2
  have hsub : S ⊆ K \ {p} := by
    intro q hq
    refine ⟨hq.1,?_⟩
    rintro rfl
    exact hq.2 (Metric.mem_ball_self (half_pos hr))
  have hpC : p ∉ C := fun h => hpc (convexHull_mono hsub h)
  obtain ⟨q₀, hq₀⟩ := hn
  have hqC : q₀ ∈ C := subset_convexHull ℝ S hq₀
  have hCc : IsCompact C := planar_compact_convexHull (hK.diff Metric.isOpen_ball)
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨q₀, hqC⟩ hCc.isComplete
    (convex_convexHull ℝ S) p
  let s : Seg := ⟨y, p⟩
  let d := dist p y
  have hd : 0 < d := dist_pos.mpr (fun he => hpC (he.symm ▸ hy))
  have hlen : s.len = d := dist_comm _ _
  have hv : p - y = d • dirVec s.angle := by
    have h0 := s.diff_zero_eq_len_mul_cos
    have h1 := s.diff_one_eq_len_mul_sin
    rw [hlen] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hpy : proj s.angle p - proj s.angle y = d := by
    rw [← proj_sub, hv, proj_smul, proj_eq_inner, real_inner_self_eq_norm_sq, norm_dirVec]
    ring
  have hsep (q : Space 2) (hq : q ∈ C) : proj s.angle q ≤ proj s.angle y := by
    have h := ((norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ S) hy).mp hmin) q hq
    rw [hv, real_inner_smul_left, real_inner_comm (q - y) (dirVec s.angle), ← proj_eq_inner,
      proj_sub]
      at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hd)
  refine ⟨s.angle, d, hd,?_,?_⟩
  · let t : Seg := ⟨q₀, p⟩
    have him : proj s.angle '' t.toSet ⊆ proj s.angle '' K :=
      image_mono (hc.segment_subset hq₀.1 (extremePoints_subset hp))
    rw [t.proj_image_toSet] at him
    intro a ha
    apply him
    have hq := hsep q₀ hqC
    exact ⟨(min_le_left _ _).trans (by linarith [ha.1]), ha.2.trans (le_max_right _ _)⟩
  · intro q hq hlevel
    by_contra! hfar
    have hqS : q ∈ S := ⟨hq, fun h => (not_lt_of_ge hfar) (Metric.mem_ball.mp h)⟩
    linarith [hsep q (subset_convexHull ℝ S hqS)]

/-- A small neighborhood of each fixed extreme point carries a uniformly
positive amount of every finite opaque barrier unless the whole barrier
already exceeds the angular lower bound by a positive body-dependent
constant. -/
theorem extreme_disk_mass_or_gap {K : Set (Space 2)} (hK : IsCompact K) (hc : Convex ℝ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4) {p : Space 2} (hp : p ∈ K.extremePoints ℝ)
    {r : ℝ} (hr : 0 < r) (hn : (K \ Metric.ball p (r / 2)).Nonempty) :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧ ∀ F : List Seg, AlmostOpaque K F 0 →
      b ≤ totalLen (splitListDisk p r F).1 ∨
      (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 + ε ≤ totalLen F := by
  obtain ⟨α, d, hd, hstrip, hcap⟩ := extreme_test_strip hK hc hp hr hn
  let z := min 1 (min (d / 16) (r / 16))
  have hz : 0 < z := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hz1 : z ≤ 1 := min_le_left _ _
  have hzd : z ≤ d / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hzr : z ≤ r / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have he : 0 < 1 - Real.cos (z / 2) := lt_of_lt_of_le (by positivity) (one_sub_cos_half_lower hz.le
    hz1)
  refine ⟨(d / 4) / 2, (1 - Real.cos (z / 2)) * ((d / 4) / 2), by positivity, mul_pos he
    (by positivity),?_⟩
  intro F hop
  apply contact_disk_mass_or_gap (β := d / 4) hK ⟨p, extremePoints_subset hp⟩ hc hdiam hz hz1
    (by positivity) hr.le α p
    (fun q hq => hstrip ⟨by linarith [hq.1], hq.2⟩) _ F hop
  intro q hq hdepth
  linarith [hcap q hq (by linarith)]

/-- A small neighborhood of each fixed extreme point carries a uniformly
positive amount of every finite opaque barrier unless the whole barrier
already exceeds the angular lower bound by a positive body-dependent
constant. -/
theorem extreme_partition_mass_or_gap {K : Set (Space 2)} (hK : IsCompact K) (hc : Convex ℝ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4) {p : Space 2} (hp : p ∈ K.extremePoints ℝ)
    {r : ℝ} (hr : 0 < r) (hn : (K \ Metric.ball p (r / 2)).Nonempty) :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧ ∀ F D E : List Seg, AlmostOpaque K F 0 →
      totalLen D + totalLen E = totalLen F →
      (∀ θ, unionProj D θ ∪ unionProj E θ = unionProj F θ) →
      (∀ s ∈ E, ∀ q ∈ s.toSet, r ≤ dist q p) → b ≤ totalLen D ∨
      (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 + ε ≤ totalLen F := by
  obtain ⟨α, d, hd, hstrip, hcap⟩ := extreme_test_strip hK hc hp hr hn
  let z := min 1 (min (d / 16) (r / 16))
  have hz : 0 < z := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hz1 : z ≤ 1 := min_le_left _ _
  have hzd : z ≤ d / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hzr : z ≤ r / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have he : 0 < 1 - Real.cos (z / 2) := lt_of_lt_of_le (by positivity) (one_sub_cos_half_lower hz.le
    hz1)
  refine ⟨(d / 4) / 2, (1 - Real.cos (z / 2)) * ((d / 4) / 2), by positivity, mul_pos he
    (by positivity),?_⟩
  intro F D E hop hlen hproj hext
  have h := contact_partition_mass_or_gap (β := d / 4) hK ⟨p, extremePoints_subset hp⟩ hc hdiam hz
    hz1 (by positivity) α p
    (fun q hq => hstrip ⟨by linarith [hq.1], hq.2⟩) (fun q hq hdepth => by
      linarith [hcap q hq (by linarith)]) F D E le_rfl hop hlen hproj hext
  simpa only [mul_zero, add_zero] using h

end OpaqueSets
