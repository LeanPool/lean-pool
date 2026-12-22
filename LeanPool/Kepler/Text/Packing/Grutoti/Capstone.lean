/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: PivotCell, Capstone, Reuhady
module

public import LeanPool.Kepler.Text.Packing.Grutoti.CapWedgeVol

/-! ### Section: `PivotCell` -/

@[expose] public section

section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

private theorem p23_pivot_mid_dist (a b : V3) :
    dist (a + (1 / 2 : ℝ) • (b - a)) a = hl [a, b] := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num), HL_2, dist_eq_norm, norm_sub_rev]; ring

private theorem p23_pivot_mid_dist' (a b : V3) :
    dist (a + (1 / 2 : ℝ) • (b - a)) b = hl [a, b] := by
  rw [dist_eq_norm, show a + (1 / 2 : ℝ) • (b - a) - b = (1 / 2 : ℝ) • (a - b) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), HL_2, dist_eq_norm]; ring

private theorem p23_pivot_mid_dot_fwd (a b : V3) :
    (a + (1 / 2 : ℝ) • (b - a) - a) ⬝ᵥ (b - a) = dist a b * dist a b / 2 := by
  have h1 : inner ℝ (a + (1 / 2 : ℝ) • (b - a) - a) (b - a) = dist a b * dist a b / 2 := by
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
      dist_eq_norm, norm_sub_rev]; ring
  rw [← inner_eq_dot]; exact h1

private theorem p23_pivot_mid_dot_rev (a b : V3) :
    (a + (1 / 2 : ℝ) • (b - a) - b) ⬝ᵥ (a - b) = dist a b * dist a b / 2 := by
  have h1 : inner ℝ (a + (1 / 2 : ℝ) • (b - a) - b) (a - b) = dist a b * dist a b / 2 := by
    rw [show a + (1 / 2 : ℝ) • (b - a) - b = (1 / 2 : ℝ) • (a - b) by module,
      real_inner_smul_left, real_inner_self_eq_norm_mul_norm, dist_eq_norm]; ring
  rw [← inner_eq_dot]; exact h1

private theorem p23_pivot_mid_rconeGt (a b : V3) {t : ℝ} (hab : a ≠ b) (ht1 : t < 1) :
    a + (1 / 2 : ℝ) • (b - a) ∈ rconeGt a b t := by
  change _ < _
  have hL : (0 : ℝ) < dist a b := dist_pos.mpr hab
  rw [p23_pivot_mid_dot_fwd, p23_pivot_mid_dist, HL_2, dist_comm b a]
  nlinarith [mul_pos hL hL]

private theorem p23_pivot_mid_hull2 (a b : V3) :
    a + (1 / 2 : ℝ) • (b - a) ∈ convexHull ℝ ({a, b} : Set V3) := by
  rw [convexHull_pair, mem_segment_iff_div]
  exact ⟨1, 1, zero_le_one, zero_le_one, by norm_num, by field_simp; module⟩

private theorem p23_pivot_mid_mem_mcell2shape {x y c1 c2 : V3} {t : ℝ} (ht1 : t ≤ 1) :
    x + (1 / 2 : ℝ) • (y - x) ∈
      (rconeGe x y t ∩ rconeGe y x t ∩ affGe {x, y} {c1, c2} : Set V3) := by
  refine ⟨⟨?_, ?_⟩, CONVEX_HULL_4_SUBSET_AFF_GE_2_2 x y c1 c2
    (convexHull_mono (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto) (p23_pivot_mid_hull2 x y))⟩
  · change _ ≤ _
    rw [p23_pivot_mid_dot_fwd, p23_pivot_mid_dist, HL_2, dist_comm y x]
    nlinarith [dist_nonneg (x := x) (y := y)]
  · change _ ≤ _
    rw [p23_pivot_mid_dot_rev, p23_pivot_mid_dist', HL_2]
    nlinarith [dist_nonneg (x := x) (y := y)]

theorem p23_pivot_perm_pack {V : Set V3} {a b : V3} {vl : List V3}
    (hb : barV V 3 vl) (htr : truncateSimplex 1 vl = [a, b]) :
    initialSublist [a, b] vl ∧ elV vl 0 = a ∧ elV vl 1 = b := by
  obtain ⟨hinit, -⟩ := p23_trunc_init_len 1 vl (by have := hb.1; omega)
  rw [htr] at hinit
  obtain ⟨v0, v1, v2, v3, hv⟩ := BARV_3_EXPLICIT V vl hb
  have h1 : [v0, v1] = [a, b] := ((TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2.symm.trans (hv ▸
    htr))
  injection h1 with ha hb'; injection hb' with hb2
  exact ⟨hinit, by simp [hv, elV, ha], by simp [hv, elV, hb2]⟩

private theorem p23_pivot_trunc2_form {V : Set V3} {u0 u1 : V3} {ul : List V3}
    (hb : barV V 3 ul) (htr1 : truncateSimplex 1 ul = [u0, u1]) :
    truncateSimplex 2 ul = [u0, u1, elV ul 2] := by
  obtain ⟨v0, v1, v2, v3, hvul⟩ := BARV_3_EXPLICIT V ul hb
  have h1 : [v0, v1] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2.symm.trans (hvul ▸
    htr1)
  injection h1 with ha hb; injection hb with hc _
  rw [hvul, (TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2, ha, hc]; simp [elV]

private theorem p23_pivot_setOfList4_form {V : Set V3} {u0 u1 : V3} {ul : List V3}
    (hb : barV V 3 ul) (htr1 : truncateSimplex 1 ul = [u0, u1]) :
    (ul.toFinset : Set V3) = ({u0, u1, elV ul 2, elV ul 3} : Set V3) := by
  obtain ⟨v0, v1, v2, v3, hvul⟩ := BARV_3_EXPLICIT V ul hb
  have h1 : [v0, v1] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2.symm.trans (hvul ▸
    htr1)
  injection h1 with ha hb; injection hb with hc _
  ext w; simp [hvul, elV, ha, hc]

private theorem not_nullSet_empty_elim {X : Set V3} (hnnX : ¬ nullSet X) (h : X = ∅) : False :=
  hnnX (h ▸ measure_empty)

private theorem cellParams_spec {V : Set V3} {X : Set V3} (hm : X ∈ mcellSet V) :
    (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 := by
  obtain ⟨j, wl, hXw, hbarw⟩ := hm
  exact Classical.epsilon_spec
    (p := fun p : ℕ × List V3 => p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2)
    ⟨(min j 4, wl), by omega, hbarw, by rw [hXw, p23_mcell_reduce]⟩

private theorem cellParamsD_spec {V : Set V3} {X : Set V3} {u0 u1 : V3}
    (hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [u0, u1] p.2) :
    (cellParamsD V X [u0, u1]).1 ≤ 4 ∧ barV V 3 (cellParamsD V X [u0, u1]).2 ∧
      X = mcell (cellParamsD V X [u0, u1]).1 V (cellParamsD V X [u0, u1]).2 ∧
      initialSublist [u0, u1] (cellParamsD V X [u0, u1]).2 :=
  Classical.epsilon_spec hwit

private theorem mcell2_cap_eq {V : Set V3} {u0 u1 : V3} {r d : ℝ} {X : Set V3} {ul : List V3}
    (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d < 1) (hne : u0 ≠ u1) (hnnX : ¬ nullSet X)
    (hp : Packing V) (hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (hqbar : barV V 3 ul) (hinit : initialSublist [u0, u1] ul) (hXm : X = mcell 2 V ul) :
    X ⊆ (affineSpan ℝ ({u0, u1, mxi V ul, omegaListN V ul 3} : Set V3)) ∧
    X ∩ grutotiConicCap u0 u1 r d =
      (affGe {u0, u1} {mxi V ul, omegaListN V ul 3} : Set V3) ∩ grutotiConicCap u0 u1 r d := by
  have htr1 : truncateSimplex 1 ul = [u0, u1] := p23_trunc1_of_init hinit
  have hfam : ul ∈ p23Fam V u0 u1 := ⟨hqbar, htr1⟩
  have hd0 : hdV ul = u0 := p23_hdV_eq_u0 hfam
  have hd1v : hdV ul.tail = u1 := p23_hdTail_eq_u1 hfam
  rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2] at hXm
  by_cases hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · simp only [hcond, and_self, ↓reduceIte] at hXm
    rw [htr1, hd0, hd1v] at hXm
    obtain ⟨yl, hyl⟩ := hinit
    have hu0V : u0 ∈ V := BARV_SUBSET V 3 ul hqbar (by rw [hyl]; simp)
    have hu1V : u1 ∈ V := BARV_SUBSET V 3 ul hqbar (by rw [hyl]; simp)
    have hcapcone := p23_cap_sub_rconeGe2 (Packing.dist_ge_two hp hu0V hu1V hne) hr1 hd hw1
      (by rw [HL_2]; positivity) (lt_of_le_of_lt hw1 hd1)
    refine ⟨fun z hz => p23_affGe_mem_affineSpan2 (hXm ▸ hz).2, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨hzX, hzD⟩; exact ⟨(hXm ▸ hzX).2, hzD⟩
    · rintro z ⟨hzL, hzD⟩; exact ⟨hXm.symm ▸ ⟨⟨(hcapcone hzD).1, (hcapcone hzD).2⟩, hzL⟩, hzD⟩
  · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hXm))

private theorem mcell3_hull_eq {V : Set V3} {u0 u1 : V3} {X : Set V3} {ul : List V3}
    (hnnX : ¬ nullSet X) (hqbar : barV V 3 ul) (htr1 : truncateSimplex 1 ul = [u0, u1])
    (hXm : X = mcell 3 V ul) :
    X = convexHull ℝ ({u0, u1, elV ul 2, mxi V ul} : Set V3) := by
  rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3] at hXm
  by_cases hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · simp only [hcond, and_self, ↓reduceIte] at hXm
    rw [p23_pivot_trunc2_form hqbar htr1] at hXm
    have hsets : ([u0, u1, elV ul 2].toFinset : Set V3) ∪ {mxi V ul} = ({u0, u1, elV ul 2, mxi V ul}
      : Set V3) := by
      ext w; simp; tauto
    rwa [hsets] at hXm
  · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hXm))

private theorem mcell4_hull_eq {V : Set V3} {u0 u1 : V3} {X : Set V3} {ul : List V3}
    (hnnX : ¬ nullSet X) (hqbar : barV V 3 ul) (htr1 : truncateSimplex 1 ul = [u0, u1])
    (hXm : X = mcell 4 V ul) :
    X = convexHull ℝ ({u0, u1, elV ul 2, elV ul 3} : Set V3) := by
  rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 (Nat.le_refl 4), mcell4] at hXm
  by_cases hcond : hl ul < Real.sqrt 2
  · simpa [hcond, p23_pivot_setOfList4_form hqbar htr1] using hXm
  · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hXm))

private theorem not_coplanar_of_hull {X : Set V3} {a b c d : V3} (hnnX : ¬ nullSet X)
    (hX : X = convexHull ℝ ({a, b, c, d} : Set V3)) :
    ¬ Coplanar ℝ ({a, b, c, d} : Set V3) := fun hcop =>
  hnnX (p23_coplanar_affineSpan_null hcop
    (hX ▸ convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)))

private theorem not_nullSet_of_vol_pos {S : Set V3} (hpos : 0 < volume.real S) : ¬ nullSet S := by
  intro hn; rw [Measure.real_def, show volume S = 0 from hn] at hpos; simp at hpos

theorem p23_pivot_cell_nn (V : Set V3) (u0 u1 : V3) (r d : ℝ) (X : Set V3)
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d < 1)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (hnnX : ¬ nullSet X)
    (hp : Packing V) (hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (hm : X ∈ mcellSet V) (hu0 : u0 ∈ VX V X) (hu1 : u1 ∈ VX V X)
    (hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [u0, u1] p.2) :
    ¬ nullSet (X ∩ grutotiConicCap u0 u1 r d) := by
  set m : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hmball : m ∈ Metric.ball u0 (Real.sqrt 2) := by
    rw [Metric.mem_ball, p23_pivot_mid_dist]; exact hhl
  have hkge2 : 2 ≤ (cellParams V X).1 := p23_edge_cell_k_ge_two V X u0 u1 hm hu0 hu1 hne
  obtain ⟨hcple, hcpbar, hcpX⟩ := cellParams_spec hm
  have hcp0 : (cellParams V X).1 ≠ 0 := by omega
  have hu0L : u0 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set V3)
    := by
    simpa [VX, hnnX, hcp0] using hu0
  have hu1L : u1 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set V3)
    := by
    simpa [VX, hnnX, hcp0] using hu1
  have hmhull : m ∈ convexHull ℝ ({u0, u1} : Set V3) := p23_pivot_mid_hull2 u0 u1
  have hmX : m ∈ X := by
    have hcp_cases : (cellParams V X).1 = 2 ∨ (cellParams V X).1 = 3 ∨ (cellParams V X).1 = 4 := by
      omega
    rcases hcp_cases with hcp2 | hcp3 | hcp4
    · rw [hcp2] at hu0L hu1L
      obtain ⟨w0, w1, w2, w3, hwv⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hcpbar
      have htr1f : truncateSimplex 1 (cellParams V X).2 = [w0, w1] :=
        hwv ▸ (TRUNCATE_SIMPLEX_EXPLICIT_1 w0 w1 w2 w3).2.2
      have hhd0 : hdV (cellParams V X).2 = w0 := by rw [hwv]; simp [hdV]
      have hhd1 : hdV (cellParams V X).2.tail = w1 := by rw [hwv]; simp [hdV]
      have hsu : u0 = w0 ∨ u0 = w1 := by simpa [htr1f] using hu0L
      have hsu1 : u1 = w0 ∨ u1 = w1 := by simpa [htr1f] using hu1L
      rw [hcpX, hcp2, (MCELL_EXPLICIT 2 V _).2.2.1, mcell2]
      by_cases hcond : hl (truncateSimplex 1 (cellParams V X).2) < Real.sqrt 2 ∧
          Real.sqrt 2 ≤ hl (cellParams V X).2
      · have ht1' : hl (truncateSimplex 1 (cellParams V X).2) / Real.sqrt 2 ≤ 1 :=
          le_of_lt ((div_lt_iff₀ (by positivity)).mpr (by simpa using hcond.1))
        simp only [hcond, and_self, ↓reduceIte]
        rw [hhd0, hhd1]
        rcases hsu with rfl | rfl <;> rcases hsu1 with rfl | rfl
        · exact absurd rfl hne
        · exact p23_pivot_mid_mem_mcell2shape ht1'
        · rw [show m = u1 + (1 / 2 : ℝ) • (u0 - u1) by dsimp [m]; module]
          exact p23_pivot_mid_mem_mcell2shape ht1'
        · exact absurd rfl hne
      · exact False.elim (not_nullSet_empty_elim hnnX (by
          rw [hcpX, hcp2, (MCELL_EXPLICIT 2 V _).2.2.1, mcell2]; simp [hcond]))
    · rw [hcp3] at hu0L hu1L
      rw [hcpX, hcp3, (MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3]
      by_cases hcond : hl (truncateSimplex 2 (cellParams V X).2) < Real.sqrt 2 ∧
          Real.sqrt 2 ≤ hl (cellParams V X).2
      · simp only [hcond, and_self, ↓reduceIte]
        refine convexHull_mono (fun z hz => Set.mem_union_left _ ?_) hmhull
        rcases hz with rfl | rfl <;> assumption
      · exact False.elim (not_nullSet_empty_elim hnnX (by
          rw [hcpX, hcp3, (MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3]; simp [hcond]))
    · rw [hcp4] at hu0L hu1L
      rw [hcpX, hcp4, (MCELL_EXPLICIT 4 V _).2.2.2.2 (Nat.le_refl 4), mcell4]
      by_cases hcond : hl (cellParams V X).2 < Real.sqrt 2
      · simp only [hcond, ↓reduceIte]
        obtain ⟨⟨tl4, htl4⟩, -⟩ := p23_trunc_init_len 3 (cellParams V X).2 (by
          have := hcpbar.1
          omega)
        refine convexHull_mono (fun z hz => ?_) hmhull
        rcases hz with rfl | rfl
        · simp only [Finset.mem_coe, List.mem_toFinset] at hu0L ⊢; rw [htl4]; exact
          List.mem_append.mpr (Or.inl hu0L)
        · simp only [Finset.mem_coe, List.mem_toFinset] at hu1L ⊢; rw [htl4]; exact
          List.mem_append.mpr (Or.inl hu1L)
      · exact False.elim (not_nullSet_empty_elim hnnX (by
          rw [hcpX, hcp4, (MCELL_EXPLICIT 4 V _).2.2.2.2 (Nat.le_refl 4), mcell4]; simp [hcond]))
  obtain ⟨hq4le, hqbar, hqXm, hqinit⟩ := cellParamsD_spec hwit
  set ul := (cellParamsD V X [u0, u1]).2
  have htr1 : truncateSimplex 1 ul = [u0, u1] := p23_trunc1_of_init hqinit
  have hq_cases : (cellParamsD V X [u0, u1]).1 = 0 ∨ (cellParamsD V X [u0, u1]).1 = 1 ∨
      (cellParamsD V X [u0, u1]).1 = 2 ∨ (cellParamsD V X [u0, u1]).1 = 3 ∨
      (cellParamsD V X [u0, u1]).1 = 4 := by omega
  rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4
  · rw [hq0, (MCELL_EXPLICIT 0 V ul).1, mcell0] at hqXm
    obtain ⟨yl, hyl⟩ := hqinit
    have hhd : hdV ul = u0 := by rw [hyl]; simp [hdV]
    exact absurd hmball (hhd ▸ (hqXm ▸ hmX).2)
  · rw [hq1, (MCELL_EXPLICIT 1 V ul).2.1, mcell1] at hqXm
    by_cases hcond1 : Real.sqrt 2 ≤ hl ul
    · obtain ⟨yl, hyl⟩ := hqinit
      have hhd0 : hdV ul = u0 := by rw [hyl]; simp [hdV]
      have hhd1 : hdV ul.tail = u1 := by rw [hyl]; simp [hdV]
      simp only [hcond1, ↓reduceIte] at hqXm
      rw [hhd0, hhd1, htr1] at hqXm
      exact absurd (p23_pivot_mid_rconeGt u0 u1 hne (lt_of_le_of_lt hw1 hd1)) (hqXm ▸ hmX).2
    · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond1] using hqXm))
  · obtain ⟨hXspan, heq⟩ := mcell2_cap_eq hr1 hd hd1 hne hnnX hp hw1 hqbar hqinit (hq2 ▸ hqXm)
    have hpos := CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 u0 u1 (mxi V ul) (omegaListN V ul 3) r d
      hr hd1 hd.le (fun hcp' => hnnX (p23_coplanar_affineSpan_null hcp' hXspan))
    have hsub : grutotiConicCap u0 u1 r d ∩
        convexHull ℝ ({u0, u1, mxi V ul, omegaListN V ul 3} : Set V3) ⊆
        X ∩ grutotiConicCap u0 u1 r d := fun _ ⟨hzD, hzh⟩ =>
      heq ▸ ⟨CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 (mxi V ul) (omegaListN V ul 3) hzh, hzD⟩
    exact fun hnull => not_nullSet_of_vol_pos hpos (measure_mono_null hsub hnull)
  · have hXhull := mcell3_hull_eq hnnX hqbar htr1 (hq3 ▸ hqXm)
    have hpos := CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 u0 u1 (elV ul 2) (mxi V ul) r d
      hr hd1 hd.le (not_coplanar_of_hull hnnX hXhull)
    rw [← hXhull, Set.inter_comm] at hpos
    exact not_nullSet_of_vol_pos hpos
  · have hXhull := mcell4_hull_eq hnnX hqbar htr1 (hq4 ▸ hqXm)
    have hpos := CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 u0 u1 (elV ul 2) (elV ul 3) r d
      hr hd1 hd.le (not_coplanar_of_hull hnnX hXhull)
    rw [← hXhull, Set.inter_comm] at hpos
    exact not_nullSet_of_vol_pos hpos

theorem p23_pivot_cell_eq (V : Set V3) (u0 u1 : V3) (r d : ℝ) (X : Set V3)
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d < 1)
    (hne : u0 ≠ u1) (hnnX : ¬ nullSet X)
    (hn : ¬ nullSet (X ∩ grutotiConicCap u0 u1 r d))
    (hp : Packing V)
    (hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (hw3 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d)
    (hw4 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d)
    (hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [u0, u1] p.2) :
    volume.real (X ∩ grutotiConicCap u0 u1 r d) =
      volume.real (grutotiConicCap u0 u1 r d) * dihX V X (u0, u1) / (2 * Real.pi) := by
  obtain ⟨hq4le, hqbar, hXm, hinit⟩ := cellParamsD_spec hwit
  set ul := (cellParamsD V X [u0, u1]).2 with huldef
  have htr1 : truncateSimplex 1 ul = [u0, u1] := p23_trunc1_of_init hinit
  have hfam : ul ∈ p23Fam V u0 u1 := ⟨hqbar, htr1⟩
  have hq_cases : (cellParamsD V X [u0, u1]).1 = 0 ∨ (cellParamsD V X [u0, u1]).1 = 1 ∨
      (cellParamsD V X [u0, u1]).1 = 2 ∨ (cellParamsD V X [u0, u1]).1 = 3 ∨
      (cellParamsD V X [u0, u1]).1 = 4 := by omega
  rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4
  · refine False.elim (not_nullSet_empty_elim hn (Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzX,
    hzD⟩ => ?_))
    rw [hq0, (MCELL_EXPLICIT 0 V ul).1, mcell0] at hXm
    have hzm : z ∈ rogers V ul \ Metric.ball (hdV ul) (Real.sqrt 2) := hXm ▸ hzX
    rw [p23_hdV_eq_u0 hfam] at hzm
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact hzm.2 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hzD.1)
      (lt_of_le_of_lt hr1 h1)))
  · refine False.elim (not_nullSet_empty_elim hn ?_)
    rw [hq1, (MCELL_EXPLICIT 1 V ul).2.1, mcell1] at hXm
    by_cases hhl2 : Real.sqrt 2 ≤ hl ul
    · simp only [hhl2, ↓reduceIte] at hXm
      rw [p23_hdV_eq_u0 hfam, p23_hdTail_eq_u1 hfam, htr1] at hXm
      exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzX, hzD⟩ =>
        (hXm ▸ hzX).2 (grutoti_cap_rcone_mono u0 u1 r (hl [u0, u1] / Real.sqrt 2) d hw1 hzD)
    · simp [hXm, hhl2]
  · obtain ⟨hXspan, heq⟩ := mcell2_cap_eq hr1 hd hd1 hne hnnX hp hw1 hqbar hinit (hq2 ▸ hXm)
    obtain ⟨hc1, hc2, -, hpl⟩ := p23_quartet_nondeg hne hXspan hnnX
    have hdihX : dihX V X (u0, u1) = dihV u0 u1 (mxi V ul) (omegaListN V ul 3) := by
      simp only [dihX, hnnX, hq2, ↓reduceIte, ← huldef, dihu2, p23_elV0 hfam, p23_elV1 hfam]
    rw [heq, p23_vol_D_inter_affGe u0 u1 (mxi V ul) (omegaListN V ul 3) r d hr hd hd1 hc1 hc2 hpl,
      hdihX]
  · have hXhull := mcell3_hull_eq hnnX hqbar htr1 (hq3 ▸ hXm)
    obtain ⟨hface3, hcone3⟩ := hw3 ul hqbar htr1 ((hq3 ▸ hXm) ▸ hn)
    have hdihX : dihX V X (u0, u1) = dihV u0 u1 (elV ul 2) (mxi V ul) := by
      simp only [dihX, hnnX, hq3, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte, ← huldef, dihu3,
        p23_elV0 hfam, p23_elV1 hfam]
    rw [p23_hull_arm_eq hr hd hd1 hne hXhull hn hface3 hcone3, hdihX]
  · have hXhull := mcell4_hull_eq hnnX hqbar htr1 (hq4 ▸ hXm)
    obtain ⟨hface4, hcone4⟩ := hw4 ul hqbar htr1 ((hq4 ▸ hXm) ▸ hn)
    have hdihX : dihX V X (u0, u1) = dihV u0 u1 (elV ul 2) (elV ul 3) := by
      simp only [dihX, hnnX, hq4, show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide,
        ↓reduceIte, ← huldef, dihu4, p23_elV0 hfam, p23_elV1 hfam]
    rw [p23_hull_arm_eq hr hd hd1 hne hXhull hn hface4 hcone4, hdihX]

private theorem p23_rev34_hull_form {X S : Set V3} {u0 u1 a b c d : V3} (hu01 : u0 ≠ u1)
    (hXeq : X = convexHull ℝ S) (hsub : S ⊆ ({a, b, c, d} : Set V3))
    (hu0 : u0 ∈ S) (hu1 : u1 ∈ S) (hnnX : ¬ nullSet X) :
    ∃ v w : V3, X = convexHull ℝ ({u0, u1, v, w} : Set V3) ∧
      ¬ Coplanar ℝ ({u0, u1, v, w} : Set V3) := by
  have hSfin : S.Finite := (by simp : ({a, b, c, d} : Set V3).Finite).subset hsub
  have hW4 : hSfin.toFinset.card ≤ 4 := by
    have : hSfin.toFinset ⊆ ({a, b, c, d} : Finset V3) := fun z hz => by
      simpa using hsub (hSfin.mem_toFinset.mp hz)
    exact (Finset.card_le_card this).trans Finset.card_le_four
  have h2sub : ({u0, u1} : Finset V3) ⊆ hSfin.toFinset := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hSfin.mem_toFinset.mpr (hz.elim (· ▸ hu0) (· ▸ hu1))
  have hcard2 : ({u0, u1} : Finset V3).card = 2 := Finset.card_pair hu01
  have hrem_le : (hSfin.toFinset \ {u0, u1}).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset h2sub, hcard2]; omega
  have hkill3 : ∀ p q r : V3, S ⊆ {p, q, r} → False := fun p q r hS3 =>
    hnnX (p23_coplanar_affineSpan_null (p23_coplanar_triple p q r)
      (hXeq ▸ convexHull_min (hS3.trans (subset_affineSpan ℝ _)) (AffineSubspace.convex _)))
  have hrem_eq2 : (hSfin.toFinset \ {u0, u1}).card = 2 := by
    by_contra hne2
    have hle1 : (hSfin.toFinset \ {u0, u1}).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hem := Finset.card_eq_zero.mp h0
      exact hkill3 u0 u1 u0 fun z hz => by
        by_contra hnot
        have hmem : z ∈ hSfin.toFinset \ {u0, u1} :=
          Finset.mem_sdiff.mpr ⟨hSfin.mem_toFinset.mpr hz, by simp_all⟩
        simp [hem] at hmem
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      exact hkill3 u0 u1 v fun z hz => by
        by_contra hnot
        have hmem : z ∈ hSfin.toFinset \ {u0, u1} :=
          Finset.mem_sdiff.mpr ⟨hSfin.mem_toFinset.mpr hz, by simp_all⟩
        rw [hv] at hmem; simp_all
  obtain ⟨v, w, -, hvw⟩ := Finset.card_eq_two.mp hrem_eq2
  have hS : S = {u0, u1, v, w} := by
    ext z
    have hmem : z ∈ S ↔ z ∈ hSfin.toFinset := hSfin.mem_toFinset.symm
    rw [hmem]
    constructor
    · intro hz
      by_cases h01 : z ∈ ({u0, u1} : Finset V3)
      · rcases Finset.mem_insert.mp h01 with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1))
      · have hvwz : z ∈ ({v, w} : Finset V3) := hvw ▸ Finset.mem_sdiff.mpr ⟨hz, h01⟩
        rcases Finset.mem_insert.mp hvwz with rfl | h1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h1)))
    · rintro (rfl | rfl | hz | hz)
      · exact hSfin.mem_toFinset.mpr hu0
      · exact hSfin.mem_toFinset.mpr hu1
      · exact hz ▸ (Finset.mem_sdiff.mp (hvw.symm ▸ Finset.mem_insert_self v {w})).1
      · exact hz ▸ (Finset.mem_sdiff.mp (hvw.symm ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self w))).1
  exact ⟨v, w, hS ▸ hXeq, not_coplanar_of_hull hnnX (hS ▸ hXeq)⟩

theorem p23_grutoti_pivot_rev_k34 (V : Set V3) (u0 u1 : V3) (r d : ℝ)
    (X : Set V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (_hr : 0 < r) (_hr1 : r ≤ 1) (_hd : 0 < d) (_hd1 : d < 1)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2)
    (_hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (_hw3 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d)
    (_hw4 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d)
    (hm : X ∈ mcellSet V) (hu0v : u0 ∈ VX V X) (hu1v : u1 ∈ VX V X)
    (hnnX : ¬ nullSet X)
    (hk34 : (cellParams V X).1 = 3 ∨ (cellParams V X).1 = 4)
    (hwit : ¬ ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧
      X = mcell p.1 V p.2 ∧ initialSublist [u0, u1] p.2) :
    volume.real (X ∩ grutotiConicCap u0 u1 r d) =
      volume.real (grutotiConicCap u0 u1 r d) * dihX V X (u0, u1) / (2 * Real.pi) := by
  obtain ⟨-, hbarul, hcpX⟩ := cellParams_spec hm
  have hcp0 : (cellParams V X).1 ≠ 0 := by omega
  have hu0L : u0 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set V3)
    := by
    simpa [VX, hnnX, hcp0] using hu0v
  have hu1L : u1 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set V3)
    := by
    simpa [VX, hnnX, hcp0] using hu1v
  set ulc := (cellParams V X).2
  obtain ⟨c, hc0, hc1, hcW, hcHl⟩ := p23_region_exists_c V u0 u1 hs hp hu0 hu1 hne hhl
  have hfinish : ∀ v w : V3, X = convexHull ℝ ({u0, u1, v, w} : Set V3) →
      ¬ Coplanar ℝ ({u0, u1, v, w} : Set V3) → False := fun v w hXhull hcop => by
    have hpos := CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 u0 u1 v w 1 c one_pos hc1 hc0.le hcop
    rw [conicCap, ← hXhull] at hpos
    have hun : (Metric.closedBall u0 1 ∩ rconeGt u0 u1 c : Set V3) ∩ X =
        (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) ∪
        (X ∩ (Metric.sphere u0 1 ∩ rconeGt u0 u1 c)) := by
      rw [← Metric.ball_union_sphere]; ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    have hBnull : volume (X ∩ (Metric.sphere u0 1 ∩ rconeGt u0 u1 c)) = 0 :=
      measure_mono_null (F := Measure V3) (fun _ hz => hz.2.1) (Measure.addHaar_sphere (volume :
        Measure V3) u0 1)
    have hA' : ¬ nullSet (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) := fun h0 => by
      have hle : volume ((X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) ∪
          (X ∩ (Metric.sphere u0 1 ∩ rconeGt u0 u1 c))) ≤
          volume (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) +
          volume (X ∩ (Metric.sphere u0 1 ∩ rconeGt u0 u1 c)) := measure_union_le _ _
      rw [← hun, show volume (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) = 0 from h0,
        hBnull, add_zero] at hle
      exact not_nullSet_of_vol_pos hpos (le_antisymm hle zero_le)
    have hcover := p23_C_sub_rogers V u0 u1 hp hu0 hu1 hne hhl hs
      (grutoti_barV V u0 u1 hs hp hu0 hu1 hne hhl) c hcW
    obtain ⟨k, vl, -, hbarvl, hXkvl, htrvl⟩ := p23_cover_C V u0 u1 hs hp hu0 hu1 hne c hcHl hcover X
      hm hA'
    exact hwit ⟨(min k 4, vl), by omega, hbarvl, by rw [hXkvl, p23_mcell_reduce],
      (p23_pivot_perm_pack hbarvl htrvl).1⟩
  obtain ⟨v0, v1, v2, v3, hvul⟩ := BARV_3_EXPLICIT V ulc hbarul
  rcases hk34 with hk3 | hk4
  · rw [show (cellParams V X).1 - 1 = 2 by omega] at hu0L hu1L
    rw [hk3, (MCELL_EXPLICIT 3 V ulc).2.2.2.1, mcell3] at hcpX
    by_cases hcond : hl (truncateSimplex 2 ulc) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ulc
    · simp only [hcond, and_self, ↓reduceIte] at hcpX
      have hS3 : ((truncateSimplex 2 ulc).toFinset : Set V3) ∪ {mxi V ulc} ⊆
          ({v0, v1, v2, mxi V ulc} : Set V3) := by
        have htr2 : truncateSimplex 2 ulc = [v0, v1, v2] :=
          hvul ▸ (TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2
        intro z hz; rw [htr2] at hz
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
          Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      obtain ⟨v, w, hXhull, hcop⟩ := p23_rev34_hull_form hne hcpX hS3
        (Set.mem_union_left _ hu0L) (Set.mem_union_left _ hu1L) hnnX
      exact False.elim (hfinish v w hXhull hcop)
    · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hcpX))
  · rw [show (cellParams V X).1 - 1 = 3 by omega] at hu0L hu1L
    have htr3 : truncateSimplex 3 ulc = ulc := by
      obtain ⟨⟨yl, hy⟩, hlen3⟩ := p23_trunc_init_len 3 ulc (by have := hbarul.1; omega)
      have hlen4 : ulc.length = 4 := hbarul.1
      rw [hy, List.length_append, hlen3] at hlen4
      rw [List.length_eq_zero_iff.mp (by omega : yl.length = 0), List.append_nil] at hy
      exact hy.symm
    rw [hk4, (MCELL_EXPLICIT 4 V ulc).2.2.2.2 (Nat.le_refl 4), mcell4] at hcpX
    by_cases hcond : hl ulc < Real.sqrt 2
    · simp only [hcond, ↓reduceIte] at hcpX
      have hS4 : (ulc.toFinset : Set V3) ⊆ ({v0, v1, v2, v3} : Set V3) := fun z hz => by
        simpa [hvul] using hz
      obtain ⟨v, w, hXhull, hcop⟩ := p23_rev34_hull_form hne hcpX hS4
        (htr3 ▸ hu0L) (htr3 ▸ hu1L) hnnX
      exact False.elim (hfinish v w hXhull hcop)
    · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hcpX))

end Kepler.Text
end

/-! ### Section: `Capstone` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

private theorem p23_grutoti_rconeGt_measurable (v w : V3) (a : ℝ) :
    MeasurableSet (rconeGt v w a) := by
  have hcdot : Continuous fun x : V3 => (x - v) ⬝ᵥ (w - v) := by
    have h : Continuous fun x : V3 => inner ℝ (x - v) (w - v) :=
      (continuous_id.sub continuous_const).inner continuous_const
    have heq : (fun x : V3 => inner ℝ (x - v) (w - v)) =
        fun x : V3 => (x - v) ⬝ᵥ (w - v) := by
      funext x; exact inner_eq_dot (x - v) (w - v)
    rw [← heq]; exact h
  have hcont : Continuous fun x : V3 =>
      (x - v) ⬝ᵥ (w - v) - (dist x v * dist w v * a) :=
    hcdot.sub (by fun_prop)
  have hset : rconeGt v w a =
      (fun x : V3 => (x - v) ⬝ᵥ (w - v) - (dist x v * dist w v * a)) ⁻¹' (Set.Ioi 0) := by
    ext x
    simp only [rconeGt, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, sub_pos]
  rw [hset]
  exact ((isOpen_Ioi).preimage hcont).measurableSet

private theorem p23_grutotiConicCap_measurable (v0 v1 : V3) (r a : ℝ) :
    MeasurableSet (grutotiConicCap v0 v1 r a) :=
  (Metric.isClosed_closedBall).measurableSet.inter (p23_grutoti_rconeGt_measurable v0 v1 a)

private theorem p23_grutoti_edge_cap_measurable (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (r d : ℝ) (hs : saturated V) (hp : Packing V) :
    ∀ X ∈ grutotiEdgeCells V e, MeasurableSet (X ∩ grutotiConicCap u0 u1 r d) := by
  intro X hX
  obtain ⟨hXm, -⟩ := Set.mem_ofPred_eq.mp hX
  obtain ⟨i, ul, hXeq, hbarul⟩ := Set.mem_ofPred_eq.mp hXm
  rw [hXeq]
  exact (MEASURABLE_MCELL V ul i hs hp hbarul).inter
    (p23_grutotiConicCap_measurable u0 u1 r d)

private theorem p23_grutoti_edge_pairwise_null (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (r d : ℝ) (hs : saturated V) (hp : Packing V) :
    ∀ X ∈ grutotiEdgeCells V e, ∀ Y ∈ grutotiEdgeCells V e, X ≠ Y →
      volume ((X ∩ grutotiConicCap u0 u1 r d) ∩
        (Y ∩ grutotiConicCap u0 u1 r d)) = 0 := by
  intro X hX Y hY hXY
  obtain ⟨hXm, -⟩ := Set.mem_ofPred_eq.mp hX
  obtain ⟨hYm, -⟩ := Set.mem_ofPred_eq.mp hY
  obtain ⟨i, ul, hXeq, hbarul⟩ := Set.mem_ofPred_eq.mp hXm
  obtain ⟨j, vl, hYeq, hbarvl⟩ := Set.mem_ofPred_eq.mp hYm
  have hredX : X = mcell (min i 4) V ul := by rw [hXeq, p23_mcell_reduce]
  have hredY : Y = mcell (min j 4) V vl := by rw [hYeq, p23_mcell_reduce]
  by_cases h0 : volume (X ∩ Y) = 0
  · exact measure_mono_null (fun z hz => Set.mem_inter hz.1.1 hz.2.1) h0
  · have hne : ¬ nullSet (X ∩ Y) := h0
    have hmem45 : ∀ n : ℕ, n ≤ 4 → n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
      intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    have hpos : ¬ nullSet (mcell (min i 4) V ul ∩ mcell (min j 4) V vl) := by
      rw [← hredX, ← hredY]; exact hne
    obtain ⟨-, hcell⟩ := AJRIPQN V ul vl (min i 4) (min j 4) hs hp hbarul hbarvl
      (hmem45 _ (Nat.min_le_right i 4)) (hmem45 _ (Nat.min_le_right j 4)) hpos
    exact absurd (show X = Y from by rw [hredX, hredY, hcell]) hXY

private theorem p23_grutoti_edge_vol_ne_top (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (r d : ℝ) (hr1 : r ≤ 1) :
    ∀ X ∈ grutotiEdgeCells V e, volume (X ∩ grutotiConicCap u0 u1 r d) ≠ ⊤ := by
  intro X _
  exact ne_of_lt (lt_of_le_of_lt (measure_mono fun z hz =>
    Metric.closedBall_subset_closedBall hr1
      (grutoti_cap_subset_closedBall u0 u1 r d hz.2)) measure_closedBall_lt_top)

private theorem p23_vx_forward_bridge (V : Set V3) (vl : List V3) (k : ℕ) (X : Set V3)
    (u0 u1 : V3) (hs : saturated V) (hp : Packing V) (hb : barV V 3 vl)
    (hk : 2 ≤ k) (hk4 : k ≤ 4) (hX : X = mcell k V vl) (hnull : ¬ nullSet X)
    (htr : truncateSimplex 1 vl = [u0, u1]) :
    u0 ∈ VX V X ∧ u1 ∈ VX V X := by
  have hvlen : vl.length = 4 := hb.1
  have hXne : X ≠ ∅ := fun he =>
    hnull (by rw [nullSet, he]; exact MeasureTheory.measure_empty)
  have hvx : VX V X = V ∩ X := HDTFNFZ (v := 0) hs hp hb hX hnull
  have hint : V ∩ X = ((truncateSimplex (k - 1) vl).toFinset : Set V3) := by
    rw [hX]
    exact LEPJBDJ V vl k hs hp hb (by omega) hk4 (fun h0 => hXne (hX.trans h0))
  rw [hvx, hint]
  have htrw : truncateSimplex 1 (truncateSimplex (k - 1) vl) = [u0, u1] := by
    rw [TRUNCATE_TRUNCATE_SIMPLEX vl 1 (k - 1) (by omega) (by omega)]; exact htr
  have h12 : 1 + 1 ≤ (truncateSimplex (k - 1) vl).length := by
    have := (p23_trunc_init_len (k - 1) vl (by omega)).2; omega
  obtain ⟨t, ht⟩ := (p23_trunc_init_len 1 (truncateSimplex (k - 1) vl) h12).1
  rw [htrw] at ht
  exact ⟨by rw [ht]; simp, by rw [ht]; simp⟩

private theorem p23_vx_forward_bridge_cell (V : Set V3) (vl : List V3) (k : ℕ)
    (X : Set V3) (u0 u1 : V3) (hs : saturated V) (hp : Packing V) (hb : barV V 3 vl)
    (hk : 2 ≤ k) (hk4 : k ≤ 4) (hX : X = mcell k V vl) (hnull : ¬ nullSet X)
    (hne : u0 ≠ u1) (htr : truncateSimplex 1 vl = [u0, u1]) :
    X ∈ grutotiEdgeCells V {u0, u1} := by
  obtain ⟨h0, h1⟩ := p23_vx_forward_bridge V vl k X u0 u1 hs hp hb hk hk4 hX hnull htr
  exact ⟨⟨k, vl, hX, hb⟩, ⟨u0, u1, rfl, h0, h1, hne⟩⟩

/-- Measure-zero cover of the conic cap `D` by the edge-cell traces `X ∩ D`. -/
private theorem p23_grutoti_cap_sdiff_null (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (r d : ℝ) (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (he : e = {u0, u1})
    (hr1 : r ≤ 1)
    (hcovW : ∃ c : ℝ, c ≤ d ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c → affGeAlt {u0} (voronoiList V [u0, u1]) x) ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c →
        x ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2))) :
    volume (grutotiConicCap u0 u1 r d \
        ⋃₀ ((fun X => X ∩ grutotiConicCap u0 u1 r d) '' grutotiEdgeCells V e)) = 0 := by
  classical
  obtain ⟨c, hcd, hcW, hcHl⟩ := hcovW
  have hbar := grutoti_barV V u0 u1 hs hp hu0 hu1 hne hhl
  set D := grutotiConicCap u0 u1 r d
  set T := ⋃₀ ((fun X => X ∩ D) '' grutotiEdgeCells V e)
  have hDball : D ⊆ Metric.closedBall u0 1 := fun z hz =>
    Metric.closedBall_subset_closedBall hr1 (grutoti_cap_subset_closedBall u0 u1 r d hz)
  have hDconeC : D ⊆ rconeGt u0 u1 c := grutoti_cap_rcone_mono u0 u1 r c d hcd
  have hrogers : Metric.ball u0 1 ∩ rconeGt u0 u1 c ⊆
      ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} :=
    p23_C_sub_rogers V u0 u1 hp hu0 hu1 hne hhl hs hbar c hcW
  set F := ⋃ i ∈ (Set.Iic 4 : Set ℕ), (fun vl : List V3 => mcell i V vl) '' p23Fam V u0 u1
  have hFfin : F.Finite :=
    Set.Finite.biUnion (Set.finite_Iic 4)
      (fun i _ => Set.Finite.image _ (p23_family_finite V u0 u1 hp hs))
  set Fnull := {X : Set V3 | X ∈ F ∧ nullSet (X ∩ D)}
  have hFnullfin : Fnull.Finite := hFfin.subset (fun X hX => hX.1)
  have hUnull : volume (⋃₀ ((fun X => X ∩ D) '' Fnull)) = 0 := by
    rw [Set.sUnion_image]
    exact (measure_biUnion_null_iff (s := fun X : Set V3 => X ∩ D) (I := Fnull)
      hFnullfin.countable).mpr (fun X hX => hX.2)
  have hsph : volume (Metric.closedBall u0 1 \ Metric.ball u0 1) = 0 := by
    rw [Metric.closedBall_sdiff_ball]
    exact MeasureTheory.Measure.addHaar_sphere volume u0 1
  have hsub : D \ T ⊆ ⋃₀ ((fun X => X ∩ D) '' Fnull) ∪
      (Metric.closedBall u0 1 \ Metric.ball u0 1) := by
    rintro z ⟨hz, hzT⟩
    by_cases hball : z ∈ Metric.ball u0 1
    · obtain ⟨t, ht, hzr⟩ := hrogers ⟨hball, hDconeC hz⟩
      obtain ⟨vl0, hvl0, rfl⟩ := Set.mem_ofPred_eq.mp ht
      have hbarvl0 : barV V 3 vl0 := hvl0.1
      have htrvl0 : truncateSimplex 1 vl0 = [u0, u1] := hvl0.2
      obtain ⟨i, hi4, hzi⟩ := SLTSTLO1 V vl0 z hs hp hbarvl0 hzr
      rcases Nat.lt_or_ge i 2 with hlt | hge
      · rcases Nat.eq_zero_or_pos i with rfl | h0pos
        · exfalso
          rw [(MCELL_EXPLICIT 0 V vl0).1, mcell0, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩] at hzi
          have h1s2 : (1:ℝ) < Real.sqrt 2 :=
            (Real.lt_sqrt (by positivity)).mpr (by norm_num : (1:ℝ) ^ 2 < 2)
          exact hzi.2 (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hball) h1s2))
        · have hi1 : i = 1 := by omega
          subst hi1; exfalso
          rw [(MCELL_EXPLICIT 1 V vl0).2.1, mcell1,
            p23_hdTail_eq_u1 ⟨hbarvl0, htrvl0⟩, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩,
            htrvl0] at hzi
          by_cases hcond : Real.sqrt 2 ≤ hl vl0
          · rw [ite_eq_left hcond] at hzi; exact hzi.2 (hcHl z (hDconeC hz))
          · rw [ite_eq_right hcond] at hzi; simp at hzi
      · by_cases hnull : nullSet (mcell i V vl0 ∩ D)
        · refine Set.mem_union_left _ (Set.mem_sUnion.mpr ⟨mcell i V vl0 ∩ D,
            ⟨mcell i V vl0, ⟨Set.mem_iUnion₂.mpr ⟨i, Set.mem_Iic.mpr hi4,
              ⟨vl0, hvl0, rfl⟩⟩, hnull⟩, rfl⟩, Set.mem_inter hzi hz⟩)
        · exfalso
          have hnullX : ¬ nullSet (mcell i V vl0) := fun h0 =>
            hnull (measure_mono_null Set.inter_subset_left h0)
          have hXE : mcell i V vl0 ∈ grutotiEdgeCells V e := by
            rw [he]
            exact p23_vx_forward_bridge_cell V vl0 i (mcell i V vl0) u0 u1 hs hp
              hbarvl0 hge hi4 rfl hnullX hne htrvl0
          exact hzT (Set.mem_sUnion.mpr ⟨mcell i V vl0 ∩ D,
            ⟨mcell i V vl0, hXE, rfl⟩, Set.mem_inter hzi hz⟩)
    · exact Set.mem_union_right _ (Set.mem_sdiff_of_mem (hDball hz) hball)
  exact measure_mono_null hsub (measure_union_null hUnull hsph)

/-- Pointwise per-cell wedge-volume identity `vol (X ∩ D) = vol D * dihX / (2π)`. -/
private theorem grutoti_pivot_pointwise (V : Set V3) (u0 u1 : V3) (e : Set V3) (r d : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d < 1) (he : e = {u0, u1})
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2)
    (hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (hw3 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d)
    (hw4 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d)
    {X : Set V3} (hX : X ∈ grutotiEdgeCells V e) :
    volume.real (X ∩ grutotiConicCap u0 u1 r d) =
      volume.real (grutotiConicCap u0 u1 r d) * dihX V X (u0, u1) / (2 * Real.pi) := by
  by_cases hnullX : nullSet X
  · have hvXY : volume (X ∩ grutotiConicCap u0 u1 r d) = 0 :=
      measure_mono_null Set.inter_subset_left hnullX
    rw [p23_dihX_of_nullSet V X (u0, u1) hnullX]
    rw [Measure.real_def, hvXY, Measure.real_def, mul_zero, zero_div]
    exact ENNReal.toReal_zero
  · obtain ⟨hmv, hed⟩ := hX
    rw [he] at hed
    obtain ⟨p, q, hpq, hpVX, hqVX, _⟩ := Set.mem_ofPred_eq.mp hed
    have hu0VX : u0 ∈ VX V X := by
      have h1 : u0 ∈ ({u0, u1} : Set V3) := by simp
      rw [hpq] at h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with rfl | rfl <;> assumption
    have hu1VX : u1 ∈ VX V X := by
      have h1 : u1 ∈ ({u0, u1} : Set V3) := by simp
      rw [hpq] at h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with rfl | rfl <;> assumption
    by_cases hwit : ∃ w : ℕ × List V3, w.1 ≤ 4 ∧ barV V 3 w.2 ∧
        X = mcell w.1 V w.2 ∧ initialSublist [u0, u1] w.2
    · have hnX := p23_pivot_cell_nn V u0 u1 r d X hr hr1 hd hd1 hne hhl hnullX
        hp hw1 hmv hu0VX hu1VX hwit
      exact p23_pivot_cell_eq V u0 u1 r d X hr hr1 hd hd1 hne hnullX hnX hp
        hw1 hw3 hw4 hwit
    · obtain ⟨j, wl, hXw, hbarw⟩ := Set.mem_ofPred_eq.mp hmv
      have hXwit : ∃ w : ℕ × List V3, w.1 ≤ 4 ∧ barV V 3 w.2 ∧
          X = mcell w.1 V w.2 :=
        ⟨(min j 4, wl), by omega, hbarw, by rw [hXw, p23_mcell_reduce]⟩
      have hcp := Classical.epsilon_spec
        (p := fun w : ℕ × List V3 => w.1 ≤ 4 ∧ barV V 3 w.2 ∧
          X = mcell w.1 V w.2) hXwit
      have hkge2 := p23_edge_cell_k_ge_two V X u0 u1 hmv hu0VX hu1VX hne
      rcases Nat.lt_or_ge (cellParams V X).1 3 with hk2 | hk34
      · have hkcp2 : (cellParams V X).1 = 2 := by omega
        have hbarcp : barV V 3 (cellParams V X).2 := hcp.2.1
        have hu0L : u0 ∈ ((truncateSimplex 1 (cellParams V X).2).toFinset : Set V3) := by
          unfold VX at hu0VX; simp only [ite_eq_right hnullX] at hu0VX
          rw [ite_eq_right (show (cellParams V X).1 ≠ 0 by omega)] at hu0VX
          rw [show (cellParams V X).1 - 1 = 1 from by omega] at hu0VX; exact hu0VX
        have hu1L : u1 ∈ ((truncateSimplex 1 (cellParams V X).2).toFinset : Set V3) := by
          unfold VX at hu1VX; simp only [ite_eq_right hnullX] at hu1VX
          rw [ite_eq_right (show (cellParams V X).1 ≠ 0 by omega)] at hu1VX
          rw [show (cellParams V X).1 - 1 = 1 from by omega] at hu1VX; exact hu1VX
        obtain ⟨w0, w1, w2, w3, hwv⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hbarcp
        have htr1f : truncateSimplex 1 (cellParams V X).2 = [w0, w1] := by
          rw [hwv]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 w0 w1 w2 w3).2.2
        have hsu : u0 ∈ ({w0, w1} : Set V3) := by
          rw [htr1f] at hu0L; simpa using hu0L
        have hsu1 : u1 ∈ ({w0, w1} : Set V3) := by
          rw [htr1f] at hu1L; simpa using hu1L
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsu hsu1
        rcases hsu with hsu' | hsu'
        · rcases hsu1 with hsu1' | hsu1'
          · exact absurd (hsu1'.trans hsu'.symm).symm hne
          · have htr : truncateSimplex 1 (cellParams V X).2 = [u0, u1] := by
              rw [htr1f, hsu', hsu1']
            obtain ⟨hinit1, -⟩ := p23_trunc_init_len 1 (cellParams V X).2
              (by have h4 := hbarcp.1; omega)
            rw [htr] at hinit1
            have hX2 : X = mcell 2 V (cellParams V X).2 := by
              conv_lhs => rw [hcp.2.2]
              change mcell (cellParams V X).1 V (cellParams V X).2 = mcell 2 V (cellParams V X).2
              rw [hkcp2, (MCELL_EXPLICIT 2 V (cellParams V X).2).2.2.1]
            exact absurd ⟨(2, (cellParams V X).2), by norm_num, hbarcp, hX2, hinit1⟩ hwit
        · rcases hsu1 with hsu1' | hsu1'
          · have hE0 : w0 = elV (cellParams V X).2 0 := by rw [hwv]; simp [elV]
            have hE1 : w1 = elV (cellParams V X).2 1 := by rw [hwv]; simp [elV]
            have hcp2m : mcell2 V (cellParams V X).2 = X := by
              conv_rhs => rw [hcp.2.2]
              change mcell2 V (cellParams V X).2 = mcell (cellParams V X).1 V (cellParams V X).2
              rw [hkcp2, (MCELL_EXPLICIT 2 V (cellParams V X).2).2.2.1]
            obtain ⟨vl, hv01, hv10, -, -, -, hm2eq, hbarv⟩ :=
              MCELL2_PERMUTE_01 V (cellParams V X).2 hs hp hbarcp (by rw [hcp2m]; exact hnullX)
            have hvl0 : elV vl 0 = u0 := hv10.symm.trans (hE1.symm.trans hsu'.symm)
            have hvl1 : elV vl 1 = u1 := hv01.symm.trans (hE0.symm.trans hsu1'.symm)
            have htrv : truncateSimplex 1 vl = [u0, u1] := by
              obtain ⟨v0, v1, v2, v3, hvv⟩ := BARV_3_EXPLICIT V vl hbarv
              have h1 : truncateSimplex 1 vl = [v0, v1] := by
                rw [hvv]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2
              have hE0v : v0 = elV vl 0 := by rw [hvv]; simp [elV]
              have hE1v : v1 = elV vl 1 := by rw [hvv]; simp [elV]
              rw [h1, hE0v, hE1v, hvl0, hvl1]
            have hX2v : X = mcell 2 V vl := by
              change X = mcell2 V vl; rw [← hm2eq]; exact hcp2m.symm
            exact absurd ⟨(2, vl), by norm_num, hbarv, hX2v,
              (p23_pivot_perm_pack hbarv htrv).1⟩ hwit
          · exact absurd (hsu'.trans hsu1'.symm) hne
      · have hk34' : (cellParams V X).1 = 3 ∨ (cellParams V X).1 = 4 := by
          have h4le : (cellParams V X).1 ≤ 4 := hcp.1; omega
        exact p23_grutoti_pivot_rev_k34 V u0 u1 r d X hs hp hu0 hu1 hr hr1 hd hd1
          hne hhl hw1 hw3 hw4 hmv hu0VX hu1VX hnullX hk34' hwit

/-- **Shared GRUTOTI / REUHADY conic-cap edge-cell volume package**:
for any short edge `{u0, u1}` (`hl [u0, u1] < √2`), produces a conic cap
`D = grutotiConicCap u0 u1 r d` (`0 < r ≤ 1`, `0 < d < 1`) such that the
edge-cell family `s = grutotiEdgeCells V e` is finite, measurable, pairwise
almost disjoint, covers `D` up to a null set, and satisfies the pointwise
dihedral-volume law `vol (X ∩ D) = vol D * dihX V X (u0, u1) / (2π)`. -/
theorem grutoti_edge_cap_package (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (he : e = {u0, u1}) :
    ∃ r d : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < d ∧ d < 1 ∧
      (grutotiEdgeCells V e).Finite ∧
      0 < volume.real (grutotiConicCap u0 u1 r d) ∧
      (∀ X ∈ grutotiEdgeCells V e, MeasurableSet (X ∩ grutotiConicCap u0 u1 r d)) ∧
      (∀ X ∈ grutotiEdgeCells V e, ∀ Y ∈ grutotiEdgeCells V e, X ≠ Y →
        volume ((X ∩ grutotiConicCap u0 u1 r d) ∩
          (Y ∩ grutotiConicCap u0 u1 r d)) = 0) ∧
      (∀ X ∈ grutotiEdgeCells V e, volume (X ∩ grutotiConicCap u0 u1 r d) ≠ ⊤) ∧
      volume (grutotiConicCap u0 u1 r d \
          ⋃₀ ((fun X => X ∩ grutotiConicCap u0 u1 r d) '' grutotiEdgeCells V e)) = 0 ∧
      (∀ X ∈ grutotiEdgeCells V e,
        volume.real (X ∩ grutotiConicCap u0 u1 r d) =
          volume.real (grutotiConicCap u0 u1 r d) * dihX V X (u0, u1) / (2 * Real.pi)) := by
  obtain ⟨c, r, d, _hc0, _hc1, hr0, hr1, hd0, hd1, hcd, _hcover, hhw1, hcWc,
    hcHlc, hhw3, hhw4⟩ := p23_region_data_full V u0 u1 e hs hp hu0 hu1 hne hhl he
  refine ⟨r, d, hr0, hr1, hd0, hd1,
    FINITE_EDGE_X2 V e u0 u1 hp hs he,
    volumeConicCapPos hr0 hd0 hd1 hne,
    p23_grutoti_edge_cap_measurable V u0 u1 e r d hs hp,
    p23_grutoti_edge_pairwise_null V u0 u1 e r d hs hp,
    p23_grutoti_edge_vol_ne_top V u0 u1 e r d hr1,
    p23_grutoti_cap_sdiff_null V u0 u1 e r d hs hp hu0 hu1 hne hhl he hr1 ⟨c, hcd, hcWc, hcHlc⟩,
    fun X hX => grutoti_pivot_pointwise V u0 u1 e r d hr0 hr1 hd0 hd1 he hs hp hu0 hu1 hne
      hhl hhw1 hhw3 hhw4 hX⟩

/-! ## Capstone -/

/-- HOL `GRUTOTI` (GRUTOTI.hl:60-8001): the dihedral angles of all Marchal
cells along a short edge sum to `2π`. -/
theorem GRUTOTI : ∀ (V : Set V3) (u0 u1 : V3) (e : Set V3), saturated V →
    Packing V → u0 ∈ V → u1 ∈ V → u0 ≠ u1 → hl [u0, u1] < Real.sqrt 2 →
    e = {u0, u1} →
    setSum {X | X ∈ mcellSet V ∧ e ∈ edgeX V X} (fun t => dihX V t (u0, u1)) =
      2 * Real.pi := by
  intro V u0 u1 e hs hp hu0 hu1 hne hhl he
  obtain ⟨r, d, _hr0, hr1, _hd0, _hd1, hfin, hvol, hmeas, hpair, htop, hcovNull, hpt⟩ :=
    grutoti_edge_cap_package V u0 u1 e hs hp hu0 hu1 hne hhl he
  set D := grutotiConicCap u0 u1 r d
  set T := ⋃₀ ((fun X => X ∩ D) '' grutotiEdgeCells V e)
  have hTD : T ⊆ D := by
    rintro z hz; obtain ⟨_, ⟨_, _, rfl⟩, hzY⟩ := Set.mem_sUnion.mp hz; exact hzY.2
  have hDtop : volume D ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (measure_mono fun z hz => Metric.closedBall_subset_closedBall hr1
      (grutoti_cap_subset_closedBall u0 u1 r d hz)) measure_closedBall_lt_top)
  have hTtop : volume T ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hTD) (lt_top_iff_ne_top.mpr
    hDtop))
  have hcov : volume.real T = volume.real D := by
    have hDT : volume D ≤ volume T := by
      have h1 : D ⊆ T ∪ (D \ T) := fun z hz => by
        by_cases h : z ∈ T
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩
      calc volume D ≤ volume (T ∪ (D \ T)) := measure_mono h1
        _ ≤ volume T + volume (D \ T) := measure_union_le _ _
        _ = volume T := by rw [hcovNull, add_zero]
    exact le_antisymm ((ENNReal.toReal_le_toReal hTtop hDtop).mpr (measure_mono hTD))
      ((ENNReal.toReal_le_toReal hDtop hTtop).mpr hDT)
  have hsum : setSum (grutotiEdgeCells V e) (fun X => volume.real (X ∩ D)) = volume.real D := by
    rw [p23_measure_setSum_biUnion hfin hmeas hpair htop]; exact hcov
  have hpivot : setSum (grutotiEdgeCells V e) (fun X => volume.real (X ∩ D)) =
      setSum (grutotiEdgeCells V e) (fun X => volume.real D * dihX V X (u0, u1) / (2 * Real.pi)) :=
    p23_setSum_congr hfin fun X hX => hpt X hX
  have hlin := grutoti_setSum_mul_div (grutotiEdgeCells V e)
    (volume.real D) (fun X => dihX V X (u0, u1)) hfin
  exact grutoti_concl_arith _ _ _ hvol hsum (hpivot.trans hlin)

end Kepler.Text
end

/-! ### Section: `Reuhady` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory

/-- `truncateSimplex 1 vl = [elV vl 0, elV vl 1]` for `2 ≤ vl.length`. -/
theorem truncateSimplex1_pair (vl : List V3) (h2 : 2 ≤ vl.length) :
    truncateSimplex 1 vl = [elV vl 0, elV vl 1] := by
  cases vl with
  | nil => exact absurd h2 (by simp)
  | cons x tl =>
    cases tl with
    | nil => exact absurd h2 (by simp)
    | cons y rest =>
      have hsub : initialSublist [x, y] (x :: y :: rest) := ⟨rest, rfl⟩
      exact (INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hsub (by simp)).1.symm

private theorem reuhady_elV_mem : ∀ {ul : List V3} {i : ℕ}, i < ul.length → elV ul i ∈ ul
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => by simp [elV]
  | _ :: _, _ + 1, h => List.mem_cons_of_mem _ (reuhady_elV_mem (by simpa using h))

private theorem reuhady_barV2_not_collinear (V : Set V3) (ul : List V3)
    (hp : Packing V) (hbar : barV V 2 ul) : ¬ Collinear ℝ (ul.toFinset : Set V3) := by
  intro hcol
  have hd : affDim (ul.toFinset : Set V3) = 2 := MHFTTZN1 V ul 2 hp hbar
  have hne : (ul.toFinset : Set V3).Nonempty := affDim_nonneg_iff.1 (by omega)
  rw [affDim_of_nonempty hne] at hd
  have hrank : Module.finrank ℝ (vectorSpan ℝ (ul.toFinset : Set V3)) ≤ 1 :=
    Collinear.finrank_le_one hcol
  omega

private theorem reuhady_extract {V : Set V3} {u0 u1 v : V3} {vl : List V3}
    (hp : Packing V) (hbar : barV V 2 vl)
    (htr : ((truncateSimplex 1 vl).toFinset : Set V3) = ({u0, u1} : Set V3))
    (hv : v = elV vl 2) :
    u0 ∈ V ∧ u1 ∈ V ∧ ¬ Collinear3 u0 u1 v := by
  have hlen : vl.length = 3 := hbar.1
  have htr' : ({elV vl 0, elV vl 1} : Set V3) = {u0, u1} := by
    rw [← htr, truncateSimplex1_pair vl (by omega)]
    ext x; simp
  have hm0 : elV vl 0 ∈ vl := reuhady_elV_mem (by omega)
  have hm1 : elV vl 1 ∈ vl := reuhady_elV_mem (by omega)
  have hV : (vl.toFinset : Set V3) ⊆ V := (hbar.2 vl ⟨⟨[], by simp⟩, by omega⟩).2.1
  have hu0 : u0 ∈ (vl.toFinset : Set V3) := by
    have hm : u0 ∈ ({elV vl 0, elV vl 1} : Set V3) := by rw [htr']; simp
    rcases Set.mem_insert_iff.mp hm with rfl | h1
    · exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hm0)
    · rw [Set.mem_singleton_iff.mp h1]; exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hm1)
  have hu1 : u1 ∈ (vl.toFinset : Set V3) := by
    have hm : u1 ∈ ({elV vl 0, elV vl 1} : Set V3) := by rw [htr']; simp
    rcases Set.mem_insert_iff.mp hm with rfl | h1
    · exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hm0)
    · rw [Set.mem_singleton_iff.mp h1]; exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hm1)
  refine ⟨hV hu0, hV hu1, fun hc => reuhady_barV2_not_collinear V vl hp hbar (Collinear.subset ?_
    hc)⟩
  intro x hx
  rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have htl : tl = [] := by simpa using hlen
    subst htl
    have hx' : x = a ∨ x = b ∨ x = c := by simpa using hx
    have h0 : a ∈ ({u0, u1} : Set V3) := by rw [← htr']; simp [elV]
    have h1 : b ∈ ({u0, u1} : Set V3) := by rw [← htr']; simp [elV]
    rcases hx' with rfl | rfl | rfl
    · rcases h0 with rfl | rfl <;> simp
    · rcases h1 with rfl | rfl <;> simp
    · simp [hv, elV]

private theorem reuhady_hl_pair_lt_sqrt2 {u0 u1 : V3} (hd : dist u0 u1 < Real.sqrt 8) :
    hl [u0, u1] < Real.sqrt 2 := by
  have h8 : (Real.sqrt 8 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 from by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  rw [HL_2]; linarith

private theorem reuhady_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases h : a = x
  · subst h; simp only [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq
    rfl⟩
  · rw [collinear3_iff_smul h, collinear3_iff_smul (sub_ne_zero.mpr h)]; simp only [sub_zero]

private theorem reuhady_azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [reuhady_collinear3_zero_sub (x := x) (a := a) (b := b),
    reuhady_collinear3_zero_sub (x := x) (a := a) (b := c)]
  have hpred : AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) := by
    funext θ; apply propext; unfold AzimSpec
    simp only [sub_zero, sub_ne_zero]
    rw [show dist a x = dist (a - x) 0 from by rw [dist_eq_norm, dist_eq_norm, sub_zero]]
  rw [hpred]

private theorem reuhady_exp_azim_mul {v0 v1 a b c : V3}
    (ha : ¬ Collinear3 v0 v1 a) (hb : ¬ Collinear3 v0 v1 b) (hc : ¬ Collinear3 v0 v1 c) :
    Complex.exp ((azim v0 v1 a c : ℝ) * Complex.I) =
      Complex.exp ((azim v0 v1 a b : ℝ) * Complex.I) *
        Complex.exp ((azim v0 v1 b c : ℝ) * Complex.I) := by
  have hwv : v1 ≠ v0 := fun he => ha (collinear3_of_eq he)
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v1 - v0) (sub_ne_zero.mpr hwv)
  have hax2 : (v1 - v0 : V3) = dist v1 v0 • e3 := by rw [dist_eq_norm]; exact halign
  have hax : (v1 - v0 : V3) = dist (v1 - v0) 0 • e3 := by
    rw [dist_eq_norm, sub_zero]; exact halign
  have key : ∀ x y : V3, ¬ Collinear3 v0 v1 x → ¬ Collinear3 v0 v1 y →
      azim v0 v1 x y = ang ((zOf e1 e2 (x - v0))⁻¹ * zOf e1 e2 (y - v0)) := fun x y hx hy => by
    rw [reuhady_azim_sub_self]
    exact azim_eq_ang_of_frame e1 e2 e3 hon hax (sub_ne_zero.mpr hwv)
      (reuhady_collinear3_zero_sub.not.mp hx) (reuhady_collinear3_zero_sub.not.mp hy)
  have polar : ∀ t : ℂ, t ≠ 0 → Complex.exp (ang t * Complex.I) = t * ((‖t‖ : ℝ) : ℂ)⁻¹ := by
    intro t ht
    have h2 : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ht
    have h3 := congrArg (fun x : ℂ => ((‖t‖ : ℝ) : ℂ)⁻¹ * x) (ang_mul_exp t)
    rw [inv_mul_cancel_left₀ h2] at h3
    exact ((mul_comm t _).trans h3).symm
  have ha0 : zOf e1 e2 (a - v0) ≠ 0 := (zOf_ne_zero_iff hon hax2 hwv a).mpr ha
  have hb0 : zOf e1 e2 (b - v0) ≠ 0 := (zOf_ne_zero_iff hon hax2 hwv b).mpr hb
  have hc0 : zOf e1 e2 (c - v0) ≠ 0 := (zOf_ne_zero_iff hon hax2 hwv c).mpr hc
  rw [key a c ha hc, key a b ha hb, key b c hb hc,
    polar _ (mul_ne_zero (inv_ne_zero ha0) hc0),
    polar _ (mul_ne_zero (inv_ne_zero ha0) hb0),
    polar _ (mul_ne_zero (inv_ne_zero hb0) hc0)]
  simp only [norm_mul, norm_inv]
  have hna : ((‖zOf e1 e2 (a - v0)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha0
  have hnb : ((‖zOf e1 e2 (b - v0)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hb0
  have hnc : ((‖zOf e1 e2 (c - v0)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc0
  push_cast; field_simp

private theorem reuhady_collinear3_mem_plane {u0 u1 w z : V3} (hne : u0 ≠ u1)
    (hcol : Collinear3 u0 u1 z) : z ∈ (affineSpan ℝ ({u0, u1, w} : Set V3) : Set V3) := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hne)).mp hcol
  exact p23_mem_affineSpan_triple u0 u1 w z c 0 (by rw [zero_smul, add_zero, ← hc]; abel)

private theorem reuhady_two_planes_null (u0 u1 v1 v2 : V3) :
    volume ((affineSpan ℝ ({u0, u1, v1} : Set V3) : Set V3) ∪
      (affineSpan ℝ ({u0, u1, v2} : Set V3) : Set V3)) = 0 :=
  measure_union_null
    (p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 v1) Subset.rfl)
    (p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 v2) Subset.rfl)

/-- The intersection of complementary closed wedges lies in the two boundary planes, hence is null.
-/
private theorem reuhady_wedgeGe_inter_null (u0 u1 v1 v2 : V3)
    (h1 : ¬ Collinear3 u0 u1 v1) (h2 : ¬ Collinear3 u0 u1 v2) :
    volume (wedgeGe u0 u1 v1 v2 ∩ wedgeGe u0 u1 v2 v1) = 0 := by
  have hne : u0 ≠ u1 := fun h => h1 (collinear3_of_eq h.symm)
  refine measure_mono_null (fun z hz => ?_) (reuhady_two_planes_null u0 u1 v1 v2)
  obtain ⟨ha1, ha2⟩ := hz
  simp only [wedgeGe, Set.mem_ofPred_eq] at ha1 ha2
  by_cases hzcol : Collinear3 u0 u1 z
  · exact Or.inl (reuhady_collinear3_mem_plane hne hzcol)
  · by_cases hθ : azim u0 u1 v1 v2 = 0
    · have hφ0 : azim u0 u1 v1 z = 0 := le_antisymm (by linarith [ha1.2]) (azim_nonneg u0 u1 v1 z)
      exact Or.inl (p23_mem_plane_of_azim_eq hne h1 hzcol (Or.inl hφ0))
    · by_cases hφ0 : azim u0 u1 v1 z = 0
      · exact Or.inl (p23_mem_plane_of_azim_eq hne h1 hzcol (Or.inl hφ0))
      · rcases eq_or_lt_of_le ha1.2 with hφθ | hφlt
        · exact Or.inr (p23_mem_affineSpan_of_affGe
            (p23_affGt_sub_affGe _ _ ((azim_eq_azim_iff_alt h1 hzcol h2).mp hφθ)))
        · exfalso
          have hψle : azim u0 u1 v2 z ≤ 2 * Real.pi - azim u0 u1 v1 v2 := by
            have h' := ha2.2; rw [azim_compl h1 h2, ite_eq_right hθ] at h'; exact h'
          have hexp := reuhady_exp_azim_mul h1 h2 hzcol
          have hθpos : 0 < azim u0 u1 v1 v2 :=
            lt_of_le_of_ne (azim_nonneg u0 u1 v1 v2) (Ne.symm hθ)
          have hηle : azim u0 u1 v1 v2 + azim u0 u1 v2 z ≤ 2 * Real.pi := by linarith
          have hηpos : (0 : ℝ) < azim u0 u1 v1 v2 + azim u0 u1 v2 z := by
            linarith [azim_nonneg u0 u1 v2 z]
          rcases lt_or_eq_of_le hηle with hη | hη
          · have heq := angle_eq_of_exp_eq (azim_nonneg u0 u1 v1 z)
              (azim_lt_two_pi u0 u1 v1 z) hηpos.le hη (by
                rw [hexp, ← Complex.exp_add]; congr 1; push_cast; ring)
            linarith [azim_nonneg u0 u1 v2 z]
          · have hexp3 : Complex.exp ((azim u0 u1 v1 z : ℝ) * Complex.I) =
                Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
              rw [hexp, ← Complex.exp_add]
              have harg : (azim u0 u1 v1 v2 : ℂ) * Complex.I +
                  (azim u0 u1 v2 z : ℂ) * Complex.I =
                  ((Real.pi : ℝ) : ℂ) * Complex.I + ((Real.pi : ℝ) : ℂ) * Complex.I := by
                have hcast : ((azim u0 u1 v1 v2 + azim u0 u1 v2 z : ℝ) : ℂ) =
                    ((2 * Real.pi : ℝ) : ℂ) := by exact_mod_cast hη
                push_cast at hcast ⊢
                linear_combination Complex.I * hcast
              rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; simp
            exact hφ0 (angle_eq_of_exp_eq (azim_nonneg u0 u1 v1 z)
              (azim_lt_two_pi u0 u1 v1 z) le_rfl (by positivity) hexp3)

/-- Closed-wedge conic-cap volume equals open-wedge conic-cap volume `vol D * azim / (2π)`. -/
private theorem reuhady_vol_cap_wedgeGe (v0 v1 w1 w2 : V3) (r a : ℝ) (ha : 0 < a)
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2) :
    volume.real (grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2) =
      volume.real (grutotiConicCap v0 v1 r a) * azim v0 v1 w1 w2 / (2 * Real.pi) := by
  have hne : v0 ≠ v1 := fun h => h1 (collinear3_of_eq h.symm)
  have hsub1 : grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2 ⊆
      grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2 :=
    fun z ⟨hD, hw⟩ => ⟨hD, hw.2.1.le, hw.2.2.le⟩
  have hsub2 : grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2 ⊆
      (grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) ∪
        ((affineSpan ℝ ({v0, v1, w1} : Set V3) : Set V3) ∪
          (affineSpan ℝ ({v0, v1, w2} : Set V3) : Set V3)) := by
    rintro z ⟨hD, ha1, ha2⟩
    by_cases hzcol : Collinear3 v0 v1 z
    · exact Or.inr (Or.inl (reuhady_collinear3_mem_plane hne hzcol))
    · by_cases h0 : azim v0 v1 w1 z = 0
      · exact Or.inr (Or.inl (p23_mem_plane_of_azim_eq hne h1 hzcol (Or.inl h0)))
      · rcases eq_or_lt_of_le ha2 with heq | hlt
        · exact Or.inr (Or.inr (p23_mem_affineSpan_of_affGe
            (p23_affGt_sub_affGe _ _ ((azim_eq_azim_iff_alt h1 hzcol h2).mp heq))))
        · exact Or.inl ⟨hD, hzcol, lt_of_le_of_ne ha1 (Ne.symm h0), hlt⟩
  have hvol : volume (grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2) =
      volume (grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    calc volume (grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2)
        ≤ volume ((grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) ∪
            ((affineSpan ℝ ({v0, v1, w1} : Set V3) : Set V3) ∪
              (affineSpan ℝ ({v0, v1, w2} : Set V3) : Set V3))) := measure_mono hsub2
      _ ≤ volume (grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) +
            volume ((affineSpan ℝ ({v0, v1, w1} : Set V3) : Set V3) ∪
              (affineSpan ℝ ({v0, v1, w2} : Set V3) : Set V3)) := measure_union_le _ _
      _ = volume (grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) := by
            rw [reuhady_two_planes_null, add_zero]
  rw [Measure.real_def, hvol, ← Measure.real_def]
  exact volumeConicCapWedge v0 v1 w1 w2 r a ha h1 h2

/-- HOL `REUHADY` (consumed by `Kepler.Text.Packing.Ox3q1h.Defs.REUHADY`):
the dihedral angles of all Marchal cells along a short edge inside `wedgeGe u0 u1 v1 v2`
sum to `azim u0 u1 v1 v2`. Derived directly from `grutoti_edge_cap_package`. -/
theorem REUHADY_p24 : ∀ (V : Set V3) (u0 u1 : V3) (vl1 vl2 : List V3) (v1 v2 : V3)
    (e : Set V3) (w1 w2 : V3), saturated V → Packing V → dist u0 u1 < Real.sqrt 8 →
    e = {u0, u1} → ¬(azim u0 u1 w1 w2 = 0) →
    hl vl1 < Real.sqrt 2 ∧ hl vl2 < Real.sqrt 2 →
    barV V 2 vl1 ∧ barV V 2 vl2 →
    ((truncateSimplex 1 vl1).toFinset : Set V3) = e ∧
    ((truncateSimplex 1 vl2).toFinset : Set V3) = e ∧
    v1 = elV vl1 2 ∧ v2 = elV vl2 2 ∧
    (∀ X : Set V3, X ∈ mcellSet V ∧ e ∈ edgeX V X →
      X ⊆ wedgeGe u0 u1 v1 v2 ∨ X ⊆ wedgeGe u0 u1 v2 v1) →
    setSum {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 v1 v2} (fun t => dihX V t (u0, u1)) =
      azim u0 u1 v1 v2 := by
  intro V u0 u1 vl1 vl2 v1 v2 e _w1 _w2 hs hp hdist he _haz _hhl ⟨hbar1, hbar2⟩
    ⟨htr1, htr2, hv1, hv2, heX⟩
  obtain ⟨hu0V, hu1V, hnc1⟩ := reuhady_extract hp hbar1 (by rw [htr1, he]) hv1
  have hnc2 := (reuhady_extract hp hbar2 (by rw [htr2, he]) hv2).2.2
  have hu01 : u0 ≠ u1 := fun h => hnc1 (collinear3_of_eq h.symm)
  have hhlpair : hl [u0, u1] < Real.sqrt 2 := reuhady_hl_pair_lt_sqrt2 hdist
  obtain ⟨r, d, _hr0, hr1, hd0, _hd1, hfin, hvolD, hmeas, hpair, htop, hcovNull, hpt⟩ :=
    grutoti_edge_cap_package V u0 u1 e hs hp hu0V hu1V hu01 hhlpair he
  set D := grutotiConicCap u0 u1 r d
  set W1 := wedgeGe u0 u1 v1 v2
  set W2 := wedgeGe u0 u1 v2 v1
  set s := grutotiEdgeCells V e
  set s1 : Set (Set V3) := {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X ∧ X ⊆ W1}
  have hs1sub : s1 ⊆ s := fun _ h => ⟨h.1, h.2.1⟩
  have hs1fin : s1.Finite := hfin.subset hs1sub
  set T := ⋃₀ ((fun X => X ∩ D) '' s)
  set T1 := ⋃₀ ((fun X => X ∩ D) '' s1)
  have hT1sub : T1 ⊆ D ∩ W1 := by
    rintro z hz
    obtain ⟨_, ⟨X, hX, rfl⟩, hzX, hzD⟩ := Set.mem_sUnion.mp hz
    exact ⟨hzD, hX.2.2 hzX⟩
  have hDWtop : volume (D ∩ W1) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (measure_mono fun z hz => Metric.closedBall_subset_closedBall hr1
      (grutoti_cap_subset_closedBall u0 u1 r d hz.1)) measure_closedBall_lt_top)
  have hT1top : volume T1 ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hT1sub) (lt_top_iff_ne_top.mpr hDWtop))
  have hdiffNull : volume ((D ∩ W1) \ T1) = 0 := by
    refine measure_mono_null (fun z ⟨⟨hzD, hzW1⟩, hzT1⟩ => ?_)
      (measure_union_null hcovNull (reuhady_wedgeGe_inter_null u0 u1 v1 v2 hnc1 hnc2))
    by_cases hzT : z ∈ T
    · obtain ⟨_, ⟨X, hX, rfl⟩, hzX, _⟩ := Set.mem_sUnion.mp hzT
      rcases heX X hX with hXW1 | hXW2
      · exact False.elim (hzT1 (Set.mem_sUnion.mpr ⟨X ∩ D, ⟨X, ⟨hX.1, hX.2, hXW1⟩, rfl⟩, hzX, hzD⟩))
      · exact Or.inr ⟨hzW1, hXW2 hzX⟩
    · exact Or.inl ⟨hzD, hzT⟩
  have hT1vol : volume.real T1 = volume.real (D ∩ W1) := by
    have hge : volume (D ∩ W1) ≤ volume T1 := by
      have h1 : D ∩ W1 ⊆ T1 ∪ ((D ∩ W1) \ T1) := fun z hz => by
        by_cases h : z ∈ T1
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩
      calc volume (D ∩ W1) ≤ volume (T1 ∪ ((D ∩ W1) \ T1)) := measure_mono h1
        _ ≤ volume T1 + volume ((D ∩ W1) \ T1) := measure_union_le _ _
        _ = volume T1 := by rw [hdiffNull, add_zero]
    exact le_antisymm ((ENNReal.toReal_le_toReal hT1top hDWtop).mpr (measure_mono hT1sub))
      ((ENNReal.toReal_le_toReal hDWtop hT1top).mpr hge)
  have hsum1 : setSum s1 (fun X => volume.real (X ∩ D)) = volume.real (D ∩ W1) := by
    rw [p23_measure_setSum_biUnion hs1fin (fun X hX => hmeas X (hs1sub hX))
      (fun X hX Y hY hne => hpair X (hs1sub hX) Y (hs1sub hY) hne)
      (fun X hX => htop X (hs1sub hX))]
    exact hT1vol
  have hsum2 : setSum s1 (fun X => volume.real (X ∩ D)) =
      volume.real D * setSum s1 (fun X => dihX V X (u0, u1)) / (2 * Real.pi) :=
    (p23_setSum_congr hs1fin fun X hX => hpt X (hs1sub hX)).trans
      (grutoti_setSum_mul_div s1 (volume.real D) (fun X => dihX V X (u0, u1)) hs1fin)
  have hvolW : volume.real (D ∩ W1) = volume.real D * azim u0 u1 v1 v2 / (2 * Real.pi) :=
    reuhady_vol_cap_wedgeGe u0 u1 v1 v2 r d hd0 hnc1 hnc2
  have heq : volume.real D * setSum s1 (fun X => dihX V X (u0, u1)) / (2 * Real.pi) =
      volume.real D * azim u0 u1 v1 v2 / (2 * Real.pi) := hsum2.symm.trans (hsum1.trans hvolW)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hDne : volume.real D ≠ 0 := ne_of_gt hvolD
  exact mul_left_cancel₀ hDne ((div_left_inj₀ h2pi).mp heq)

end Kepler.Text
end
