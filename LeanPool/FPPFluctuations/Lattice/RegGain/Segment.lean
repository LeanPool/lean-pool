/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The segment used to witness heavy edges in an open variance box. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance CurvatureVariance.Infra.FPP
  SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regGain_step {v : Vertex 1} (w : (latticeGraph 1).Walk 0 v)
    {k : ℕ} (hk : k < w.length) :
    |(w.getVert (k + 1)).1 - (w.getVert k).1| ≤ 1 := by
  have h := stripCompare_abs_fst_le_norm (point (w.getVert (k + 1)) - point (w.getVert k))
  have hn := norm_point_sub_point_of_adj (w.adj_getVert_succ hk)
  rw [norm_sub_rev] at hn
  rw [hn] at h
  change |((w.getVert (k + 1)).1 : ℝ) - ((w.getVert k).1 : ℝ)| ≤ 1 at h
  exact_mod_cast h

private theorem regGain_firstHit_index {v : Vertex 1} (w : (latticeGraph 1).Walk 0 v)
    {i y : ℤ} (h : regFirstHit i w = some (vtx i y)) :
    let a := w.support.findIdx (fun x => x.1 == i)
    a ≤ w.length ∧ w.getVert a = vtx i y := by
  dsimp only [regFirstHit] at h
  rw [List.find?_eq_getElem?_findIdx] at h
  obtain ⟨ha, _⟩ := List.getElem?_eq_some_iff.mp h
  have hle : w.support.findIdx (fun x => x.1 == i) ≤ w.length := by
    have hh := ha
    rw [Walk.length_support] at hh
    omega
  exact ⟨hle, Option.some.inj ((w.getVert_eq_support_getElem? hle).trans h)⟩

private theorem regGain_crossing_indices {v : Vertex 1} (w : (latticeGraph 1).Walk 0 v)
    {i l r : ℤ} (hi : 0 ≤ i) (hil : i < l) (hlr : l < r) (hr : r ≤ v.1)
    {y : ℤ} (hy : regFirstHit i w = some (vtx i y)) :
    ∃ a j k : ℕ, w.getVert a = vtx i y ∧ a ≤ j ∧ j ≤ k ∧ k ≤ w.length ∧
      (w.getVert j).1 = l ∧ (w.getVert k).1 = r ∧
      ∀ m : ℕ, j ≤ m → m ≤ k → l ≤ (w.getVert m).1 ∧ (w.getVert m).1 ≤ r := by
  let col (m : ℕ) := (w.getVert m).1
  let a := w.support.findIdx (fun x => x.1 == i)
  have ha := regGain_firstHit_index w hy
  have hca : col a = i := congrArg Prod.fst ha.2
  have hend : col w.length = v.1 := by simp [col]
  have hex : ∃ k, r ≤ col k := ⟨w.length, hr.trans_eq hend.symm⟩
  let k := Nat.find hex
  have hk : r ≤ col k := Nat.find_spec hex
  have hkN : k ≤ w.length := Nat.find_min' hex (hr.trans_eq hend.symm)
  have hk0 : 0 < k := by
    have hc : col 0 = 0 := by simp [col]
    by_contra! h
    rw [show k = 0 by omega, hc] at hk
    omega
  have hpre (m : ℕ) (hm : m < k) : col m < r := lt_of_not_ge (Nat.find_min hex hm)
  have hkr : col k = r := by
    have hs := abs_le.mp (regGain_step w (k := k - 1) (by omega))
    rw [show k - 1 + 1 = k by omega] at hs
    have hh := hpre (k - 1) (by omega)
    have hs' : col k - col (k - 1) ≤ 1 := hs.2
    omega
  have hak : a < k := by
    have hlen : k < w.support.length := by rw [Walk.length_support]; omega
    have hp : (fun x : Vertex 1 => x.1 == r) w.support[k] := by
      rw [← w.getVert_eq_support_getElem hkN]
      exact beq_iff_eq.mpr hkr
    have hh : w.support.findIdx (fun x => x.1 == r) = k := by
      refine (List.findIdx_eq hlen).2 ⟨hp, fun m hm => ?_⟩
      rw [← w.getVert_eq_support_getElem (show m ≤ w.length by omega)]
      exact beq_eq_false_iff_ne.mpr (hpre m hm).ne
    rw [← hh]
    exact reg_firstHit_index_lt w hi (hil.trans hlr) hr
  have hret : ∃ d, col (k - d) ≤ l :=
    ⟨k - a, by rw [show k - (k - a) = a by omega, hca]; exact hil.le⟩
  let d := Nat.find hret
  let j := k - d
  have hd : d ≤ k - a := Nat.find_min' hret (by
    rw [show k - (k - a) = a by omega, hca]
    exact hil.le)
  have hj : col j ≤ l := Nat.find_spec hret
  have haj : a ≤ j := by dsimp [j]; omega
  have hjk : j < k := by
    by_contra! hh
    have he : j = k := by dsimp [j] at *; omega
    rw [he, hkr] at hj
    omega
  have hafter (m : ℕ) (hm : j < m) (hm' : m ≤ k) : l < col m := by
    have hh := Nat.find_min hret (m := k - m) (show k - m < d by dsimp [j] at hm; omega)
    rwa [show k - (k - m) = m by omega, not_le] at hh
  have hjl : col j = l := by
    have hs := abs_le.mp (regGain_step w (k := j) (by omega))
    have hh := hafter (j + 1) (by omega) (by omega)
    have hs' : col (j + 1) - col j ≤ 1 := hs.2
    omega
  refine ⟨a, j, k, ha.2, haj, hjk.le, hkN, hjl, hkr, fun m hm hm' => ⟨?_, ?_⟩⟩
  · rcases hm.eq_or_lt with rfl | hm
    · exact hjl.ge
    · exact (hafter m hm hm').le
  · rcases hm'.eq_or_lt with rfl | hm'
    · exact hkr.le
    · exact (hpre m hm').le

private theorem regGain_vertical_of_direction {t : ℝ} (ht : |t| ≤ 1) {z : Pt 1}
    (hz : 0 < z.fst) (hd : ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖ ≤ 1 / 4) :
    |z.snd 0| ≤ 5 * z.fst := by
  let R := ‖z‖
  let E := ‖pt2 1 t‖
  have hR : 0 < R := hz.trans_le ((le_abs_self _).trans (stripCompare_abs_fst_le_norm z))
  have hEl : 1 ≤ E := by
    have h := stripCompare_abs_fst_le_norm (pt2 1 t)
    change |(1 : ℝ)| ≤ E at h
    simpa only [abs_one] using h
  have hEu : E ≤ 2 := by
    rw [show E = ‖pt2 1 t‖ by rfl, apGeom_pt2_norm, Real.sqrt_le_left (by norm_num)]
    have hs : t ^ 2 ≤ 1 := by nlinarith only [sq_abs t, ht, abs_nonneg t]
    nlinarith only [hs]
  have hE := zero_lt_one.trans_le hEl
  have hx := abs_le.mp ((stripCompare_abs_fst_le_norm _).trans hd)
  have hy := ((stripCompare_abs_snd_le_norm _).trans hd)
  change -(1 / 4 : ℝ) ≤ R⁻¹ * z.fst - E⁻¹ * 1 ∧ _ at hx
  change |R⁻¹ * z.snd 0 - E⁻¹ * t| ≤ 1 / 4 at hy
  have hlo : (1 / 2 : ℝ) ≤ E⁻¹ := by
    rw [← one_div, le_div_iff₀ hE]
    linarith only [hEu]
  have hhi : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hEl
  have hlong : (1 / 4 : ℝ) ≤ R⁻¹ * z.fst := by linarith only [hx.1, hlo]
  have ht' : |E⁻¹ * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hE)]
    exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hE.le)).trans
      (by rwa [mul_one])
  have hvert : R⁻¹ * |z.snd 0| ≤ (5 / 4 : ℝ) := by
    rw [← abs_of_pos (inv_pos.mpr hR), ← abs_mul]
    have hh := abs_sub_le (R⁻¹ * z.snd 0) (E⁻¹ * t) (0 : ℝ)
    simp only [sub_zero] at hh
    linarith only [hh, hy, ht']
  have hlong' : R ≤ 4 * z.fst := by
    rw [inv_mul_eq_div, le_div_iff₀ hR] at hlong
    linarith only [hlong]
  have hvert' : |z.snd 0| ≤ (5 / 4 : ℝ) * R := by
    rwa [inv_mul_eq_div, div_le_iff₀ hR] at hvert
  linarith only [hvert', hlong']

/-- A direction bound on the selected walk puts its middle crossing inside the fresh box. -/
theorem regGain_heavy_segment {t L : ℝ} (ht : |t| ≤ 1) {n b : ℕ} (hb : 12 ≤ b)
    (hbn : b ≤ n / 3) (hL : L ≤ (b / 4 : ℕ)) {i y : ℤ} (hi : i ∈ regMiddle n)
    (w : (latticeGraph 1).Walk 0 (regTarget n t)) (hw : w.IsPath)
    (hy : regFirstHit i w = some (vtx i y))
    (hdir : ∀ a m : ℕ, a ≤ m → m ≤ w.length →
      let z := point (w.getVert m) - point (w.getVert a)
      L ≤ ‖z‖ → ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖ ≤ 1 / 4)
    (v : ℝ≥0) (ω : Config 1) :
    ∃ x ∈ w.support, ∃ z, ∃ q : (latticeGraph 1).Walk x z,
      q.IsPath ∧ (b : ℝ) / 3 ≤ q.length ∧ heavyCount v ω q ≤ regHeavyIn v i y b ω w := by
  classical
  let l : ℤ := i + ((b / 4 : ℕ) : ℤ)
  let r : ℤ := i + ((3 * b / 4 : ℕ) : ℤ)
  obtain ⟨hil, hir⟩ := Finset.mem_Icc.mp hi
  change ((n : ℤ) + 2) / 3 ≤ i at hil
  change i ≤ 2 * (n : ℤ) / 3 at hir
  have hli : i < l := by dsimp [l]; omega
  have hlr : l < r := by dsimp [l, r]; omega
  have hrn : r ≤ (regTarget n t).1 := by
    change r ≤ (n : ℤ)
    dsimp [r]
    omega
  obtain ⟨a, j, k, ha, haj, hjk, hkN, hj, hk, hcols⟩ :=
    regGain_crossing_indices w (show 0 ≤ i by omega) hli hlr hrn hy
  let q := ((w.take k).drop j).copy (by rw [Walk.take_getVert, min_eq_right hjk]) rfl
  have hqLen : q.length = k - j := by simp [q, min_eq_left hkN]
  have hqVert (m : ℕ) (hm : m ≤ q.length) : q.getVert m = w.getVert (j + m) := by
    rw [hqLen] at hm
    simp [q, Walk.drop_getVert, Walk.take_getVert, min_eq_right (by omega : j + m ≤ k)]
  have hbox (m : ℕ) (hm : j ≤ m) (hm' : m ≤ k) :
      i < (w.getVert m).1 ∧ (w.getVert m).1 < i + (b : ℤ) ∧
        |(w.getVert m).2 0 - y| ≤ 10 * (b : ℤ) := by
    have hc := hcols m hm hm'
    refine ⟨hli.trans_le hc.1, hc.2.trans_lt (by dsimp [r]; omega), ?_⟩
    let z := point (w.getVert m) - point (vtx i y)
    have hlow : ((b / 4 : ℕ) : ℝ) ≤ z.fst := by
      change ((b / 4 : ℕ) : ℝ) ≤ ((w.getVert m).1 : ℝ) - (i : ℝ)
      have hh : ((b / 4 : ℕ) : ℤ) ≤ (w.getVert m).1 - i := by dsimp [l] at hc; omega
      rw [← Int.cast_sub, ← Int.cast_natCast]
      exact Int.cast_le.mpr hh
    have hhigh : z.fst ≤ b := by
      change ((w.getVert m).1 : ℝ) - (i : ℝ) ≤ (b : ℝ)
      have hh : (w.getVert m).1 - i ≤ (b : ℤ) := by dsimp [r] at hc; omega
      exact_mod_cast hh
    have hpos : 0 < z.fst := (Nat.cast_pos.mpr (by omega : 0 < b / 4)).trans_le hlow
    have hz : L ≤ ‖z‖ := hL.trans (hlow.trans
      ((le_abs_self _).trans (stripCompare_abs_fst_le_norm z)))
    have hd := hdir a m (haj.trans hm) (hm'.trans hkN)
    rw [ha] at hd
    have hv := regGain_vertical_of_direction ht hpos (hd hz)
    change |((w.getVert m).2 0 : ℝ) - (y : ℝ)| ≤ _ at hv
    have hv' : |((w.getVert m).2 0 : ℝ) - (y : ℝ)| ≤ 10 * (b : ℝ) := by
      linarith only [hv, hhigh, Nat.cast_nonneg (α := ℝ) b]
    exact_mod_cast hv'
  refine ⟨_, w.getVert_mem_support j, _, q, ?_, ?_, ?_⟩
  · exact (Walk.isPath_copy _ _ _).mpr ((hw.take k).drop j)
  · have hn := CurvatureVariance.Infra.FPP.norm_point_sub_le_length q
    rw [norm_sub_rev] at hn
    have hh := (stripCompare_abs_fst_le_norm _).trans hn
    change |((w.getVert k).1 : ℝ) - ((w.getVert j).1 : ℝ)| ≤ (q.length : ℝ) at hh
    rw [hk, hj, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlr.le))] at hh
    have hspan : (b : ℤ) ≤ 3 * (r - l) := by dsimp [l, r]; omega
    have hspan' : (b : ℝ) ≤ 3 * ((r : ℝ) - (l : ℝ)) := by exact_mod_cast hspan
    linarith only [hh, hspan']
  · let heavy (d : (latticeGraph 1).Dart) :=
      decide (v ≤ ω ⟨d.edge, d.edge_mem⟩)
    let inside (d : (latticeGraph 1).Dart) :=
      decide ((⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ regVarianceEdges i y b ∧
        v ≤ ω ⟨d.edge, d.edge_mem⟩)
    have heq : q.darts.filter heavy = q.darts.filter inside := by
      refine List.filter_congr fun d hd => ?_
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
      have hm' : m < q.length := by simpa only [Walk.length_darts] using hm
      have hmb : j + m ≤ k := by omega
      have hms : j + (m + 1) ≤ k := by omega
      have he : (⟨q.darts[m].edge, q.darts[m].edge_mem⟩ : Edge 1) ∈ regVarianceEdges i y b := by
        rw [Walk.darts_getElem_eq_getVert]
        intro z hz
        change z ∈ s(q.getVert m, q.getVert (m + 1)) at hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · rw [hqVert m hm'.le]
          exact hbox _ (by omega) hmb
        · rw [hqVert (m + 1) (by omega)]
          exact hbox _ (by omega) hms
      simp only [heavy, inside, he, true_and]
    have hsub : List.Sublist q.darts w.darts := by
      rw [show q.darts = (w.darts.take k).drop j by
        simp only [q, Walk.darts_copy, Walk.darts_drop, Walk.darts_take]]
      exact (List.drop_sublist _ _).trans (List.take_sublist _ _)
    change (q.darts.filter heavy).length ≤ (w.darts.filter inside).length
    rw [heq]
    exact (hsub.filter inside).length_le

end FPPLattice
