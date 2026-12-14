/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two core endpoints are on the correct side of the trimming cuts, with heights close to
the prescribed anchors (pl:4849–4850). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem restore_row_channelHeight (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site)
    (i : Fin 4) (v : Vertex 1) :
    channelHeight μ t r L (rowCut L r o i) (rowBase t L d r o i) v + rowShift μ t L d r o i =
      scaledY μ t (siteVertex L d o) r v := by
  simp only [channelHeight, rowShift, scaledY, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub, sub_zero, ← add_div]
  congr 1
  ring

private theorem restore_row_channelTime (L d : ℕ) (r : ℝ) (o : Site) (i : Fin 4) (v : Vertex 1) :
    channelTime L r (rowCut L r o i) v +
      (((rowCut L r o i - o.1 : ℤ) : ℝ) * L) / r =
      scaledU (siteVertex L d o) r v := by
  simp only [channelTime, scaledU, siteVertex, cutSite, vtx, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, ← add_div]
  congr 1
  ring

private theorem restore_row_columns {L : ℕ} (hL : 1 ≤ L) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {a b : ℕ} (hab : a < b) (hb : b ≤ p.length)
    {c : ℤ} {ℓ : ℕ} (h : IsLayeredWalk L c (c + ℓ) ((p.drop a).take (b - a))) :
    c * L ≤ (p.getVert a).1 ∧ (p.getVert b).1 ≤ (c + ℓ) * L := by
  let q := (p.drop a).take (b - a)
  have hn : ¬q.Nil := by
    rw [← Walk.length_eq_zero_iff]
    dsimp only [q]
    rw [← Walk.length_darts, Walk.darts_take, Walk.darts_drop, List.length_take,
      List.length_drop, Walk.length_darts]
    omega
  have hc := compact_walk_columns hL q h hn
  have hend := (hc _ q.end_mem_support).2
  change ((p.drop a).getVert (b - a)).1 ≤ _ at hend
  exact ⟨(hc _ q.start_mem_support).1, by
    simpa only [Walk.drop_getVert, Nat.add_sub_of_le hab.le] using hend⟩

private theorem restore_lerp_start {A B s η K : ℝ} (hA : |A| ≤ K) (hB : |B| ≤ K)
    (hs : 0 ≤ s) (hsη : s ≤ η) : |lerp A B s - A| ≤ (2 * K) * η := by
  rw [lerp, add_sub_cancel_left, abs_mul, abs_of_nonneg hs, mul_comm s]
  apply mul_le_mul ((abs_sub _ _).trans (by linarith only [hA, hB])) hsη hs
  linarith only [hA, abs_nonneg A]

private theorem restore_lerp_end {A B s η K : ℝ} (hA : |A| ≤ K) (hB : |B| ≤ K)
    (hs : s ≤ 1) (hsη : 1 - η ≤ s) : |lerp A B s - B| ≤ (2 * K) * η := by
  have he : lerp A B s - B = lerp B A (1 - s) - B := by rw [lerp, lerp]; ring
  rw [he]
  exact restore_lerp_start hB hA (sub_nonneg.mpr hs) (by linarith only [hsη])

/-- The row's first and last vertices approach the prescribed anchor heights and lie inside the
row's time window. The common centering displacement cancels in the height comparison. -/
theorem restore_row_endpoints (μ : PtNorm 1) (t r : ℝ) {L d : ℕ} (hL : 1 ≤ L)
    (hr : 0 < r) (o : Site) (i : Fin 4) (A B α Si Hs εv bc K : ℝ)
    (hA : |A| ≤ K) (hB : |B| ≤ K) (hα : 0 < α)
    (hrow : ((rowLayers L r i : ℝ) * L) = α * r)
    (box : Set (Vertex 1)) (ω : Config 1)
    {u v : Vertex 1} (walk : (latticeGraph 1).Walk u v) (a b : ℕ)
    (h : RowSegment μ t r α L (rowCut L r o i) (rowLayers L r i) (rowBase t L d r o i)
      Si Hs εv (fun s => lerp A B (s / α) - rowShift μ t L d r o i) bc box ω walk a b) :
    let O := siteVertex L d o
    let time := (((rowCut L r o i - o.1 : ℤ) : ℝ) * L) / r
    time ≤ scaledU O r (walk.getVert a) ∧ scaledU O r (walk.getVert a) ≤ time + εv ∧
    time + α - εv ≤ scaledU O r (walk.getVert b) ∧ scaledU O r (walk.getVert b) ≤ time + α ∧
    |scaledY μ t O r (walk.getVert a) - A| ≤ εv + (2 * K) * (εv / α) ∧
    |scaledY μ t O r (walk.getVert b) - B| ≤ εv + (2 * K) * (εv / α) := by
  dsimp only
  let O := siteVertex L d o
  let c := rowCut L r o i
  let time := (((c - o.1 : ℤ) : ℝ) * L) / r
  let s := channelTime L r c
  obtain ⟨hab, hb, hlay, _, _, _, _, _, _, hta, htb, hy, _⟩ := h
  obtain ⟨hcolA, hcolB⟩ := restore_row_columns hL walk hab hb hlay
  have hsa : 0 ≤ s (walk.getVert a) := by
    apply div_nonneg _ hr.le
    exact_mod_cast sub_nonneg.mpr hcolA
  have hsb : s (walk.getVert b) ≤ α := by
    apply (div_le_iff₀ hr).2
    rw [← hrow]
    exact_mod_cast (show (walk.getVert b).1 - c * L ≤ (rowLayers L r i : ℤ) * L by
      change (walk.getVert b).1 ≤ (c + (rowLayers L r i : ℤ)) * L at hcolB
      rw [add_mul] at hcolB
      omega)
  have hua := restore_row_channelTime L d r o i (walk.getVert a)
  have hub := restore_row_channelTime L d r o i (walk.getVert b)
  change s (walk.getVert a) ≤ εv at hta
  change α - εv ≤ s (walk.getVert b) at htb
  change s (walk.getVert a) + time = _ at hua
  change s (walk.getVert b) + time = _ at hub
  have hc (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) :
      |scaledY μ t O r (walk.getVert j) - lerp A B (s (walk.getVert j) / α)| ≤ εv := by
    rw [← restore_row_channelHeight μ t r L d o i]
    convert hy j hj hj' using 2
    ring
  refine ⟨by linarith only [hua, hsa], by linarith only [hua, hta],
    by linarith only [hub, htb], by linarith only [hub, hsb], ?_, ?_⟩
  · have hh := restore_lerp_start hA hB (div_nonneg hsa hα.le)
      (div_le_div_of_nonneg_right hta hα.le)
    exact (abs_sub_le _ _ _).trans (add_le_add (hc a le_rfl hab.le) hh)
  · have he : 1 - εv / α ≤ s (walk.getVert b) / α := by
      rw [← div_self hα.ne', ← sub_div]
      exact div_le_div_of_nonneg_right htb hα.le
    have hh := restore_lerp_end hA hB ((div_le_one hα).mpr hsb) he
    exact (abs_sub_le _ _ _).trans (add_le_add (hc b hab.le le_rfl) hh)

end FPPCurvature
