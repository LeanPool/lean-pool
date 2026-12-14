/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rounding the prescribed anchors on the common cuts of the four rows. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Global cut height for the prescribed scaled transverse coordinate. -/
@[expose] noncomputable def upperAnchorHeight (μ : PtNorm 1) (t r : ℝ) (L d : ℕ)
    (o : Site) (c : ℤ) (y : ℝ) : ℤ :=
  o.2 * d + round (t * (((c - o.1 : ℤ) : ℝ) * L) + y * scaleW μ r t)

/-- The base shift of a row cancels when a row anchor is expressed in global cut coordinates. -/
theorem upper_channelAnchor_eq (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (i : Fin 4)
    (a y : ℝ) (c : ℤ) (hW : scaleW μ r t ≠ 0)
    (ha : round (a * r) = (c - rowCut L r o i) * L) :
    channelAnchor μ t r L (rowCut L r o i) (rowBase t L d r o i)
      a (y - rowShift μ t L d r o i) =
      cutSite L c (upperAnchorHeight μ t r L d o c y) := by
  let k := rowCut L r o i
  let w := round (t * (((k - o.1 : ℤ) : ℝ) * L))
  have hbase : rowBase t L d r o i = o.2 * d + w := rfl
  have hoff : lineOffset t 0
      (cutSite L k (rowBase t L d r o i) - siteVertex L d o) =
      (w : ℝ) - t * (((k - o.1 : ℤ) : ℝ) * L) := by
    simp only [hbase, lineOffset, cutSite, siteVertex, vtx, Prod.fst_sub, Prod.snd_sub,
      Pi.sub_apply,
      add_sub_cancel_left, sub_zero, ← sub_mul, Int.cast_mul, Int.cast_natCast]
  rw [rowShift, ← show k = rowCut L r o i from rfl, hoff, channelAnchor, ha, hbase]
  have harg :
      t * ((((c - k) * L : ℤ) : ℝ)) +
        (y - ((w : ℝ) - t * (((k - o.1 : ℤ) : ℝ) * L)) / scaleW μ r t) * scaleW μ r t =
        (t * (((c - o.1 : ℤ) : ℝ) * L) + y * scaleW μ r t) - w := by
    simp only [sub_mul, div_mul_cancel₀ _ hW]
    push_cast
    ring
  change vtx (k * L + (c - k) * L) _ = _
  rw [harg, round_sub_intCast]
  simp only [upperAnchorHeight, cutSite, add_assoc, ← add_mul, add_sub_cancel]

/-- A target that is already an integer lattice height is recovered exactly by anchor rounding. -/
theorem upper_anchorHeight_scaledY (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (c y : ℤ)
    (hW : scaleW μ r t ≠ 0) :
    upperAnchorHeight μ t r L d o c
      (scaledY μ t (siteVertex L d o) r (cutSite L c y)) = y := by
  have harg : t * (((c - o.1 : ℤ) : ℝ) * L) +
      scaledY μ t (siteVertex L d o) r (cutSite L c y) * scaleW μ r t =
      ((y - o.2 * d : ℤ) : ℝ) := by
    rw [scaledY, div_mul_cancel₀ _ hW]
    simp only [lineOffset, cutSite, siteVertex, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      sub_zero,
      ← sub_mul, Int.cast_mul, Int.cast_natCast, add_sub_cancel]
  rw [upperAnchorHeight, harg, round_intCast]
  omega

/-- The scaled cut has no rounding error when its offset is an integer number of layers. -/
theorem upper_scaledCut_eq (L : ℕ) {r : ℝ} (o : Site) (u : ℝ) (s : ℤ)
    (hL : (L : ℝ) ≠ 0) (hs : u * r = (s : ℝ) * L) :
    scaledCut L r o u = (o.1 : ℤ) + s := by
  rw [scaledCut, hs, mul_div_cancel_right₀ _ hL, Int.floor_intCast]

/-- Whole layers in a row when its length is an integer multiple of the layer width. -/
theorem upper_rowLayers_eq (L : ℕ) {r : ℝ} (i : Fin 4) (s : ℕ)
    (hL : (L : ℝ) ≠ 0) (hs : rowLength i * r = (s : ℝ) * L) :
    rowLayers L r i = s := by
  rw [rowLayers, hs, mul_div_cancel_right₀ _ hL, Nat.floor_natCast]

/-- The walk prescribed by one curve, expressed at its two global cuts with its cost in
physical units. -/
theorem upper_channel_crossing (μ : PtNorm 1) (t r α S H ε : ℝ) (L d : ℕ) (o : Site) (i : Fin 4)
    {n : ℕ} (f : Fin n → ℝ → ℝ) (cost : Fin n → ℝ)
    (box : Set (Vertex 1)) (ω : Config 1)
    (hQ : 0 < scaleR μ r t) (hW : scaleW μ r t ≠ 0)
    (hP : ChannelPrescribes μ t r α S H ε L (rowCut L r o i) (rowLayers L r i) (rowBase t L d r o i)
      (fun l a => f l a - rowShift μ t L d r o i) (fun l => cost l / scaleR μ r t) box ω)
    (hr : α * r = ((rowLayers L r i : ℕ) : ℝ) * L) (l : Fin n) :
    let a := rowCut L r o i
    let b := a + rowLayers L r i
    ∃ p : (latticeGraph 1).Walk (cutSite L a (upperAnchorHeight μ t r L d o a (f l 0)))
        (cutSite L b (upperAnchorHeight μ t r L d o b (f l α))),
      IsLayeredWalk L a b p ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ cost l + (-S + ε) * scaleR μ r t := by
  dsimp only
  obtain ⟨p, hp, _, hcost⟩ := hP.1 l
  have ha := upper_channelAnchor_eq μ t r L d o i 0 (f l 0) (rowCut L r o i) hW (by simp)
  have hb := upper_channelAnchor_eq μ t r L d o i α (f l α)
    (rowCut L r o i + rowLayers L r i) hW (by
      rw [hr]
      rw [← Int.cast_natCast (R := ℝ) (rowLayers L r i), ← Int.cast_natCast (R := ℝ) L,
        ← Int.cast_mul, round_intCast, add_sub_cancel_left])
  have hchange := (div_le_iff₀ hQ).mp hcost
  rw [add_mul, add_mul, div_mul_cancel₀ _ hQ.ne'] at hchange
  have h := show reducedCost μ t (deriv (slopeCost μ) t) ω p ≤
      cost l + (-S + ε) * scaleR μ r t by
    rw [add_mul]
    linarith only [hchange]
  rw [← ha, ← hb]
  exact ⟨p, hp, h⟩

end FPPCurvature
