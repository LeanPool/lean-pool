/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.Aligned
public import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.RowGeometry
import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.ChannelTransport

/-! Transfer the selected prescription in aligned coordinates to a completed assignment. -/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Box sites expressed in the coordinates of the assignment's exterior sample. -/
def yMainSiteBox (a : Vertex 1) (e : Bool) (B : Set (Vertex 1)) : Set (Vertex 1) :=
  if e then (fun x => x + a) '' B else B

/-- On the row band the completed assignment sees the row change for the selected sample.
Every possible change of the other sample in this row is confined to the same side of the swap. -/
theorem yMain_assignment_row_change {S H : Set RCoord} (a : Vertex 1) (inner e f : Bool)
    (z z' ζ : PairSample) (B : Set (Edge 1)) (V : Bool → Set (Edge 1))
    (hside : ∀ g x, x ∈ V g → ((WeightKind.primary, x) ∈ S ↔ inner = true))
    (hhole : ∀ x ∈ B, (WeightKind.primary, x) ∉ H)
    (hfixed : ∀ g x, x ∈ B → x ∉ V g →
      z' (yMainAligned a g (WeightKind.primary, x)) = z (yMainAligned a g (WeightKind.primary, x)))
    (w : Config 1)
    (hact : ∀ x ∈ V (if inner then f else e),
      z' (yMainAligned a (if inner then f else e) (WeightKind.primary, x)) = w x)
    (hw : ∀ x ∉ V (if inner then f else e),
      w x = yMainEnvironments S a inner (if inner then f else e) z (if e = f then 0 else 1) x)
    (x : Edge 1) (hx : x ∈ B) :
    assignment S a e f (completion H a z' ζ) (yMainAligned a e (WeightKind.primary, x)).2 = w x :=
    by
  let g := if inner then f else e
  let c : RCoord := (WeightKind.primary, x)
  have he := yMain_environments_assignment S a inner e f z
  change assignment S a e f (completion H a z' ζ) (yMainAligned a e c).2 = w x
  rw [yMain_assignment_aligned]
  by_cases hv : x ∈ V g
  · have hs := hside g x hv
    cases inner
    · have hnot : c ∉ S := fun h => Bool.false_ne_true (hs.mp h)
      rw [dite_eq_right hnot, yMain_completion_aligned a e (hhole x hx)]
      exact hact x hv
    · have hin : c ∈ S := hs.mpr rfl
      rw [dite_eq_left hin, yMain_completion_aligned a f (hhole x hx)]
      exact hact x hv
  · rw [hw x hv, he]
    dsimp only
    rw [yMain_assignment_aligned]
    by_cases hc : c ∈ S
    · rw [dite_eq_left hc, dite_eq_left hc, yMain_completion_aligned a f (hhole x hx)]
      refine hfixed f x hx (fun h => ?_)
      have ht := (hside f x h).mp hc
      have hg : g = f := by simp [g, ht]
      exact hv (hg.symm ▸ h)
    · rw [dite_eq_right hc, dite_eq_right hc, yMain_completion_aligned a e (hhole x hx)]
      refine hfixed e x hx (fun h => ?_)
      have hi : inner ≠ true := fun hi => hc ((hside e x h).mpr hi)
      have hg : g = e := by cases inner <;> simp_all [g]
      exact hv (hg.symm ▸ h)

/-- A box prescription in the aligned field yields the same prescription at the true site of
the assignment. -/
theorem yMain_prescribes_at_site (μ : PtNorm 1) (t r α S Hs εv : ℝ) (L d : ℕ) (hL : 0 < L)
    (o ō : Site) (i : Fin 4) (e : Bool) {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ)
    (B : Set (Vertex 1)) (ω : Config 1)
    (hp : ChannelPrescribes μ t r α S Hs εv L (rowCut L r o i) (rowLayers L r i)
      (rowBase t L d r o i) (fun l a => f l a - rowShift μ t L d r o i) b B
      (fun x => ω (yMainAligned (siteShift L d o ō) e (WeightKind.primary, x)).2.2)) :
    ChannelPrescribes μ t r α S Hs εv L (rowCut L r (pairSite o ō e) i) (rowLayers L r i)
      (rowBase t L d r (pairSite o ō e) i)
      (fun l a => f l a - rowShift μ t L d r (pairSite o ō e) i) b
      (yMainSiteBox (siteShift L d o ō) e B) ω := by
  cases e
  · exact hp
  · simp only [pairSite, ite_true, yMainSiteBox,
      yMain_rowCut_site_shift L r o ō i, yMain_rowBase_site_shift t r L d o ō i,
      yMain_rowShift_site_shift μ t r L d o ō i]
    exact yMain_prescribes_shift hL ((ō.1 : ℤ) - o.1) ((ō.2 - o.2) * d) hp

/-- A translated box has the prescribed layer and height support at its actual site. -/
theorem yMain_box_at_site (μ : PtNorm 1) (t Dc D : ℝ) (L s d : ℕ) (hL : 0 < L)
    (o ō : Site) (i : Fin 4) (e : Bool) (B : Set (Vertex 1))
    (hW : 1 ≤ scaleW μ (2 * s * L) t) (hD : Dc + 3 ≤ D)
    (hB : edgesWithin L B ⊆ channelRegion μ t (2 * s * L) L (rowCut L (2 * s * L) o i)
      (rowLayers L (2 * s * L) i) (rowBase t L d (2 * s * L) o i) Dc)
    (x : Edge 1) (hx : x ∈ edgesWithin L (yMainSiteBox (siteShift L d o ō) e B)) :
    x ∈ layerBand L (rowCut L (2 * s * L) (pairSite o ō e) i)
      (rowCut L (2 * s * L) (pairSite o ō e) i + rowLayers L (2 * s * L) i) ∧
    |relHeight t (siteVertex L d (pairSite o ō e)) (edgeMidpoint x)| <
      (D - 1) * scaleW μ (2 * s * L) t := by
  let r : ℝ := 2 * s * L
  cases e with
  | false =>
    have h := hB hx
    exact ⟨h.1, yMain_channel_height_lt μ t r Dc D L d o i hW hD h⟩
  | true =>
    obtain ⟨y, rfl⟩ := (edgeShift (siteShift L d o ō)).surjective x
    let k : ℤ := (ō.1 : ℤ) - o.1
    let u : ℤ := (ō.2 - o.2) * d
    have hy := hB ((yMain_edgesWithin_shift hL k u B y).mp hx)
    have hly := yMain_layerOf_shift hL k u y
    have h0 : edgeShift (siteShift L d o ō) y = edgeShift (vtx (k * L) u) y := rfl
    refine ⟨?_, ?_⟩
    · change edgeShift (siteShift L d o ō) y ∈ layerBand L (rowCut L r ō i)
        (rowCut L r ō i + rowLayers L r i)
      rw [h0, yMain_rowCut_site_shift L r o ō i, layerBand, mem_ofPred_eq, hly.1, hly.2]
      exact ⟨hy.1.1, add_le_add_left hy.1.2.1 _, by
        rw [add_right_comm]
        exact add_lt_add_left hy.1.2.2 _⟩
    · change |relHeight t (siteVertex L d ō) (edgeMidpoint (edgeShift (siteShift L d o ō) y))| < _
      rw [(yMain_site_midpoint_shift L d o ō t y).2]
      exact yMain_channel_height_lt μ t r Dc D L d o i hW hD hy

/-- The selected row boxes enclose all changes that an assignment can read, even after a refill. -/
theorem yMain_assignment_confined (L d : ℕ) (hL : 0 < L) (o ō : Site)
    (S H : Set RCoord) (B : Fin 4 → Bool → Set (Vertex 1)) (e f : Bool)
    (z z' ζ : PairSample)
    (hside : ∀ i g x, x ∈ edgesWithin L (B i g) →
      ((WeightKind.primary, x) ∈ S ↔ yMainInner i = true))
    (hchange : ∀ g x, (∀ i, x ∉ edgesWithin L (B i g)) →
      z' (yMainAligned (siteShift L d o ō) g (WeightKind.primary, x)) =
        z (yMainAligned (siteShift L d o ō) g (WeightKind.primary, x)))
    (x : Edge 1)
    (hx : ∀ i, x ∉ edgesWithin L
      (yMainSiteBox (siteShift L d o ō) e (B i (if yMainInner i then f else e)))) :
    primaryField (assignment S (siteShift L d o ō) e f
      (completion H (siteShift L d o ō) z' ζ)) x =
    primaryField (assignment S (siteShift L d o ō) e f
      (completion H (siteShift L d o ō) z ζ)) x := by
  let a := siteShift L d o ō
  obtain ⟨y, hy⟩ : ∃ y : Edge 1, (yMainAligned a e (WeightKind.primary, y)).2.2 = x := by
    cases e
    · exact ⟨x, rfl⟩
    · exact (edgeShift a).surjective x
  subst x
  let c : RCoord := (WeightKind.primary, y)
  have hc : (yMainAligned a e c).2.1 = WeightKind.primary := by cases e <;> rfl
  change assignment S a e f (completion H a z' ζ)
      (WeightKind.primary, (yMainAligned a e c).2.2) =
    assignment S a e f (completion H a z ζ) (WeightKind.primary, (yMainAligned a e c).2.2)
  rw [← hc, Prod.mk.eta, yMain_assignment_aligned, yMain_assignment_aligned]
  have hno (i : Fin 4) : y ∉ edgesWithin L (B i (if yMainInner i then f else e)) := by
    intro hy
    apply hx i
    cases e
    · exact hy
    · exact (yMain_edgesWithin_shift hL ((ō.1 : ℤ) - o.1) ((ō.2 - o.2) * d) _ y).mpr hy
  by_cases hh : c ∈ H
  · have hfixed (b : Bool) (w : PairSample) :
        completion H a w ζ (yMainAligned a b c) = ζ (yMainAligned a b c) :=
      refill_apply_of_mem _ _ ((yMain_aligned_mem_pairRegion H a b c).mpr hh)
    split <;> rw [hfixed, hfixed]
  · have hfixed (b : Bool) (w : PairSample) :
        completion H a w ζ (yMainAligned a b c) = w (yMainAligned a b c) :=
      yMain_completion_aligned a b hh w ζ
    by_cases hs : c ∈ S
    · rw [dite_eq_left hs, dite_eq_left hs, hfixed, hfixed]
      apply hchange f y
      intro i hy
      have hi := (hside i f y hy).mp hs
      exact hno i (by simpa only [hi, ite_true] using hy)
    · rw [dite_eq_right hs, dite_eq_right hs, hfixed, hfixed]
      apply hchange e y
      intro i hy
      have hi : yMainInner i ≠ true := fun hi => hs ((hside i e y hy).mpr hi)
      exact hno i (by rwa [ite_eq_right hi])

end FPPCurvature
