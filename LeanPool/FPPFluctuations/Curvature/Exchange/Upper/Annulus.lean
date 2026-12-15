/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Transport
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Windows
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.LayerBands
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Assignment
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import Mathlib.Tactic.Linarith

/-! The two adjusted pieces can be transported through the annular layer bands. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

/-- Entire layers on one side of the hole give an annular piece when its support fits in the
transverse extent of the swap box. -/
theorem upper_annulus_dart (t r W h D : ℝ) (L d : ℕ) (hL : 1 ≤ L) (o ō : Site)
    (f : Bool) {a b : ℤ} {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : IsLayeredWalk L a b p)
    (ha : ((siteVertex L d (pairSite o ō f)).1 : ℝ) - r ≤ ((a * L : ℤ) : ℝ))
    (hb : ((b * L : ℤ) : ℝ) ≤ ((siteVertex L d (pairSite o ō f)).1 : ℝ) + r)
    (hside : ((b * L : ℤ) : ℝ) ≤ ((siteVertex L d (pairSite o ō f)).1 : ℝ) - h * r ∨
      ((siteVertex L d (pairSite o ō f)).1 : ℝ) + h * r ≤ ((a * L : ℤ) : ℝ))
    (hheight : ∀ x ∈ p.support, |lineOffset t 0 (x - siteVertex L d (pairSite o ō f))| ≤ D * W)
    (dart : (latticeGraph 1).Dart) (hd : dart ∈ p.darts) :
    let x : Edge 1 := ⟨dart.edge, dart.edge_mem⟩
    (f, (WeightKind.primary, x)) ∈
        pairRegion (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō) ∧
      (f, (WeightKind.primary, x)) ∉
        pairRegion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) := by
  dsimp only
  let x : Edge 1 := ⟨dart.edge, dart.edge_mem⟩
  let i := layerOf L x
  have hi : a ≤ i ∧ i < b := (hp.1 dart hd).2
  obtain ⟨hm₀, hm₁⟩ := upper_layer_midpoint_strict hL i x ⟨(hp.1 dart hd).1, rfl⟩
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  have ha' : ((a * L : ℤ) : ℝ) ≤ ((i * L : ℤ) : ℝ) := by
    exact_mod_cast mul_le_mul_of_nonneg_right hi.1 hL₀
  have hb' : (((i + 1) * L : ℤ) : ℝ) ≤ ((b * L : ℤ) : ℝ) := by
    exact_mod_cast mul_le_mul_of_nonneg_right (show i + 1 ≤ b by omega) hL₀
  rw [upper_pairRegion_scaledBox_iff, upper_pairRegion_scaledBox_iff]
  constructor
  · refine ⟨?_, ?_⟩
    · rw [one_mul, abs_le]
      exact ⟨by linarith only [ha, ha', hm₀], by linarith only [hb, hb', hm₁]⟩
    · apply upper_midpoint_height_bound
      intro v hv
      apply hheight
      exact Walk.mem_support_of_mem_edges (p := p) (e := dart.edge)
        (by rw [Walk.edges_eq_map_darts]; exact List.mem_map_of_mem hd) hv
  · intro hm
    have hc := abs_le.mp hm.1
    rcases hside with hleft | hright
    · linarith only [hm₁, hb', hleft, hc.1]
    · linarith only [hm₀, ha', hright, hc.2]

/-- Pullback equality on the traversed edges gives the shifted piece exactly its old cost.
The unchanged assignment is used on the aligned annulus, and the change is absent there. -/
theorem upper_annulus_cost_eq (μ : PtNorm 1) (t : ℝ) {L : ℕ} {a b y w : ℤ}
    (k v : ℤ) (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (C H : Set RCoord) (A : Vertex 1) (e f : Bool) (z z' ζ : PairSample)
    (hshift : vtx (k * L) v = (if e then A else 0) - (if f then A else 0))
    (hann : ∀ d ∈ p.darts,
      (f, (WeightKind.primary, (⟨d.edge, d.edge_mem⟩ : Edge 1))) ∈ pairRegion C A ∧
      (f, (WeightKind.primary, (⟨d.edge, d.edge_mem⟩ : Edge 1))) ∉ pairRegion H A)
    (hagree : ∀ d ∈ (upperShiftWalk k v p).darts,
      primaryField (assignment C A e f (completion H A z' ζ)) ⟨d.edge, d.edge_mem⟩ =
        primaryField (assignment C A e f (completion H A z ζ)) ⟨d.edge, d.edge_mem⟩) :
    kernelCost μ t (primaryField (assignment C A e f (completion H A z' ζ))) (upperShiftWalk k v p)
    =
      kernelCost μ t (primaryField (sampleOf f z)) p := by
  rw [upper_kernelCost_congr _ hagree, upper_kernelCost_shiftWalk, hshift]
  apply upper_kernelCost_congr
  intro d hd
  let x : Edge 1 := ⟨d.edge, d.edge_mem⟩
  exact upper_assignment_inside_translate A e f z ζ (WeightKind.primary, x)
    (hann d hd).1 (hann d hd).2

/-- Translate an adjusted piece into the assignment. Its transverse confinement places it in
the swap box, and the layer bounds put it outside both the hole and the four change bands. -/
theorem upper_annulus_piece (μ : PtNorm 1) (t r h D T₁ : ℝ) (L d s : ℕ) (hL : 1 ≤ L)
    (hr' : 0 < r) (hrs : r = 2 * s * L) (hD : T₁ ≤ D)
    (o ō : Site) (e f : Bool) (z z' ζ : PairSample) (box : Fin 4 → Set (Vertex 1))
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    let os := pairSite o ō
    let W := scaleW μ r t
    let loc := fun g => siteVertex L d (os g)
    let cut := fun g u => scaledCut L r (os g) u
    let A := siteShift L d o ō
    let region := scaledBox t r W 1 D (loc false)
    let hole := scaledBox t r W h D (loc false)
    let completed := assignment region A e f (completion hole A z' ζ)
    let kShift : ℤ := (os e).1 - (os f).1
    let yShift : ℤ := ((os e).2 - (os f).2) * d
    let uF := fun i : ℤ => (((i - (os f).1 : ℤ) : ℝ) * L) / r
    (∀ i : Fin 4, ∀ x ∈ edgesWithin L (box i),
      x ∈ layerBand L (rowCut L r (os e) i) (rowCut L r (os e) i + rowLayers L r i)) →
    (∀ x : Edge 1, (∀ i, x ∉ edgesWithin L (box i)) →
      primaryField completed x = primaryField (assignment region A e f (completion hole A z ζ)) x) →
    ∀ {a b y w : ℤ} (l : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w)),
      IsLayeredWalk L a b l → cut f (-1 / 2) ≤ a → b ≤ cut f (1 / 2) →
      -1 ≤ uF a → uF b ≤ 1 → (uF b ≤ -h ∨ h ≤ uF a) →
      (∀ x ∈ l.support, |scaledY μ t (loc f) r x| ≤ T₁) →
      ∃ l' : (latticeGraph 1).Walk (cutSite L (a + kShift) (y + yShift))
          (cutSite L (b + kShift) (w + yShift)),
        IsLayeredWalk L (a + kShift) (b + kShift) l' ∧
        reducedCost μ t (deriv (slopeCost μ) t) (primaryField completed) l' =
          reducedCost μ t (deriv (slopeCost μ) t) (primaryField (sampleOf f z)) l := by
  dsimp only
  intro hSup hConf a b y w l hl ha hb hTimeL hTimeR hside hHeight
  let os := pairSite o ō
  let W := scaleW μ r t
  let loc := fun g => siteVertex L d (os g)
  let cut := fun g u => scaledCut L r (os g) u
  let A := siteShift L d o ō
  let region := scaledBox t r W 1 D (loc false)
  let hole := scaledBox t r W h D (loc false)
  let completed := assignment region A e f (completion hole A z' ζ)
  let kShift : ℤ := (os e).1 - (os f).1
  let yShift : ℤ := ((os e).2 - (os f).2) * d
  let original := fun g => primaryField (sampleOf g z)
  have hW : 0 < W := scaleW_pos μ hr' t
  have hLR : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hShift : vtx (kShift * L) yShift = (if e then A else 0) - (if f then A else 0) :=
    upper_siteShift_between L d o ō e f
  have hcutShift (v : ℝ) : cut f v + kShift = cut e v :=
    upper_scaledCut_translate L r (os f) (os e) v
  have hPhys (g : Bool) (x : ℤ) :
      ((x * L : ℤ) : ℝ) = ((loc g).1 : ℝ) + (((x - (os g).1 : ℤ) : ℝ) * L / r) * r := by
    rw [div_mul_cancel₀ _ hr'.ne']
    simp only [loc, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ring
  let l' := upperShiftWalk kShift yShift l
  have hl' : IsLayeredWalk L (a + kShift) (b + kShift) l' :=
    (upper_shiftWalk_layered hL kShift yShift l).mpr hl
  have h₁ : cut e (-1 / 2) ≤ a + kShift := by
    rw [← hcutShift]
    exact add_le_add_left (show cut f (-1 / 2) ≤ a from ha) _
  have h₂ : b + kShift ≤ cut e (1 / 2) := by
    rw [← hcutShift]
    exact add_le_add_left (show b ≤ cut f (1 / 2) from hb) _
  have htimeA : ((loc f).1 : ℝ) - r ≤ ((a * L : ℤ) : ℝ) := by
    rw [hPhys f a]
    have hp := mul_le_mul_of_nonneg_right hTimeL hr'.le
    linarith only [hp]
  have htimeB : ((b * L : ℤ) : ℝ) ≤ ((loc f).1 : ℝ) + r := by
    rw [hPhys f b]
    have hp := mul_le_mul_of_nonneg_right hTimeR hr'.le
    linarith only [hp]
  have htimeSide : ((b * L : ℤ) : ℝ) ≤ ((loc f).1 : ℝ) - h * r ∨
      ((loc f).1 : ℝ) + h * r ≤ ((a * L : ℤ) : ℝ) := by
    rcases hside with hs | hs
    · left
      rw [hPhys f b]
      have := mul_le_mul_of_nonneg_right hs hr'.le
      linarith only [this]
    · right
      rw [hPhys f a]
      have := mul_le_mul_of_nonneg_right hs hr'.le
      linarith only [this]
  have hHeight' (x : Vertex 1) (hx : x ∈ l.support) :
      |lineOffset t 0 (x - loc f)| ≤ D * W := by
    have hh := hHeight x hx
    rw [scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hD]) hW.le)
  have hAnn := upper_annulus_dart t r W h D L d hL o ō f l hl htimeA htimeB htimeSide hHeight'
  have hAgree (x : (latticeGraph 1).Dart) (hx : x ∈ l'.darts) :
      primaryField completed ⟨x.edge, x.edge_mem⟩ =
        primaryField (assignment region A e f (completion hole A z ζ)) ⟨x.edge, x.edge_mem⟩ := by
    apply hConf
    intro i hi
    have hband := hSup i _ hi
    exact upper_middle_not_rowBand s (os e) hLR.ne' hrs _ (h₁.trans (hl'.1 x hx).2.1)
      ((hl'.1 x hx).2.2.trans_le h₂) i hband
  refine ⟨l', hl', ?_⟩
  rw [← sep_kernelCost_eq_reducedCost μ t _ l' htangent, ← sep_kernelCost_eq_reducedCost μ t _ l
  htangent]
  exact upper_annulus_cost_eq μ t kShift yShift l region hole A e f z z' ζ hShift hAnn hAgree

end FPPCurvature
