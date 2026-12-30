/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YFrame.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Agreement of the comparison fields along darts between box visits (pl:4815–4821). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- An eligible layer edge has midpoint strictly between the two faces, since the vertical edges
on the faces are absent. -/
theorem hit_layer_midpoint_strict {L : ℕ} (hL : 1 ≤ L) (i : ℤ)
    (x : Edge 1) (hx : InLayer L i x) :
    ((i * L : ℤ) : ℝ) < (edgeMidpoint x).1 ∧ (edgeMidpoint x).1 < (((i + 1) * L : ℤ) : ℝ) := by
  have hs := (inLayer_iff_mem_stripEdgeSet hL i x).mp hx
  obtain ⟨x, hxEdge⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    have hu := hs.1 u (Sym2.mem_mk_left _ _)
    have hv := hs.1 v (Sym2.mem_mk_right _ _)
    change _ < ((↑(u.1 + v.1 : ℤ) : ℝ) / 2) ∧ ((↑(u.1 + v.1 : ℤ) : ℝ) / 2) < _
    rw [Int.cast_add]
    have hne (j : ℤ) : ¬ (u.1 = j * L ∧ v.1 = j * L) := by
      rintro ⟨h₁, h₂⟩
      apply hx.1
      change u.1 = v.1 ∧ (L : ℤ) ∣ min u.1 v.1
      rw [h₁, h₂, min_self]
      exact ⟨rfl, dvd_mul_left _ _⟩
    have hlo : (i * L : ℤ) + (i * L : ℤ) < u.1 + v.1 := by
      have hh := hne i
      omega
    have hhi : u.1 + v.1 < ((i + 1) * L : ℤ) + ((i + 1) * L : ℤ) := by
      have hh := hne (i + 1)
      omega
    constructor
    · exact (lt_div_iff₀ (by norm_num)).2 (by exact_mod_cast (by omega : (i * L : ℤ) * 2 < u.1 +
    v.1))
    · exact (div_lt_iff₀ (by norm_num)).2 (by exact_mod_cast
        (by omega : u.1 + v.1 < ((i + 1) * L : ℤ) * 2))

/-- The midpoint of a shifted edge is the shifted midpoint. -/
theorem hit_shift_midpoint (a : Vertex 1) (x : Edge 1) :
    edgeMidpoint (edgeShift a x) = ((edgeMidpoint x).1 + (a.1 : ℝ), (edgeMidpoint x).2 + (a.2 0 :
    ℝ)) := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    apply Prod.ext
    · change ((↑(u.1 + a.1 + (v.1 + a.1) : ℤ) : ℝ) / 2) = (↑(u.1 + v.1 : ℤ) : ℝ) / 2 + a.1
      push_cast
      ring
    · change ((↑(u.2 0 + a.2 0 + (v.2 0 + a.2 0) : ℤ) : ℝ) / 2) =
        (↑(u.2 0 + v.2 0 : ℤ) : ℝ) / 2 + a.2 0
      push_cast
      ring

/-- The box of a site in either sample is exactly the corresponding slice of the pair region. -/
theorem hit_pairRegion_scaledBox_iff (L d : ℕ) (o ō : Site) (t r W h D : ℝ)
    (e : Bool) (x : RCoord) :
    (e, x) ∈ pairRegion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) ↔
      x ∈ scaledBox t r W h D (siteVertex L d (pairSite o ō e)) := by
  cases e with
  | false => simp [pairRegion, pairSite]
  | true =>
    obtain ⟨c, rfl⟩ := (coordShift (siteShift L d o ō)).surjective x
    have htime : (edgeMidpoint (edgeShift (siteShift L d o ō) c.2)).1 -
        ((siteVertex L d ō).1 : ℝ) = (edgeMidpoint c.2).1 - ((siteVertex L d o).1 : ℝ) := by
      rw [hit_shift_midpoint]
      simp only [siteShift, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring
    have hheight : relHeight t (siteVertex L d ō) (edgeMidpoint (edgeShift (siteShift L d o ō) c.2))
    =
        relHeight t (siteVertex L d o) (edgeMidpoint c.2) := by
      rw [relHeight, relHeight, htime]
      congr 1
      rw [hit_shift_midpoint]
      simp only [siteShift, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring
    simp only [pairRegion, Set.mem_ofPred_eq, Bool.true_eq_false, false_and,
      false_or, true_and, Equiv.symm_apply_apply, pairSite]
    change _ ↔ |(edgeMidpoint (edgeShift (siteShift L d o ō) c.2)).1 -
      (siteVertex L d ō).1| ≤ h * r ∧
      |relHeight t (siteVertex L d ō) (edgeMidpoint (edgeShift (siteShift L d o ō) c.2))| ≤ D * W
    rw [htime, hheight]
    rfl

/-- A coordinate outside the swap and refill stays in the indicated original sample. -/
theorem hit_assignment_outside_swap {C H : Set RCoord} {a : Vertex 1}
    (hHC : H ⊆ C) (e f : Bool) (z ζ : PairSample) (c : RCoord)
    (hc : (e, c) ∉ pairRegion C a) :
    assignment C a e f (completion H a z ζ) c = sampleOf e z c := by
  have hh : (e, c) ∉ pairRegion H a := by
    rintro (⟨he, h⟩ | ⟨he, h⟩)
    · exact hc (Or.inl ⟨he, hHC h⟩)
    · exact hc (Or.inr ⟨he, hHC h⟩)
  change (if e = f then completion H a z ζ else regionSwap C a (completion H a z ζ)) (e, c) =
    z (e, c)
  split
  · exact refill_apply_of_notMem _ _ hh
  · rw [regionSwap_apply_of_notMem _ hc]
    exact refill_apply_of_notMem _ _ hh

/-- Completion leaves the original assignment weights outside the hole. This applies to every
coordinate kind, including coordinates used by the option modification. -/
theorem hit_assignment_completion_outside {H C : Set RCoord} (hHC : H ⊆ C)
    (a : Vertex 1) (e f : Bool) (z ζ : PairSample) (c : RCoord) (hc : (e, c) ∉ pairRegion H a) :
    assignment C a e f (completion H a z ζ) c = assignment C a e f z c := by
  change (if e = f then completion H a z ζ else regionSwap C a (completion H a z ζ)) (e, c) =
    (if e = f then z else regionSwap C a z) (e, c)
  split
  · exact refill_apply_of_notMem _ _ hc
  · rw [regionSwap_completion hHC]
    exact refill_apply_of_notMem _ _ hc

/-- Completion assigns the same weights inside the hole for either underlying pair. -/
theorem hit_assignment_completion_inside {H C : Set RCoord} (hHC : H ⊆ C)
    (a : Vertex 1) (e f : Bool) (z z' ζ : PairSample) (c : RCoord) (hc : (e, c) ∈ pairRegion H a) :
    assignment C a e f (completion H a z' ζ) c = assignment C a e f (completion H a z ζ) c := by
  change (if e = f then completion H a z' ζ else regionSwap C a (completion H a z' ζ)) (e, c) =
    (if e = f then completion H a z ζ else regionSwap C a (completion H a z ζ)) (e, c)
  split
  · simp only [completion, refill_apply_of_mem _ _ hc]
  · rw [regionSwap_completion hHC, regionSwap_completion hHC]
    simp only [completion, refill_apply_of_mem _ _ hc]

/-- On any walk avoiding every box the changed completed assignment has the same primary
weights as the unchanged completed assignment. -/
theorem hit_primary_eq_of_no_box {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hno : ∀ i, ¬ VisitsBox (k ^ 19) (box i) p)
    (dart : (latticeGraph 1).Dart) (hd : dart ∈ p.darts) :
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    let x := siteVertex (k ^ 19) (respShift μ k t) o
    let C := scaledBox t r (scaleW μ r t) 1 D x
    let H := scaledBox t r (scaleW μ r t) h D x
    primaryField (assignment C a e f (completion H a z' ζ)) ⟨dart.edge, dart.edge_mem⟩ =
      primaryField (assignment C a e f (completion H a z ζ)) ⟨dart.edge, dart.edge_mem⟩ := by
  dsimp only
  by_contra hn
  obtain ⟨i, hv, _⟩ := hF.exists_visitsBox_of_ne μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D
    ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f p dart hd hn
  exact hno i hv

/-- A layer wholly outside the completed time band reads the old assignment on all of its
coordinates. Strict midpoint bounds handle the interface layers at both cuts. -/
theorem hit_assignment_eq_off_hole_layers (t r W h D : ℝ) (L d : ℕ) (o ō : Site)
    (e f : Bool) (z ζ : PairSample) (hL : 1 ≤ L) (hr : 0 ≤ r) (hh : h ≤ 1) {s : ℤ}
    (hs : h * r = (s : ℝ) * L) (c : RCoord)
    (he : ¬ IsJoiningVertical L c.2)
    (hband : ¬ ((pairSite o ō e).1 - s ≤ layerOf L c.2 ∧ layerOf L c.2 < (pairSite o ō e).1 + s)) :
    let a := siteShift L d o ō
    let x := siteVertex L d o
    let C := scaledBox t r W 1 D x
    let H := scaledBox t r W h D x
    assignment C a e f (completion H a z ζ) c = assignment C a e f z c := by
  dsimp only
  apply hit_assignment_completion_outside (scaledBox_subset_scaledBox
    (mul_le_mul_of_nonneg_right hh hr) le_rfl)
  rw [hit_pairRegion_scaledBox_iff]
  intro hx
  let i := layerOf L c.2
  let oe := pairSite o ō e
  have hm := hit_layer_midpoint_strict hL i c.2 ⟨he, rfl⟩
  have ht := abs_le.mp hx.1
  change - (h * r) ≤ (edgeMidpoint c.2).1 - ((siteVertex L d oe).1 : ℝ) ∧
    (edgeMidpoint c.2).1 - ((siteVertex L d oe).1 : ℝ) ≤ h * r at ht
  change ¬ ((oe.1 : ℤ) - s ≤ i ∧ i < (oe.1 : ℤ) + s) at hband
  simp only [hs, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast] at ht
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one] at hm
  have hL₀ : (0 : ℝ) ≤ L := by positivity
  apply hband
  constructor
  · by_contra! h
    have h' : (i : ℝ) + 1 ≤ (oe.1 : ℝ) - s := by
      exact_mod_cast (show i + 1 ≤ (oe.1 : ℤ) - s by omega)
    have h' := mul_le_mul_of_nonneg_right h' hL₀
    linarith only [h', hm.2, ht.1]
  · by_contra! h
    have h' : (oe.1 : ℝ) + s ≤ (i : ℝ) := by exact_mod_cast h
    have h' := mul_le_mul_of_nonneg_right h' hL₀
    linarith only [h', hm.1, ht.2]

end FPPCurvature
