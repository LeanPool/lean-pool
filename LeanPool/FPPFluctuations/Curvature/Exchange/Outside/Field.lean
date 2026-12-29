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
import Mathlib.Tactic.FinCases

/-! Agreement of the outside pieces with the original field in the exchange construction. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Outside the swap and refill regions, the assignment uses the original sample's weights. -/
theorem outside_assignment_primary_eq {S H : Set RCoord} {a : Vertex 1}
    (hHS : H ⊆ S) (e f : Bool) (z ζ : PairSample) (x : Edge 1)
    (hx : (e, (WeightKind.primary, x)) ∉ pairRegion S a) :
    primaryField (assignment S a e f (completion H a z ζ)) x = primaryField (sampleOf e z) x := by
  have hh : (e, (WeightKind.primary, x)) ∉ pairRegion H a := by
    rintro (⟨he, h⟩ | ⟨he, h⟩)
    · exact hx (Or.inl ⟨he, hHS h⟩)
    · exact hx (Or.inr ⟨he, hHS h⟩)
  change (if e = f then completion H a z ζ else regionSwap S a (completion H a z ζ))
    (e, (WeightKind.primary, x)) = z (e, (WeightKind.primary, x))
  split
  · exact refill_apply_of_notMem _ _ hh
  · rw [regionSwap_apply_of_notMem _ hx]
    exact refill_apply_of_notMem _ _ hh

/-- The midpoint of a layer edge lies between the layer's faces. -/
theorem outside_layer_midpoint_bounds {L : ℕ} (hL : 1 ≤ L) (i : ℤ)
    (x : Edge 1) (hx : InLayer L i x) :
    ((i * L : ℤ) : ℝ) ≤ (edgeMidpoint x).1 ∧
      (edgeMidpoint x).1 ≤ (((i + 1) * L : ℤ) : ℝ) := by
  have hs := (inLayer_iff_mem_stripEdgeSet hL i x).mp hx
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    have hu := hs.1 u (Sym2.mem_mk_left _ _)
    have hv := hs.1 v (Sym2.mem_mk_right _ _)
    change _ ≤ (↑(u.1 + v.1 : ℤ) : ℝ) / 2 ∧
      (↑(u.1 + v.1 : ℤ) : ℝ) / 2 ≤ _
    have hu₁ : (((i * L : ℤ)) : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hu.1
    have hu₂ : (u.1 : ℝ) ≤ (((i + 1) * L : ℤ) : ℝ) := by exact_mod_cast hu.2
    have hv₁ : (((i * L : ℤ)) : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hv.1
    have hv₂ : (v.1 : ℝ) ≤ (((i + 1) * L : ℤ) : ℝ) := by exact_mod_cast hv.2
    rw [Int.cast_add]
    exact ⟨by linarith only [hu₁, hv₁], by linarith only [hu₂, hv₂]⟩

private theorem outside_pairwise_darts {α : Type*} {f : α → ℤ} {p q : List α}
    (h : ((p ++ q).map f).Pairwise (· ≤ ·)) {x y : α} (hx : x ∈ p) (hy : y ∈ q) :
    f x ≤ f y := by
  rw [List.map_append, List.pairwise_append] at h
  exact h.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)

/-- Before a dart in layer `j`, all darts of a layered walk are in layers at most `j`. -/
theorem outside_take_layer_le {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {a : ℕ} {d : (latticeGraph 1).Dart} (hd : d ∈ (p.drop a).darts)
    {x : (latticeGraph 1).Dart} (hx : x ∈ (p.take a).darts) :
    layerOf L ⟨x.edge, x.edge_mem⟩ ≤ layerOf L ⟨d.edge, d.edge_mem⟩ := by
  have h := hp.2
  rw [← Walk.append_take_drop_eq p a, Walk.darts_append] at h
  exact outside_pairwise_darts h hx hd

/-- After a dart in layer `j`, all darts of a layered walk are in layers at least `j`. -/
theorem outside_le_layer_drop {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {b : ℕ} {d : (latticeGraph 1).Dart} (hd : d ∈ (p.take b).darts)
    {x : (latticeGraph 1).Dart} (hx : x ∈ (p.drop b).darts) :
    layerOf L ⟨d.edge, d.edge_mem⟩ ≤ layerOf L ⟨x.edge, x.edge_mem⟩ :=
  outside_take_layer_le hp hx hd

private theorem outside_shift_midpoint_time (a b : ℤ) (x : Edge 1) :
    (edgeMidpoint (edgeShift (vtx a b) x)).1 = (edgeMidpoint x).1 + (a : ℝ) := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    change ((↑(u.1 + a + (v.1 + a) : ℤ) : ℝ) / 2) =
      (↑(u.1 + v.1 : ℤ) : ℝ) / 2 + a
    push_cast
    ring

private theorem outside_not_mem_pairRegion {L d : ℕ} (o ō : Site) (e : Bool)
    (t r W D : ℝ) (x : Edge 1)
    (hx : r < |(edgeMidpoint x).1 - ((siteVertex L d (pairSite o ō e)).1 : ℝ)|) :
    (e, (WeightKind.primary, x)) ∉
      pairRegion (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō) := by
  cases e with
  | false =>
    simp only [pairSite, Bool.false_eq_true, false_and, or_false, pairRegion, mem_ofPred_eq,
      true_and, ite_false] at hx ⊢
    exact fun h => hx.not_ge (by simpa only [one_mul] using h.1)
  | true =>
    obtain ⟨c, hc⟩ := (coordShift (siteShift L d o ō)).surjective (WeightKind.primary, x)
    have hex : x = edgeShift (siteShift L d o ō) c.2 := (congrArg Prod.snd hc).symm
    simp only [pairSite, Bool.true_eq_false, false_and, false_or, pairRegion, mem_ofPred_eq,
      true_and, ite_true] at hx ⊢
    rw [← hc, Equiv.symm_apply_apply]
    intro h
    apply hx.not_ge
    rw [hex, siteShift, outside_shift_midpoint_time]
    have htime : (edgeMidpoint c.2).1 + ↑(((ō.1 : ℤ) - o.1) * L : ℤ) -
        ↑(siteVertex L d ō).1 = (edgeMidpoint c.2).1 - ↑(siteVertex L d o).1 := by
      simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring
    rw [htime]
    simpa only [one_mul] using h.1

/-- A dart outside the central time slab that cannot visit a change box has its original weight. -/
theorem outside_weight_eq_of_no_box {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) (hh : h ≤ 1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (x : (latticeGraph 1).Dart) (hx : x ∈ p.darts)
    (hfar : (r : ℝ) < |(edgeMidpoint ⟨x.edge, x.edge_mem⟩).1 -
      ((siteVertex (k ^ 19) (respShift μ k t) (pairSite o ō e)).1 : ℝ)|)
    (hno : ∀ i : Fin 4, VisitsBox (k ^ 19) (box i) p →
      (⟨x.edge, x.edge_mem⟩ : Edge 1) ∉ layerBand (k ^ 19) (rowCut (k ^ 19) r (pairSite o ō e) i)
        (rowCut (k ^ 19) r (pairSite o ō e) i + rowLayers (k ^ 19) r i)) :
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    let v₀ := siteVertex (k ^ 19) (respShift μ k t) o
    let C := scaledBox t r (scaleW μ r t) 1 D v₀
    let H := scaledBox t r (scaleW μ r t) h D v₀
    primaryField (assignment C a e f (completion H a z' ζ)) ⟨x.edge, x.edge_mem⟩ =
      primaryField (sampleOf e z) ⟨x.edge, x.edge_mem⟩ := by
  dsimp only
  let a := siteShift (k ^ 19) (respShift μ k t) o ō
  let v₀ := siteVertex (k ^ 19) (respShift μ k t) o
  let C := scaledBox t r (scaleW μ r t) 1 D v₀
  let H := scaledBox t r (scaleW μ r t) h D v₀
  have heq : primaryField (assignment C a e f (completion H a z' ζ)) ⟨x.edge, x.edge_mem⟩ =
      primaryField (assignment C a e f (completion H a z ζ)) ⟨x.edge, x.edge_mem⟩ := by
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨i, hv, hl⟩ := MatchFrame.exists_visitsBox_of_ne μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl
      D₁ D₀ D
      ξ ξ' b h S Hs εv box r o ō πw z z' ζ e f hF p x hx hne
    exact hno i hv hl
  refine heq.trans (outside_assignment_primary_eq ?_ e f z ζ _ ?_)
  · exact scaledBox_subset_scaledBox (mul_le_mul_of_nonneg_right hh (by positivity)) le_rfl
  · exact outside_not_mem_pairRegion o ō e t r _ D _ hfar

private theorem outside_dart_face_bounds {L : ℕ} (hL : 1 ≤ L)
    (x : (latticeGraph 1).Dart) (hx : ¬ IsJoiningVertical L ⟨x.edge, x.edge_mem⟩) :
    let i := layerOf L ⟨x.edge, x.edge_mem⟩
    (i * L ≤ x.fst.1 ∧ x.fst.1 ≤ (i + 1) * L) ∧
      (i * L ≤ x.snd.1 ∧ x.snd.1 ≤ (i + 1) * L) := by
  let e : Edge 1 := ⟨x.edge, x.edge_mem⟩
  have he := (inLayer_iff_mem_stripEdgeSet hL (layerOf L e) e).mp ⟨hx, rfl⟩
  exact ⟨he.1 _ (Sym2.mem_mk_left _ _), he.1 _ (Sym2.mem_mk_right _ _)⟩

private theorem outside_dart_mem_take_of_lt {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {a b : ℕ} (ha : a < p.darts.length) (hab : a < b) :
    getElem p.darts a ha ∈ (p.take b).darts := by
  rw [Walk.darts_take]
  have h₀ : a < (p.darts.take b).length := by simp only [List.length_take]; omega
  have he := List.getElem_mem (l := p.darts.take b) h₀
  simpa only [List.getElem_take] using he

/-- A dart before the first row visit has its upper layer face within one layer of the visit. -/
theorem outside_take_upper_face {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    {a : ℕ} (ha : a < p.length) {x : (latticeGraph 1).Dart} (hx : x ∈ (p.take a).darts) :
    (layerOf L ⟨x.edge, x.edge_mem⟩ + 1) * L ≤ (p.getVert a).1 + L := by
  have hda : a < p.darts.length := by simpa only [Walk.length_darts] using ha
  let d := getElem p.darts a hda
  have hd : d ∈ (p.drop a).darts := by
    rw [Walk.darts_drop]
    have h₀ : 0 < (p.darts.drop a).length := by simp only [List.length_drop]; omega
    have he := List.getElem_mem (l := p.darts.drop a) h₀
    simpa only [List.getElem_drop, Nat.add_zero] using he
  have hd' : d ∈ p.darts := List.getElem_mem hda
  have hcol := (outside_dart_face_bounds hL d (hp.1 _ hd').1).1.1
  have hpoint : d.fst = p.getVert a := by
    dsimp only [d]
    rw [Walk.darts_getElem_eq_getVert]
  rw [hpoint] at hcol
  have hmul := mul_le_mul_of_nonneg_right (outside_take_layer_le hp hd hx)
    (Int.natCast_nonneg L)
  rw [add_mul, one_mul]
  omega

/-- A dart after the last row visit has its lower layer face within one layer of the visit. -/
theorem outside_drop_lower_face {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    {b : ℕ} (hb₀ : 0 < b) (hb : b ≤ p.length)
    {x : (latticeGraph 1).Dart} (hx : x ∈ (p.drop b).darts) :
    (p.getVert b).1 - L ≤ layerOf L ⟨x.edge, x.edge_mem⟩ * L := by
  have hdb : b - 1 < p.darts.length := by rw [Walk.length_darts]; omega
  let d := getElem p.darts (b - 1) hdb
  have hd : d ∈ (p.take b).darts := outside_dart_mem_take_of_lt p hdb (by omega)
  have hd' : d ∈ p.darts := List.getElem_mem hdb
  have hcol := (outside_dart_face_bounds hL d (hp.1 _ hd').1).2.2
  have hpoint : d.snd = p.getVert b := by
    dsimp only [d]
    rw [Walk.darts_getElem_eq_getVert]
    change p.getVert (b - 1 + 1) = p.getVert b
    rw [Nat.sub_add_cancel hb₀]
  rw [hpoint, add_mul, one_mul] at hcol
  have hmul := mul_le_mul_of_nonneg_right (outside_le_layer_drop hp hd hx)
    (Int.natCast_nonneg L)
  omega

/-- Each row starts on its exact dyadic cut when the radius is an even number of layers. -/
theorem outside_row_geometry {L : ℕ} (hL : 0 < L) (o : Site) (n : ℕ) (i : Fin 4) :
    rowCut L (2 * (n : ℝ) * L) o i = (o.1 : ℤ) +
      (![(-4 : ℤ), -2, 1, 2] : Fin 4 → ℤ) i * n ∧
    rowLayers L (2 * (n : ℝ) * L) i = (![2, 1, 1, 2] : Fin 4 → ℕ) i * n := by
  have hn : (L : ℝ) ≠ 0 := by positivity
  have h₀ : -(2 * (2 * (n : ℝ) * L)) / L = ((-(4 * (n : ℤ)) : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  have h₁ : -(2 * (n : ℝ) * L) / L = ((-(2 * (n : ℤ)) : ℤ) : ℝ) := by
    push_cast
    field_simp
  have hh : (2 : ℝ)⁻¹ * (2 * (n : ℝ) * L) / L = (n : ℝ) := by field_simp
  have hn₂ : (2 * (n : ℝ) * L) / L = ((2 * n : ℕ) : ℝ) := by
    push_cast
    field_simp
  have hf₀ : ⌊-(4 * (n : ℝ))⌋ = -(4 * (n : ℤ)) := by
    rw [← Int.cast_natCast n, ← Int.cast_ofNat (R := ℝ) 4, ← Int.cast_mul, ← Int.cast_neg,
      Int.floor_intCast]
  have hf₁ : ⌊-(2 * (n : ℝ))⌋ = -(2 * (n : ℤ)) := by
    rw [← Int.cast_natCast n, ← Int.cast_ofNat (R := ℝ) 2, ← Int.cast_mul, ← Int.cast_neg,
      Int.floor_intCast]
  have hf₃ : ⌊2 * (n : ℝ)⌋ = 2 * (n : ℤ) := by
    rw [← Int.cast_natCast n, ← Int.cast_ofNat (R := ℝ) 2, ← Int.cast_mul, Int.floor_intCast]
  have hfn : ⌊2 * (n : ℝ)⌋₊ = 2 * n := by
    exact_mod_cast (Nat.floor_natCast (2 * n) : ⌊((2 * n : ℕ) : ℝ)⌋₊ = 2 * n)
  fin_cases i <;>
    simp [rowCut, scaledCut, rowStart, rowLayers, rowLength, h₀, h₁, hh, hn₂, hf₀, hf₁, hf₃, hfn]

private theorem outside_row_left_bound {L : ℕ} (hL : 0 < L) (o : Site) (n : ℕ)
    (i : Fin 4) (hi : i ≠ 0) :
    (o.1 : ℤ) - 2 * n ≤ rowCut L (2 * (n : ℝ) * L) o i := by
  rw [(outside_row_geometry hL o n i).1]
  fin_cases i <;> simp_all <;> omega

private theorem outside_row_right_bound {L : ℕ} (hL : 0 < L) (o : Site) (n : ℕ)
    (i : Fin 4) (hi : i ≠ 3) :
    rowCut L (2 * (n : ℝ) * L) o i + (rowLayers L (2 * (n : ℝ) * L) i : ℤ) ≤
      (o.1 : ℤ) + 2 * n := by
  rw [(outside_row_geometry hL o n i).1, (outside_row_geometry hL o n i).2]
  fin_cases i <;> simp_all <;> omega

private theorem outside_kernelCost_eq {μ : PtNorm 1} {t : ℝ} {ω ω' : Config 1}
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hω : ∀ x ∈ p.darts, ω ⟨x.edge, x.edge_mem⟩ = ω' ⟨x.edge, x.edge_mem⟩) :
    kernelCost μ t ω p = kernelCost μ t ω' p := by
  unfold kernelCost walkCost
  congr 2
  exact congrArg List.sum (List.map_congr_left hω)

/-- The two pieces outside a frame decomposition use the original primary field. -/
theorem outside_kernelCosts_of_decomposition {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f) (hh : h ≤ 1) (hεv : εv ≤ 1 / 4) (hk : 0 < k)
    (hLr : ((k ^ 19 : ℕ) : ℝ) ≤ (r : ℝ) / 4) {n : ℕ}
    (hrn : (r : ℝ) = 2 * (n : ℝ) * ((k ^ 19 : ℕ) : ℝ))
    {m i : ℕ} {κ : OptionKind} (W : OptionWalk (k ^ 19) (respShift μ k t) m i κ) (l : Fin 2)
    (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    let v₀ := siteVertex (k ^ 19) (respShift μ k t) o
    let ω := primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D v₀) a e f
      (completion (scaledBox t r (scaleW μ r t) h D v₀) a z' ζ))
    IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f ω W l
      a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ →
    kernelCost μ t ω (W.pre.take a₀) =
      kernelCost μ t (primaryField (sampleOf e z)) (W.pre.take a₀) ∧
    kernelCost μ t ω (W.post.drop b₃) =
      kernelCost μ t (primaryField (sampleOf e z)) (W.post.drop b₃) := by
  dsimp only
  intro hd
  let L : ℕ := k ^ 19
  let oe := pairSite o ō e
  change (r : ℝ) = 2 * (n : ℝ) * (L : ℝ) at hrn
  have hL : 0 < L := by dsimp [L]; positivity
  have hL₁ : 1 ≤ L := hL
  have hLp : 0 < (L : ℝ) := by positivity
  have hr : 0 < (r : ℝ) := by linarith only [hLp, hLr]
  unfold IsFrameDecomposition IsRowDecomposition at hd
  obtain ⟨_, _, h0, _, _, h3⟩ := hd
  obtain ⟨ha₀, hb₀, _, _, _, _, hfirst, _, _, ht₀, _, _, _⟩ := h0
  obtain ⟨ha₃, hb₃, _, _, _, _, _, hlast, _, _, ht₃, _, _⟩ := h3
  have hcut₀ : ((rowCut L r oe 0 * L : ℤ) : ℝ) = (oe.1 : ℝ) * L - 2 * r := by
    rw [hrn, (outside_row_geometry hL oe n 0).1]
    simp
    ring
  have hcut₃ : ((rowCut L r oe 3 * L : ℤ) : ℝ) = (oe.1 : ℝ) * L + r := by
    rw [hrn, (outside_row_geometry hL oe n 3).1]
    simp
    ring
  have htpre : ((W.pre.getVert a₀).1 : ℝ) ≤ (oe.1 : ℝ) * L - 2 * r + εv * r := by
    change channelTime L r (rowCut L r oe 0) (W.pre.getVert a₀) ≤ εv at ht₀
    rw [channelTime, div_le_iff₀ hr, Int.cast_sub, hcut₀] at ht₀
    linarith only [ht₀]
  have htpost : (oe.1 : ℝ) * L + 2 * r - εv * r ≤ ((W.post.getVert b₃).1 : ℝ) := by
    change 1 - εv ≤ channelTime L r (rowCut L r oe 3) (W.post.getVert b₃) at ht₃
    rw [channelTime, le_div_iff₀ hr, Int.cast_sub, hcut₃, sub_mul, one_mul] at ht₃
    linarith only [ht₃]
  have herr := mul_le_mul_of_nonneg_right hεv hr.le
  constructor <;> apply outside_kernelCost_eq
  · intro x hx
    have hu := outside_take_upper_face hL₁ W.pre W.pre_layered (ha₀.trans_le hb₀) hx
    have hu' : (((layerOf L ⟨x.edge, x.edge_mem⟩ + 1) * L : ℤ) : ℝ) ≤
        (oe.1 : ℝ) * L - 3 * r / 2 := by
      have hh' : (((layerOf L ⟨x.edge, x.edge_mem⟩ + 1) * L : ℤ) : ℝ) ≤
          ((W.pre.getVert a₀).1 : ℝ) + L := by exact_mod_cast hu
      linarith only [hh', htpre, herr, hLr]
    have hxp : x ∈ W.pre.darts := by
      rw [Walk.darts_take] at hx
      exact List.mem_of_mem_take hx
    have hm := (outside_layer_midpoint_bounds hL₁ _ _ ⟨(W.pre_layered.1 x hxp).1, rfl⟩).2
    refine outside_weight_eq_of_no_box hF hh _ x hx ?_ ?_
    · change (r : ℝ) < |(edgeMidpoint ⟨x.edge, x.edge_mem⟩).1 - ↑(siteVertex L _ oe).1|
      rw [lt_abs]
      right
      simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
      linarith only [hu', hm, hr]
    · intro j hv hxj
      have hj : j ≠ 0 := fun h => hfirst (h ▸ hv)
      have hrow := outside_row_left_bound hL oe n j hj
      rw [← hrn] at hrow
      have hxlo : rowCut L r oe j ≤ layerOf L ⟨x.edge, x.edge_mem⟩ := hxj.2.1
      have hhj := mul_le_mul_of_nonneg_right (hrow.trans hxlo) (Int.natCast_nonneg L)
      have hhR : (((oe.1 : ℤ) - 2 * n) * L : ℤ) ≤
          (layerOf L ⟨x.edge, x.edge_mem⟩ + 1) * L :=
        hhj.trans (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L))
      have hh' := Int.cast_le (R := ℝ) |>.mpr hhR
      push_cast at hh' hu'
      linarith only [hh', hu', hr, hrn]
  · intro x hx
    have hu := outside_drop_lower_face hL₁ W.post W.post_layered (by omega) hb₃ hx
    have hu' : (oe.1 : ℝ) * L + 3 * r / 2 ≤
        ((layerOf L ⟨x.edge, x.edge_mem⟩ * L : ℤ) : ℝ) := by
      have hh' : ((W.post.getVert b₃).1 : ℝ) - L ≤
          ((layerOf L ⟨x.edge, x.edge_mem⟩ * L : ℤ) : ℝ) := by exact_mod_cast hu
      linarith only [hh', htpost, herr, hLr]
    have hxp : x ∈ W.post.darts := by
      rw [Walk.darts_drop] at hx
      exact List.mem_of_mem_drop hx
    have hm := (outside_layer_midpoint_bounds hL₁ _ _ ⟨(W.post_layered.1 x hxp).1, rfl⟩).1
    refine outside_weight_eq_of_no_box hF hh _ x hx ?_ ?_
    · change (r : ℝ) < |(edgeMidpoint ⟨x.edge, x.edge_mem⟩).1 - ↑(siteVertex L _ oe).1|
      rw [lt_abs]
      left
      simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
      linarith only [hu', hm, hr]
    · intro j hv hxj
      have hj : j ≠ 3 := fun h => hlast (h ▸ hv)
      have hrow := outside_row_right_bound hL oe n j hj
      rw [← hrn] at hrow
      have hxhi : layerOf L ⟨x.edge, x.edge_mem⟩ <
          rowCut L r oe j + rowLayers L r j := hxj.2.2
      have hhj := mul_le_mul_of_nonneg_right (hxhi.le.trans hrow) (Int.natCast_nonneg L)
      have hh' := Int.cast_le (R := ℝ) |>.mpr hhj
      push_cast at hh' hu'
      linarith only [hh', hu', hr, hrn]

/-- The layer of the next dart bounds the layers of the retained prefix. -/
theorem outside_prefix_layer {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    {a : ℕ} (ha : a < p.length) :
    ∃ c : ℤ, i ≤ c ∧ c < j ∧ IsLayeredWalk L i (c + 1) (p.take a) ∧
      c * L ≤ (p.getVert a).1 ∧ (p.getVert a).1 ≤ (c + 1) * L := by
  have hda : a < p.darts.length := by simpa only [Walk.length_darts] using ha
  let d := getElem p.darts a hda
  have hd : d ∈ (p.drop a).darts := by
    rw [Walk.darts_drop]
    have h₀ : 0 < (p.darts.drop a).length := by simp only [List.length_drop]; omega
    simpa only [List.getElem_drop, Nat.add_zero] using List.getElem_mem (l := p.darts.drop a) h₀
  obtain ⟨hn, hlo, hhi⟩ := hp.1 d (List.getElem_mem hda)
  have he : d.fst = p.getVert a := by
    dsimp only [d]
    rw [Walk.darts_getElem_eq_getVert]
  refine ⟨layerOf L ⟨d.edge, d.edge_mem⟩, hlo, hhi, ⟨?_, ?_⟩,
    he ▸ (outside_dart_face_bounds hL d hn).1⟩
  · intro x hx
    have hg := outside_take_layer_le hp hd hx
    have hx' : x ∈ p.darts := by rw [Walk.darts_take] at hx; exact List.mem_of_mem_take hx
    exact ⟨(hp.1 _ hx').1, (hp.1 _ hx').2.1, by omega⟩
  · simpa only [Walk.darts_take] using hp.2.sublist ((List.take_sublist a p.darts).map _)

/-- The layer of the previous dart bounds the layers of the retained suffix. -/
theorem outside_suffix_layer {L : ℕ} (hL : 1 ≤ L) {i j : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsLayeredWalk L i j p)
    {b : ℕ} (hb₀ : 0 < b) (hb : b ≤ p.length) :
    ∃ c : ℤ, i ≤ c ∧ c < j ∧ IsLayeredWalk L c j (p.drop b) ∧
      c * L ≤ (p.getVert b).1 ∧ (p.getVert b).1 ≤ (c + 1) * L := by
  have hdb : b - 1 < p.darts.length := by rw [Walk.length_darts]; omega
  let d := getElem p.darts (b - 1) hdb
  have hd : d ∈ (p.take b).darts := outside_dart_mem_take_of_lt p hdb (by omega)
  obtain ⟨hn, hlo, hhi⟩ := hp.1 d (List.getElem_mem hdb)
  have he : d.snd = p.getVert b := by
    dsimp only [d]
    rw [Walk.darts_getElem_eq_getVert]
    change p.getVert (b - 1 + 1) = p.getVert b
    rw [Nat.sub_add_cancel hb₀]
  refine ⟨layerOf L ⟨d.edge, d.edge_mem⟩, hlo, hhi, ⟨?_, ?_⟩,
    he ▸ (outside_dart_face_bounds hL d hn).2⟩
  · intro x hx
    have hg := outside_le_layer_drop hp hd hx
    have hx' : x ∈ p.darts := by rw [Walk.darts_drop] at hx; exact List.mem_of_mem_drop hx
    exact ⟨(hp.1 _ hx').1, hg, (hp.1 _ hx').2.2⟩
  · simpa only [Walk.darts_drop] using hp.2.sublist ((List.drop_sublist b p.darts).map _)

/-- Layered pieces that share one layer can be concatenated when an endpoint splits that layer. -/
theorem outside_append_overlap {L : ℕ} {a b c : ℤ} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hab : a ≤ b) (hbc : b < c)
    (hp : IsLayeredWalk L a (b + 1) p) (hq : IsLayeredWalk L b c q) :
    IsLayeredWalk L a c (p.append q) := by
  constructor
  · intro d hd
    rw [Walk.darts_append, List.mem_append] at hd
    exact hd.elim ((hp.mono le_rfl (by omega)).1 d) ((hq.mono hab le_rfl).1 d)
  · rw [Walk.darts_append, List.map_append, List.pairwise_append]
    refine ⟨hp.2, hq.2, ?_⟩
    intro x hx y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact (Int.lt_add_one_iff.mp (hp.1 d hd).2.2).trans (hq.1 e he).2.1

end FPPCurvature
