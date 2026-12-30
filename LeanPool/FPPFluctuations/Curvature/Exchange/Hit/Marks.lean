/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Fields
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.OptionCosts
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Midpoint changes give marked vertices on each side of a participating dart (pl:4815). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem hit_face_of_midpoint {L : ℕ} (hL : 1 ≤ L) {x : Edge 1} {a b : ℤ}
    (he : ¬ IsJoiningVertical L x)
    (ha : ((a * L : ℤ) : ℝ) ≤ (edgeMidpoint x).1)
    (hb : (edgeMidpoint x).1 ≤ ((b * L : ℤ) : ℝ)) :
    a ≤ layerOf L x ∧ layerOf L x < b := by
  let i := layerOf L x
  have hm := hit_layer_midpoint_strict hL i x ⟨he, rfl⟩
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  constructor
  · by_contra! h
    have hh : (((i + 1) * L : ℤ) : ℝ) ≤ ((a * L : ℤ) : ℝ) := by
      exact_mod_cast mul_le_mul_of_nonneg_right (show i + 1 ≤ a by omega) hL₀
    exact (not_lt_of_ge (hh.trans ha)) hm.2
  · by_contra! h
    have hh : ((b * L : ℤ) : ℝ) ≤ ((i * L : ℤ) : ℝ) := by
      exact_mod_cast mul_le_mul_of_nonneg_right h hL₀
    exact (not_lt_of_ge (hb.trans hh)) hm.1

private theorem hit_relHeight_endpoint (t : ℝ) (o : Vertex 1) (u v : Vertex 1)
    (hadj : (latticeGraph 1).Adj u v) (ht : |t| ≤ 1) :
    |lineOffset t 0 (u - o) - relHeight t o
      (((u.1 + v.1 : ℤ) : ℝ) / 2, ((u.2 0 + v.2 0 : ℤ) : ℝ) / 2)| ≤ 1 / 2 := by
  have h : |(u.1 : ℝ) - v.1| + |(u.2 0 : ℝ) - v.2 0| = 1 := by
    exact_mod_cast (FPPLattice.latticeGraph_adj_iff u v).mp hadj
  have he : lineOffset t 0 (u - o) - relHeight t o
      (((u.1 + v.1 : ℤ) : ℝ) / 2, ((u.2 0 + v.2 0 : ℤ) : ℝ) / 2) =
      (((u.2 0 : ℝ) - v.2 0) - t * ((u.1 : ℝ) - v.1)) / 2 := by
    simp only [lineOffset, relHeight, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
      Int.cast_add, sub_zero]
    ring
  rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ |(u.2 0 : ℝ) - v.2 0| + |t * ((u.1 : ℝ) - v.1)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((u.2 0 : ℝ) - v.2 0) (-(t * ((u.1 : ℝ) - v.1)))
    _ ≤ 1 := by
      rw [abs_mul]
      have h' := mul_le_mul_of_nonneg_right ht (abs_nonneg ((u.1 : ℝ) - v.1))
      linarith only [h, h']

private theorem hit_midpoint_height_difference (t : ℝ) (o : Vertex 1) (ht : |t| ≤ 1)
    (x : Edge 1) (v : Vertex 1) (hv : v ∈ (x : Sym2 (Vertex 1))) :
    |lineOffset t 0 (v - o) - relHeight t o (edgeMidpoint x)| ≤ 1 / 2 := by
  obtain ⟨pair, hp⟩ := x
  induction pair using Sym2.ind with
  | mk u w =>
    have hadj : (latticeGraph 1).Adj u w := hp
    rcases Sym2.mem_iff.mp hv with h | h
    · subst v
      exact hit_relHeight_endpoint t o u w hadj ht
    · subst v
      change |lineOffset t 0 (w - o) - relHeight t o
        (((u.1 + w.1 : ℤ) : ℝ) / 2, ((u.2 0 + w.2 0 : ℤ) : ℝ) / 2)| ≤ 1 / 2
      rw [add_comm u.1 w.1, add_comm (u.2 0) (w.2 0)]
      exact hit_relHeight_endpoint t o w u hadj.symm ht

/-- For an edge in a whole central layer, both endpoints satisfy the site's central time bound.
Its midpoint height bounds the two vertex heights with a single-step allowance. -/
theorem hit_central_vertices_of_midpoint (μ : PtNorm 1) (t r D : ℝ) (L d : ℕ) (o : Site)
    (s : ℤ) (hr : 0 < r) (hL : 1 ≤ L) (hs : r = (s : ℝ) * L) (ht : |t| ≤ 1)
    (hW : 1 ≤ scaleW μ r t) (x : Edge 1) (he : ¬ IsJoiningVertical L x)
    (hm : |(edgeMidpoint x).1 - ((siteVertex L d o).1 : ℝ)| ≤ r)
    (hy : |relHeight t (siteVertex L d o) (edgeMidpoint x)| ≤ (D + 1) * scaleW μ r t) :
    ∀ v ∈ (x : Sym2 (Vertex 1)),
      |scaledU (siteVertex L d o) r v| ≤ 1 ∧ |scaledY μ t (siteVertex L d o) r v| ≤ D + 2 := by
  let a : ℤ := o.1 - s
  let b : ℤ := o.1 + s
  let i := layerOf L x
  have h₀ : ((a * L : ℤ) : ℝ) = ((siteVertex L d o).1 : ℝ) - r := by
    simp only [a, siteVertex, cutSite, vtx, sub_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    hs]
  have h₁ : ((b * L : ℤ) : ℝ) = ((siteVertex L d o).1 : ℝ) + r := by
    simp only [b, siteVertex, cutSite, vtx, add_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    hs]
  have hi := hit_face_of_midpoint hL he (a := a) (b := b)
    (by rw [h₀]; linarith only [(abs_le.mp hm).1]) (by rw [h₁]; linarith only [(abs_le.mp hm).2])
  intro v hv
  have hvFace := ((inLayer_iff_mem_stripEdgeSet hL i x).mp ⟨he, rfl⟩).1 v hv
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  have hv₀ := (mul_le_mul_of_nonneg_right hi.1 hL₀).trans hvFace.1
  have hv₁ := hvFace.2.trans (mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hi.2) hL₀)
  constructor
  · rw [scaledU, abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul, abs_le, Int.cast_sub]
    have hlo : ((a * L : ℤ) : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hv₀
    have hhi : (v.1 : ℝ) ≤ ((b * L : ℤ) : ℝ) := by exact_mod_cast hv₁
    exact ⟨by linarith only [hlo, h₀], by linarith only [hhi, h₁]⟩
  · have hedge := hit_midpoint_height_difference t (siteVertex L d o) ht x v hv
    have hWp : 0 < scaleW μ r t := by linarith only [hW]
    rw [scaledY, abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
    have hh := abs_add_le
      (lineOffset t 0 (v - siteVertex L d o) - relHeight t (siteVertex L d o) (edgeMidpoint x))
      (relHeight t (siteVertex L d o) (edgeMidpoint x))
    rw [sub_add_cancel] at hh
    calc
      _ ≤ 1 / 2 + (D + 1) * scaleW μ r t := hh.trans (add_le_add hedge hy)
      _ ≤ (D + 2) * scaleW μ r t := by linarith only [hW]

/-- On an ordinary piece with neither box visits nor central marks, all traversed primary
weights are the original sample's weights. -/
theorem hit_primary_eq_of_no_marks {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hr : 0 < (r : ℝ)) (hL : 1 ≤ k ^ 19) (s : ℤ) (hs : (r : ℝ) = (s : ℝ) * (k ^ 19 : ℕ))
    (ht : |t| ≤ 1) (hh : h ≤ 1) (hW : 1 ≤ scaleW μ r t)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hno : ∀ i, ¬ VisitsBox (k ^ 19) (box i) p)
    (hc : ∀ v ∈ p.support, let x := siteVertex (k ^ 19) (respShift μ k t) (pairSite o ō e)
      ¬ (|scaledU x r v| ≤ 1 ∧ |scaledY μ t x r v| ≤ D + 2))
    (dart : (latticeGraph 1).Dart) (hd : dart ∈ p.darts)
    (he : ¬ IsJoiningVertical (k ^ 19) ⟨dart.edge, dart.edge_mem⟩) :
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    let x := siteVertex (k ^ 19) (respShift μ k t) o
    let C := scaledBox t r (scaleW μ r t) 1 D x
    let H := scaledBox t r (scaleW μ r t) h D x
    primaryField (assignment C a e f (completion H a z' ζ)) ⟨dart.edge, dart.edge_mem⟩ =
      primaryField (sampleOf e z) ⟨dart.edge, dart.edge_mem⟩ := by
  dsimp only
  refine (hit_primary_eq_of_no_box hF p hno dart hd).trans
    (hit_assignment_outside_swap (scaledBox_subset_scaledBox
      (mul_le_mul_of_nonneg_right hh hr.le) le_rfl) _ _ _ _ _ ?_)
  rw [hit_pairRegion_scaledBox_iff]
  intro hx
  let oe := pairSite o ō e
  have hv := hit_central_vertices_of_midpoint μ t r D (k ^ 19) (respShift μ k t) oe s hr hL hs ht hW
    (⟨dart.edge, dart.edge_mem⟩ : Edge 1) he (by simpa only [one_mul] using hx.1)
    (hx.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith only [hW])))
    dart.fst (Sym2.mem_mk_left _ _)
  exact hc dart.fst (p.dart_fst_mem_support_of_mem_darts hd) hv

private theorem hit_vertical_shift_inLayer {L : ℕ} {i : ℤ} (d : ℤ) (x : Edge 1) :
    InLayer L i (edgeShift (vtx 0 d) x) ↔ InLayer L i x := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    change (¬ ((u + vtx 0 d).1 = (v + vtx 0 d).1 ∧
        (L : ℤ) ∣ min (u + vtx 0 d).1 (v + vtx 0 d).1) ∧
        min (u + vtx 0 d).1 (v + vtx 0 d).1 / (L : ℤ) = i) ↔
      (¬ (u.1 = v.1 ∧ (L : ℤ) ∣ min u.1 v.1) ∧ min u.1 v.1 / (L : ℤ) = i)
    simp only [Prod.fst_add, vtx, add_zero]

private theorem hit_auxiliary_not_changeRegion (t r W D : ℝ) (o a : Vertex 1)
    (e : Bool) (x : Edge 1) : (e, (WeightKind.auxiliary, x)) ∉
      pairRegion (changeRegion t r W D o) a := by
  let c : RCoord := (WeightKind.auxiliary, x)
  obtain ⟨c', hc'⟩ := (coordShift a).surjective c
  have hc : c'.1 = WeightKind.auxiliary := congrArg Prod.fst hc'
  cases e
  · simp [pairRegion, changeRegion, primarySlab]
  · change (true, c) ∉ _
    rw [← hc']
    simp [pairRegion, changeRegion, primarySlab, hc]

private theorem hit_exact_scaledCut (L : ℕ) {r : ℝ} (o : Site) (u : ℝ) (s : ℤ)
    (hL : (L : ℝ) ≠ 0) (hs : u * r = (s : ℝ) * L) :
    scaledCut L r o u = (o.1 : ℤ) + s := by
  rw [scaledCut, hs, mul_div_cancel_right₀ _ hL, Int.floor_intCast]

private theorem hit_exact_rowLayers (L : ℕ) {r : ℝ} (i : Fin 4) (s : ℕ)
    (hL : (L : ℝ) ≠ 0) (hs : rowLength i * r = (s : ℝ) * L) :
    rowLayers L r i = s := by
  rw [rowLayers, hs, mul_div_cancel_right₀ _ hL, Nat.floor_natCast]

private theorem hit_center_layer_not_rowBand {L : ℕ} {r : ℝ} (s : ℕ) (o : Site)
    (hL : (L : ℝ) ≠ 0) (hr : r = 2 * s * L) (hs : 1 ≤ s) (x : Edge 1) (hx : InLayer L o.1 x)
    (i : Fin 4) :
    x ∉ layerBand L (rowCut L r o i) (rowCut L r o i + rowLayers L r i) := by
  have hstart :
      rowCut L r o i = (o.1 : ℤ) + (![-4 * (s : ℤ), -2 * (s : ℤ), (s : ℤ), 2 * (s : ℤ)] : Fin 4 → ℤ)
      i := by
    unfold rowCut
    apply hit_exact_scaledCut _ _ _ _ hL
    rw [hr]
    fin_cases i <;> norm_num [rowStart] <;> ring
  have hlen : rowLayers L r i = if i = 0 ∨ i = 3 then 2 * s else s := by
    apply hit_exact_rowLayers _ _ _ hL
    fin_cases i <;> norm_num [rowLength, hr] <;> ring
  rintro ⟨_, hlo, hhi⟩
  rw [hstart, hx.2] at hlo hhi
  rw [hlen] at hhi
  fin_cases i <;> norm_num at hlo hhi <;> omega

/-- Neither the edge itself nor its upward translate can read from the swap box if its two
endpoints are unmarked and the displacement is at most one transverse unit. -/
theorem hit_central_reads_outside_swap (μ : PtNorm 1) (t r D : ℝ) (L d : ℕ) (o ō : Site)
    (e : Bool) (s : ℤ) (hr : 0 < r) (hL : 1 ≤ L) (hs : r = (s : ℝ) * L) (ht : |t| ≤ 1)
    (hW : 1 ≤ scaleW μ r t) (hd : (d : ℝ) ≤ scaleW μ r t)
    (x : Edge 1) (he : ¬ IsJoiningVertical L x)
    (hc : ∃ v ∈ (x : Sym2 (Vertex 1)),
      let O := siteVertex L d (pairSite o ō e)
      ¬ (|scaledU O r v| ≤ 1 ∧ |scaledY μ t O r v| ≤ D + 2))
    (f : WeightKind) (δ : ℤ) (hδ : δ = 0 ∨ δ = d) :
    (e, (f, edgeShift (vtx 0 δ) x)) ∉
      pairRegion (scaledBox t r (scaleW μ r t) 1 D (siteVertex L d o)) (siteShift L d o ō) := by
  rw [hit_pairRegion_scaledBox_iff]
  intro hx
  let O := siteVertex L d (pairSite o ō e)
  have ht' := hx.1
  change |(edgeMidpoint (edgeShift (vtx 0 δ) x)).1 - (O.1 : ℝ)| ≤ 1 * r at ht'
  simp only [hit_shift_midpoint, vtx, Int.cast_zero, add_zero, one_mul] at ht'
  have hy := hx.2
  change |relHeight t O (edgeMidpoint (edgeShift (vtx 0 δ) x))| ≤ D * scaleW μ r t at hy
  have heq : relHeight t O (edgeMidpoint (edgeShift (vtx 0 δ) x)) =
      relHeight t O (edgeMidpoint x) + δ := by
    simp only [hit_shift_midpoint, vtx, Int.cast_zero, add_zero, relHeight]
    ring
  rw [heq] at hy
  have hδ' : |(δ : ℝ)| ≤ scaleW μ r t := by
    rcases hδ with rfl | rfl
    · simpa only [Int.cast_zero, abs_zero] using (zero_le_one.trans hW)
    · simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] using hd
  have hym : |relHeight t O (edgeMidpoint x)| ≤ (D + 1) * scaleW μ r t := by
    have hh := abs_sub_le (relHeight t O (edgeMidpoint x) + δ) (0 : ℝ) (δ : ℝ)
    rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at hh
    linarith only [hh, hy, hδ']
  obtain ⟨v, hv, hnot⟩ := hc
  exact hnot (hit_central_vertices_of_midpoint μ t r D L d (pairSite o ō e)
    s hr hL hs ht hW x he ht' hym v hv)

/-- A dart of the modified layer reads its original option weight when neither endpoint is
marked. The translated primary lookup stays in the central layer, which no prescribed row changes.
-/
theorem hit_option_eq_of_no_central_mark {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hr : 0 < (r : ℝ)) (hL : 1 ≤ k ^ 19) (s : ℕ) (hs : 1 ≤ s)
    (hs' : (r : ℝ) = 2 * s * (k ^ 19 : ℕ))
    (ht : |t| ≤ 1) (hh : h ≤ 1) (hW : 1 ≤ scaleW μ r t)
    (hd : (respShift μ k t : ℝ) ≤ scaleW μ r t)
    (κ : OptionKind) (x : Edge 1) (he : InLayer (k ^ 19) (pairSite o ō e).1 x)
    (hc : ∃ v ∈ (x : Sym2 (Vertex 1)), let X := siteVertex (k ^ 19) (respShift μ k t) (pairSite o ō
    e)
      ¬ (|scaledU X r v| ≤ 1 ∧ |scaledY μ t X r v| ≤ D + 2)) :
    let a := siteShift (k ^ 19) (respShift μ k t) o ō
    let X := siteVertex (k ^ 19) (respShift μ k t) o
    let C := scaledBox t r (scaleW μ r t) 1 D X
    let H := scaledBox t r (scaleW μ r t) h D X
    let ω := assignment C a e f (completion H a z' ζ)
    κ.field (k ^ 19) t (respShift μ k t) (pairSite o ō e).1 (primaryField ω) (auxField ω) x =
      κ.field (k ^ 19) t (respShift μ k t) (pairSite o ō e).1
        (primaryField (sampleOf e z)) (auxField (sampleOf e z)) x := by
  dsimp only
  let L := k ^ 19
  let d := respShift μ k t
  let oe := pairSite o ō e
  let A := siteShift L d o ō
  let X := siteVertex L d o
  let C := scaledBox t r (scaleW μ r t) 1 D X
  let H := scaledBox t r (scaleW μ r t) h D X
  let ω := assignment C A e f (completion H A z' ζ)
  let ω₀ := assignment C A e f (completion H A z ζ)
  have hL' : (L : ℝ) ≠ 0 := by
    have hhL : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith only [hhL]
  have hr' : (r : ℝ) = (((2 : ℤ) * s : ℤ) : ℝ) * L := by
    push_cast
    exact hs'
  have hHC : H ⊆ C := scaledBox_subset_scaledBox (mul_le_mul_of_nonneg_right hh hr.le) le_rfl
  change κ.field L t d oe.1 (primaryField ω) (auxField ω) x =
    κ.field L t d oe.1 (primaryField (sampleOf e z)) (auxField (sampleOf e z)) x
  have hread (kind : WeightKind) (δ : ℤ) (hδ : δ = 0 ∨ δ = d) :
      (e, (kind, edgeShift (vtx 0 δ) x)) ∉ pairRegion C A :=
    hit_central_reads_outside_swap μ t r D L d o ō e (2 * s) hr hL hr' ht hW hd x he.1 hc kind δ hδ
  have hzero : (edgeShift (vtx 0 0) x) = x := by
    obtain ⟨x, hx⟩ := x
    induction x using Sym2.ind with
    | mk u v =>
      apply Subtype.ext
      change s(u + vtx 0 0, v + vtx 0 0) = s(u, v)
      have hv : vtx 0 0 = (0 : Vertex 1) := rfl
      rw [hv, add_zero, add_zero]
  have hprimary (x' : Edge 1) (hx' : InLayer L oe.1 x')
      (hc' : (e, (WeightKind.primary, x')) ∉ pairRegion C A) :
      primaryField ω x' = primaryField (sampleOf e z) x' := by
    have hconf : primaryField ω x' = primaryField ω₀ x' := by
      apply hF.2.2.2.2.2.2.2 x'
      intro i hi
      have hband := (hF.2.2.2.2.2.2.1 i x' hi).1
      exact hit_center_layer_not_rowBand s oe hL' hs' hs x' hx' i hband
    exact hconf.trans (hit_assignment_outside_swap hHC e f z ζ _ hc')
  have hp := hprimary x he (by simpa only [hzero] using hread .primary 0 (Or.inl rfl))
  have hsft := hprimary (edgeShift (vtx 0 d) x) ((hit_vertical_shift_inLayer d x).mpr he)
    (hread .primary d (Or.inr rfl))
  have haux : auxField ω x = auxField (sampleOf e z) x := by
    have h₀ := hit_assignment_outside_swap hHC e f z' ζ (WeightKind.auxiliary, x)
      (by simpa only [hzero] using hread .auxiliary 0 (Or.inl rfl))
    exact h₀.trans (hF.2.2.1 _ (hit_auxiliary_not_changeRegion t r (scaleW μ r t) D X A e x))
  cases hκ : κ.cut with
  | none => simpa only [OptionKind.field, hκ] using hp
  | some z =>
    simp only [OptionKind.field, hκ, modLayer, hp, hsft, haux]

/-- The comparison cap forces at least one mark. With no marks the whole option can be
priced in the original sample, including the translated primary and auxiliary reads in its middle
piece (pl:4815). -/
theorem hit_exists_mark_of_competitive {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ}
    {pr : LayerProblem} {c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ}
    {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z z' ζ : PairSample} {e f : Bool}
    (hF : MatchFrame μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h S Hs εv
      box r o ō πw z z' ζ e f)
    (hr : 0 < (r : ℝ)) (hL : 1 ≤ k ^ 19) (s : ℕ) (hs : 1 ≤ s)
    (hs' : (r : ℝ) = 2 * s * (k ^ 19 : ℕ))
    (ht : |t| ≤ 1) (hh : h ≤ 1) (hW : 1 ≤ scaleW μ r t)
    (hd : (respShift μ k t : ℝ) ≤ scaleW μ r t)
    (G : ℝ) (herr : (-G + 1) * scaleR μ r t +
      Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t < 0) :
    let L := k ^ 19
    let d := respShift μ k t
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let oe := pairSite o ō e
    let a := siteShift L d o ō
    let X := siteVertex L d o
    let C := scaledBox t r (scaleW μ r t) 1 D X
    let H := scaledBox t r (scaleW μ r t) h D X
    let ω := assignment C a e f (completion H a z' ζ)
    oe.1 < pe.m → ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d oe.2) →
    ∀ W : OptionWalk L d pe.m oe.1 κ,
      optionValue μ t L d pe J (primaryField ω) (auxField ω) W ≤
        levelMin μ t L pe J (primaryField (sampleOf e z)) +
          (((-G + 1) * scaleR μ r t : ℝ) : EReal) →
      (∃ i : Fin 4, VisitsBox L (box i) W.pre ∨ VisitsBox L (box i) W.post) ∨
        ∃ v, (v ∈ W.pre.support ∨ v ∈ W.mid.support ∨ v ∈ W.post.support) ∧
          |scaledU (siteVertex L d oe) r v| ≤ 1 ∧ |scaledY μ t (siteVertex L d oe) r v| ≤ D + 2 :=
          by
  dsimp only
  intro hi J κ hκ W hcomp
  by_contra hnone
  let L := k ^ 19
  let d := respShift μ k t
  let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  let oe := pairSite o ō e
  let O := siteVertex L d oe
  let A := siteShift L d o ō
  let X := siteVertex L d o
  let C := scaledBox t r (scaleW μ r t) 1 D X
  let H := scaledBox t r (scaleW μ r t) h D X
  let ω := assignment C A e f (completion H A z' ζ)
  let original := sampleOf e z
  change OptionWalk L d pe.m oe.1 κ at W
  have hnpre (j : Fin 4) : ¬ VisitsBox L (box j) W.pre :=
    fun h => hnone (Or.inl ⟨j, Or.inl h⟩)
  have hnpost (j : Fin 4) : ¬ VisitsBox L (box j) W.post :=
    fun h => hnone (Or.inl ⟨j, Or.inr h⟩)
  have hnc (v : Vertex 1) (hv : v ∈ W.pre.support ∨ v ∈ W.mid.support ∨ v ∈ W.post.support) :
      ¬ (|scaledU O r v| ≤ 1 ∧ |scaledY μ t O r v| ≤ D + 2) :=
    fun h => hnone (Or.inr ⟨v, hv, h⟩)
  have hR : (r : ℝ) = (((2 : ℤ) * s : ℤ) : ℝ) * L := by
    push_cast
    exact hs'
  have heq : optionValue μ t L d pe J (primaryField ω) (auxField ω) W =
      optionValue μ t L d pe J (primaryField original) (auxField original) W := by
    apply hit_optionValue_congr_on_darts
    · intro dart hadd
      exact hit_primary_eq_of_no_marks hF hr hL (2 * s) hR ht hh hW W.pre hnpre
        (fun v hv => hnc v (Or.inl hv)) dart hadd (W.pre_layered.1 dart hadd).1
    · intro dart hadd
      obtain ⟨hn, ha, hb⟩ := W.mid_layered.1 dart hadd
      have hLayer : InLayer (k ^ 19) (pairSite o ō e).1 ⟨dart.edge, dart.edge_mem⟩ := by
        change ¬ IsJoiningVertical L ⟨dart.edge, dart.edge_mem⟩ ∧
          layerOf L ⟨dart.edge, dart.edge_mem⟩ = (oe.1 : ℤ)
        exact ⟨hn, by omega⟩
      exact hit_option_eq_of_no_central_mark hF hr hL s hs hs' ht hh hW hd κ
        ⟨dart.edge, dart.edge_mem⟩ hLayer
        ⟨dart.fst, Sym2.mem_mk_left _ _, hnc dart.fst
          (Or.inr (Or.inl (W.mid.dart_fst_mem_support_of_mem_darts hadd)))⟩
    · intro dart hadd
      exact hit_primary_eq_of_no_marks hF hr hL (2 * s) hR ht hh hW W.post hnpost
        (fun v hv => hnc v (Or.inr (Or.inr hv))) dart hadd (W.post_layered.1 dart hadd).1
  have hInput := hF.1.1 e
  have hMin := hInput.2.1 J
  exact hit_not_competitive_of_original_value μ t L d pe oe _ original hInput.2.2.1 J
    hMin.2.1 hMin.2.2 hi hκ W _ _ G (scaleR μ r t) heq herr hcomp

end FPPCurvature
