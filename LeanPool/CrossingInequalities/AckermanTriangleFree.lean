/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for the standalone crossing inequalities project.
-/
module

/- Source paper attribution (adapted work):
Aaron Büngener, A Simplified Proof for the Edge-Density of 4-Planar Graphs,
https://arxiv.org/abs/2509.20999v3 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
We allocate charge along runs of triangles in a rotation system. -/

public import LeanPool.CrossingInequalities.PlanarizationFaces

/-!
# Four-plane maps without crossing triples

Mark the components produced by setting aside triples of pairwise crossing strands.
In the remaining map every crossing is transverse and every triangle has at least one
original vertex. The local argument here uses the order of the crossings on a strand,
and applies without requiring a maximal drawing or simple face boundaries.

We use integer charges and separate the payments along each side of a strand into
runs of at most three consecutive triangles.

For a face of length $d$ with $r$ original corners we use the surplus $18d+12r-72$.
The only ordinary faces initially in deficit are triangles with one original vertex.
The two sides incident to that vertex collect a first payment, leaving a request for at
most four units across the base. This request is transmitted through quadrilaterals to
a face with positive surplus.

## References

* A. Büngener, [arXiv:2509.20999v3](https://arxiv.org/abs/2509.20999v3), §3, steps 1–3
  and Propositions 8–10, for the transfer through strips of quadrilaterals.
-/

public section

namespace PaperLib.SimpleGraph.Planarization

variable {V D : Type*} (P : Planarization V D)

/-- A family of isolated triples in a planarization, indexed by `ι`. Their six ends are
distinguished by the corresponding original darts. -/
structure IsolatedTriples {ι : Type*} (P : Planarization V D) (T : ι → Set (Sym2 V)) : Prop where
  unique : ∀ ⦃i j e⦄, e ∈ T i → e ∈ T j → i = j
  contact : ∀ i ⦃e f⦄, e ∈ T i → f ∈ T i → e ≠ f → P.Crosses e f
  closed : ∀ i d, ¬ P.Original d → (P.edge (P.rot d) ∈ T i ↔ P.edge d ∈ T i)
  ends : ∀ i ⦃d e⦄, P.edge d ∈ T i → P.edge e ∈ T i → P.Original d → P.Original e →
    P.tail d = P.tail e → d = e
  six : ∀ i, Nat.card {d // P.edge d ∈ T i ∧ P.Original d} = 6

/-- An edge in one of the selected triples. -/
abbrev InTriple {ι : Type*} (T : ι → Set (Sym2 V)) (e : Sym2 V) : Prop := ∃ i, e ∈ T i

/-- The conditions on ordinary strands after setting aside crossing triples. At a marked
crossing the strands need not alternate. Marked and ordinary strands can meet only at an
original vertex. -/
structure TriangleFreeOutside (mark : Sym2 V → Prop) : Prop where
  /-- All subdivisions have been suppressed. -/
  crossing : ∀ d, ¬ P.Original d → P.Crossing d
  /-- The two strands at a crossing are either both marked or both ordinary. -/
  mark_rot : ∀ d, ¬ P.Original d → (mark (P.edge (P.rot d)) ↔ mark (P.edge d))
  /-- An ordinary crossing is transverse. -/
  transverse : ∀ d, ¬ mark (P.edge d) → ¬ P.Original d → P.strand d = P.rot (P.rot d)
  /-- Ordinary faces have neither monogons nor digons. -/
  noDigon : ∀ d, ¬ mark (P.edge d) → P.face (P.face d) ≠ d
  /-- Each strand has at most four crossings. -/
  depth : ∀ d, P.depth d ≤ 4
  /-- No ordinary strand participates in a triangle in the crossing graph. -/
  free : ∀ a b c, ¬ mark a → P.Crosses a b → P.Crosses a c → P.Crosses b c → False

namespace TriangleFreeOutside

variable {P} {mark : Sym2 V → Prop}

/-- An ordinary crossing corner, named by its outgoing dart. -/
abbrev Corner (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop :=
  ¬ P.Original d ∧ ¬ mark (P.edge d)

-- Read the face forward (F) or backward (B), reverse the dart (R), or continue
-- along the strand (S). L and J step along that strand before and after the given side.
local notation "F" => P.face
local notation "B" => P.face.symm
local notation "R" => P.rev
local notation "S" => P.strand
local notation "O" => P.Original
local notation "X" => Corner P mark
local notation "L " d:max => B (R (B d))
local notation "J " d:max => F (R (F d))

/-- The oriented base of a triangle with one original vertex. -/
structure Triangle (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop where
  start : Corner P mark d
  finish : Corner P mark (P.face d)
  apex : P.Original (P.face.symm d)
  close : P.face (P.face d) = P.face.symm d

/-- A quadrilateral whose four corners are ordinary crossings. -/
structure Square (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop where
  start : Corner P mark d
  first : Corner P mark (P.face d)
  second : Corner P mark (P.face (P.face d))
  third : Corner P mark (P.face.symm d)
  close : P.face (P.face (P.face d)) = P.face.symm d

local notation "T" => Triangle P mark
local notation "Q" => Square P mark

variable {d : D}

/-- A crossing-only quadrilateral can be read from any of its four sides. -/
theorem square_next (hq : Q d) : Q (F d) := by
  refine ⟨hq.first, hq.second, ?_, ?_, ?_⟩
  · rw [hq.close]
    exact hq.third
  · rw [P.face.symm_apply_apply]
    exact hq.start
  · rw [hq.close, P.face.apply_symm_apply, P.face.symm_apply_apply]

variable (P)

private theorem left_right (d : D) : L (J d) = d := by
  rw [P.face.symm_apply_apply, P.rev_rev, P.face.symm_apply_apply]

private theorem right_left (d : D) : J (L d) = d := by
  rw [P.face.apply_symm_apply, P.rev_rev, P.face.apply_symm_apply]

variable {P} (h : P.TriangleFreeOutside mark)

include h

theorem transverse_corner (hd : X d) : P.Transverse d := ⟨hd.left, h.transverse d hd.right hd.left⟩

/-- The two sides at an ordinary crossing have the same marking. -/
theorem corner_next (d : D) : X (F d) ↔ X (R d) := by
  unfold Corner
  rw [P.original_face]
  exact and_congr_right fun hn ↦ not_congr (h.mark_rot (R d) hn)

private theorem corner_prev (hd : X d) : X (R (B d)) :=
  (h.corner_next (B d)).mp (by rwa [P.face.apply_symm_apply])

theorem corner_turn (hd : X d) : X (F (R d)) :=
  (h.corner_next (R d)).mpr (by rwa [P.rev_rev])

private theorem corner_left (hd : X d) : X (F (L d)) := by
  rw [P.face.apply_symm_apply]
  exact h.corner_prev hd

private theorem corner_of_left (hd : X d) (hn : ¬ O (L d)) : X (L d) :=
  ⟨hn, by rw [← edge_rev P (L d)]; exact ((h.corner_next _).mp (h.corner_left hd)).right⟩

private theorem corner_of_right (hd : X (F d)) (hn : ¬ O (F (J d))) : X (F (J d)) := by
  refine (h.corner_next _).mpr ⟨mt (P.original_face _).mpr hn, ?_⟩
  rw [edge_rev]
  exact (h.corner_turn hd).right

private theorem transverse_side (hd : X d) (he : X (F d)) : P.TransverseSide d :=
  ⟨h.transverse_corner hd, h.transverse_corner ((h.corner_next d).mp he)⟩

private theorem depth_left (hd : X d) : P.depth (L d) < P.depth d := by
  rw [P.turn_twice (h.transverse_corner hd)]
  exact P.depth_step (h.transverse_corner hd)

private theorem depth_right (hd : X (F d)) : P.depth d < P.depth (J d) := by
  have ht := h.depth_left (h.corner_turn hd)
  rw [left_right] at ht
  exact ht

/-- Four consecutive crossings exhaust the crossing budget on a strand. -/
theorem four_crossings (ha : X (L d)) (hb : X d) (hc : X (F d)) (hd : X (F (J d))) :
    O (L (L d)) ∧ O (F (J (J d))) := by
  have h₁ := h.depth_left ha
  have h₂ := h.depth_left hb
  have h₃ := h.depth_right hc
  have h₄ := h.depth_right hd
  constructor
  · by_contra hn
    have := h.depth_left (h.corner_of_left ha hn)
    have := h.depth (J (J d))
    omega
  · by_contra hn
    have := h.depth_right (h.corner_of_right hd hn)
    have := h.depth (J (J (J d)))
    omega

private theorem crosses_next (hc : X (F d)) :
    P.Crosses (P.edge d) (P.edge (F d)) ∧ P.Crosses (P.edge (F d)) (P.edge d) := by
  have he := (h.corner_next d).mp hc
  have ht := h.transverse_corner he
  have hne : P.edge (R d) ≠ P.edge (F d) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with hEq | hEq
    · exact P.tail_ne_rot _ he.left hEq.left
    · have hs := P.tail_ne_rot _ (P.transverse_turn ht).left
      rw [← ht.right, P.tail_strand _ ht.left] at hs
      exact hs hEq.right.symm
  rw [edge_rev] at hne
  have hcy : P.rot.SameCycle (R d) (F d) := ⟨1, by rw [zpow_one]; rfl⟩
  exact ⟨⟨R d, F d, h.crossing _ he.left, hcy, edge_rev P d, rfl, hne⟩,
    ⟨F d, R d, h.crossing _ hc.left, hcy.symm, rfl, edge_rev P d, Ne.symm hne⟩⟩

/-- The three sides of a triangle with no original vertex would cross in pairs. -/
theorem triangle_apex (hd : X d) (he : X (F d)) (htri : F (F d) = B d) : O (B d) := by
  by_contra hn
  have hf : X (B d) := ⟨hn, by rw [← edge_rev P (B d)]; exact (h.corner_prev hd).right⟩
  have hx : X (F (B d)) := by rwa [P.face.apply_symm_apply]
  have hy : X (F (F d)) := by rwa [htri]
  have hz := (h.crosses_next hy).left
  rw [htri] at hz
  have hb := (h.crosses_next hx).right
  rw [P.face.apply_symm_apply] at hb
  exact h.free _ _ _ hd.right (h.crosses_next he).left hb hz

/-! ### Payments along a row of triangles

Read a base in the direction in which it bounds the triangle. The immediately preceding
and following segments of its strand are L and J. These operations are inverse. Testing
whether either segment is another base detects runs on the same side of one strand.
-/

omit h in
private theorem triangle_not_square (ht : T d) : ¬ Q d :=
  fun hq ↦ hq.third.left ht.apex

private theorem terminal_right (ha : T (L (L d))) (hb : T (L d)) (hc : T d) : O (F (J d)) := by
  have hc' : X (F (J (L d))) := by rw [right_left]; exact hc.finish
  have h₁ := (h.four_crossings ha.start hb.start hb.finish hc').right
  rwa [right_left] at h₁

private theorem terminal_left (ha : T d) (hb : T (J d)) (hc : T (J (J d))) : O (L d) := by
  have ha' : X (L (J d)) := by rw [left_right]; exact ha.start
  have h₁ := (h.four_crossings ha' hb.start hb.finish hc.finish).left
  rwa [left_right] at h₁

variable (P mark)

open Classical in
/-- The charge from the one-side preceding a triangle's base. A terminal segment supplies
three. An intermediate segment supplies two unless the other end already supplies three. -/
private noncomputable def fromLeft (d : D) : ℤ :=
  if T d ∧ ¬ T (L d) then
    if O (L d) then 3 else if O (F (J d)) then 0 else 2
  else 0

open Classical in
/-- The charge from the one-side following a triangle's base. -/
private noncomputable def fromRight (d : D) : ℤ :=
  if T d ∧ ¬ T (J d) then
    if O (F (J d)) then 3 else if O (L d) then 0 else 2
  else 0

open Classical in
/-- A triangle between two others receives one unit from each. -/
private noncomputable def middle (d : D) : ℤ :=
  if T (L d) ∧ T d ∧ T (J d) then 1 else 0

/-- The part of the charge collected over the two one-sides and from neighboring triangles. -/
noncomputable def collected (d : D) : ℤ :=
  fromLeft P mark d + fromRight P mark d + 2 * middle P mark d -
    middle P mark (L d) - middle P mark (J d)

/-- Total direct payment across an oriented side. At most one summand is nonzero. -/
noncomputable def side (d : D) : ℤ :=
  fromLeft P mark (F (R d)) + fromRight P mark (B (R d))

variable {P mark}

omit h in
private theorem collected_zero (ht : ¬ T d) : collected P mark d = 0 := by
  simp only [collected, fromLeft, fromRight, middle, left_right, right_left, ht,
    false_and, and_false, ite_false, mul_zero, add_zero, sub_zero]

variable (P mark)

/-- Every triangle collects at least two units. A terminal end of a run of two gives
one extra unit. With two terminal ends a triangle meets its full cost. -/
structure TriangleCredit (d : D) : Prop where
  lower : 2 ≤ collected P mark d
  upper : collected P mark d ≤ 6
  both : O (L d) → O (F (J d)) → collected P mark d = 6
  left : O (L d) → ¬ T (J (J d)) → 3 ≤ collected P mark d
  right : O (F (J d)) → ¬ T (L (L d)) → 3 ≤ collected P mark d

variable {P mark}

/-- The bounds use only the crossing limit and the two neighbors at either end of the run. -/
theorem collected_bounds (ht : T d) : TriangleCredit P mark d := by
  have h₁ : T (L d) → ¬ O (L d) := fun hc ↦ hc.start.left
  have h₂ : T (J d) → ¬ O (F (J d)) := fun hc ↦ hc.finish.left
  have h₃ : T (L (L d)) → T (L d) → O (F (J d)) :=
    fun ha hb ↦ h.terminal_right ha hb ht
  have h₄ : T (J d) → T (J (J d)) → O (L d) := h.terminal_left ht
  constructor <;> unfold collected middle fromLeft fromRight <;>
    rw [left_right, right_left] <;> grind only

omit h in
private theorem side_start (hd : O d) :
    side P mark d = fromRight P mark (B (R d)) := by
  have hn : ¬ T (F (R d)) := by
    intro ht
    have := ht.start.left
    rw [P.original_face, P.rev_rev] at this
    exact this hd
  rw [side, fromLeft, ite_eq_right (fun h ↦ hn h.left), zero_add]

omit h in
private theorem side_finish (hd : O (F d)) :
    side P mark d = fromLeft P mark (F (R d)) := by
  have hn : ¬ T (B (R d)) := by
    intro ht
    have := ht.finish.left
    rw [P.face.apply_symm_apply] at this
    exact this ((P.original_face d).mp hd)
  rw [side, fromRight, ite_eq_right (fun h ↦ hn h.left), add_zero]

omit h in
/-- An inner side cannot contribute to the first payment. -/
theorem side_inner (hd : P.Inner d) : side P mark d = 0 := by
  have h₁ : ¬ T (F (R d)) := by
    intro ht
    have := ht.apex
    rw [P.face.symm_apply_apply] at this
    exact hd.right ((P.original_face d).mpr this)
  have h₂ : ¬ T (B (R d)) := by
    intro ht
    have hp := ht.apex
    rw [← ht.close, P.face.apply_symm_apply, P.original_face, P.rev_rev] at hp
    exact hd.left hp
  rw [side, fromLeft, fromRight, ite_eq_right (fun h ↦ h₁ h.left),
    ite_eq_right (fun h ↦ h₂ h.left), add_zero]

open Classical in
omit h in
/-- When the side starts at a vertex, only a payment to the right of a base can occur. -/
theorem side_start_formula (hd : O d) :
    side P mark d = if T (B (R d)) ∧ ¬ T (F d) then
      if O (F (F d)) then 3 else if O (L (B (R d))) then 0 else 2
      else 0 := by
  rw [side_start hd, fromRight, P.face.apply_symm_apply, P.rev_rev]

open Classical in
omit h in
/-- When the side ends at a vertex, only a payment to the left of a base can occur. -/
theorem side_finish_formula (hd : O (F d)) :
    side P mark d = if T (F (R d)) ∧ ¬ T (B d) then
      if O (B d) then 3 else if O (F (J (F (R d)))) then 0 else 2
      else 0 := by
  rw [side_finish hd, fromLeft, P.face.symm_apply_apply, P.rev_rev]

omit h in
theorem side_bounds (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) :
    0 ≤ side P mark d ∧ side P mark d ≤ 3 := by
  by_cases ha : P.Original d
  · rw [side_start_formula ha]
    split_ifs <;> decide
  by_cases hb : P.Original (P.face d)
  · rw [side_finish_formula hb]
    split_ifs <;> decide
  rw [side_inner ⟨ha, hb⟩]
  decide

theorem side_marked (hd : mark (P.edge d)) : side P mark d = 0 := by
  have hn : ¬ T (F (R d)) := by
    intro ht
    have := (h.corner_next _).mp ht.start
    rw [P.rev_rev] at this
    exact this.right hd
  have hm : ¬ T (B (R d)) := by
    intro ht
    have := ht.finish.right
    rw [P.face.apply_symm_apply, edge_rev] at this
    exact this hd
  rw [side, fromLeft, fromRight, ite_eq_right (fun h ↦ hn h.left),
    ite_eq_right (fun h ↦ hm h.left), add_zero]

/-! ### Following a wedge

At both ends of a transverse inner side the adjacent strands continue straight into the
neighboring face. Passing across a quadrilateral uses up one crossing on each of them.
The depth on the first strand therefore suffices as a decreasing measure.
-/

private theorem rail_lt (hd : X d) : P.depth (R (F (R d))) < P.depth (R (B d)) := by
  have hp := h.transverse_corner (h.corner_prev hd)
  have he := P.depth_step hp
  rw [← P.forward_twice hp, P.face.apply_symm_apply] at he
  exact he

private theorem square_decrease (hq : Q (R d)) :
    P.depth (R (B (F (F (R d))))) < P.depth (R (B d)) := by
  have hd := (h.corner_next _).mp hq.first
  rw [P.rev_rev] at hd
  rw [P.face.symm_apply_apply]
  exact h.rail_lt hd

open Classical in
/-- Payment requested through the given side. A strip of crossing-only quadrilaterals
transmits the request at its far end. -/
noncomputable def demand (h : P.TriangleFreeOutside mark) (d : D) : ℤ :=
  if T (R d) then 6 - collected P mark (R d)
  else if _hq : Q (R d) then demand h (F (F (R d))) else 0
termination_by P.depth (P.rev (P.face.symm d))
decreasing_by exact h.square_decrease _hq

/-- A triangle requests the remainder of its six-unit deficit across its base. -/
theorem demand_triangle (ht : T (R d)) : h.demand d = 6 - collected P mark (R d) := by
  rw [demand, ite_eq_left ht]

/-- A quadrilateral with four crossing corners passes the request to its opposite side. -/
theorem demand_square (hq : Q (R d)) : h.demand d = h.demand (F (F (R d))) := by
  rw [demand, ite_eq_right (fun ht ↦ triangle_not_square ht hq), dite_eq_left hq]

/-- No other face transmits a request. -/
theorem demand_zero (ht : ¬ T (R d)) (hq : ¬ Q (R d)) : h.demand d = 0 := by
  rw [demand, ite_eq_right ht, dite_eq_right hq]

/-- The uncollected part of a triangle's charge is between zero and four units.
The same bounds hold along the whole strip of quadrilaterals. -/
theorem demand_bounds (d : D) : 0 ≤ h.demand d ∧ h.demand d ≤ 4 := by
  induction d using (measure fun d ↦ P.depth (R (B d))).wf.induction with
  | h d ih =>
    by_cases ht : T (R d)
    · rw [h.demand_triangle ht]
      obtain ⟨hl, hu, -, -, -⟩ := h.collected_bounds ht
      omega
    by_cases hq : Q (R d)
    · rw [h.demand_square hq]
      exact ih _ (h.square_decrease hq)
    rw [h.demand_zero ht hq]
    decide

private theorem demand_corners (hd : h.demand d ≠ 0) : X d ∧ X (F d) := by
  have ht : X (R d) ∧ X (F (R d)) := by
    by_cases he : T (R d)
    · exact ⟨he.start, he.finish⟩
    by_cases hq : Q (R d)
    · exact ⟨hq.start, hq.first⟩
    exact (hd (h.demand_zero he hq)).elim
  rw [h.corner_next (R d), P.rev_rev] at ht
  exact ⟨ht.right, (h.corner_next d).mpr ht.left⟩

omit h in
/-- The two strands bounding a triangle at its base share the apex as an endpoint. -/
theorem converges (ht : T d) : P.Converge d :=
  P.converge_of_apex ht.close (ht.close.symm ▸ ht.apex)

/-- Beyond its base those two strands have different endpoints. -/
theorem diverges (ht : T d) : ¬ P.Converge (R d) := by
  have ha : O (R (F d)) := (P.original_face _).mp (ht.close.symm ▸ ht.apex)
  exact P.triangle_diverges (h.transverse_side ht.start ht.finish)
    (by rw [ht.close, P.face.apply_symm_apply]) (fun hn ↦ (hn ha).elim)

/-- Two strands bounding a quadrilateral continue along its opposite side. -/
theorem propagate (hq : Q d) (hc : P.Converge (R d)) : P.Converge (F (F d)) :=
  P.quad_converges (h.transverse_side hq.start hq.first)
    (by rw [hq.close, P.face.apply_symm_apply]) hc

/-- A nonzero request can only come from the side on which the two rails converge. -/
private theorem demand_converges (hd : h.demand d ≠ 0) : P.Converge (R d) := by
  induction d using (measure fun d ↦ P.depth (R (B d))).wf.induction with
  | h d ih =>
    by_cases ht : T (R d)
    · exact converges ht
    by_cases hq : Q (R d)
    · rw [h.demand_square hq] at hd
      have hh := ih _ (h.square_decrease hq) hd
      have he := h.propagate (square_next (square_next hq)) hh
      rwa [hq.close, P.face.apply_symm_apply] at he
    exact (hd (h.demand_zero ht hq)).elim

private theorem triangle_demand_zero (ht : T d) : h.demand d = 0 := by
  by_contra hd
  exact h.diverges ht (h.demand_converges hd)

/-! ### Local accounts

The other transfers will be made at corners and, in one configuration, along an oriented
side of a quadrilateral. We reserve the latter payment in advance. Each of the two ends of
such an inner side sees an original vertex on the next segment of the face.
-/

variable (P mark)

/-- A side flanked by original vertices on a face other than a triangle. -/
structure Flanked (d : D) : Prop where
  start : X d
  finish : X (F d)
  before : O (B d)
  after : O (F (F d))
  not_triangle : F (F d) ≠ B d

open Classical in
/-- Two units reserved for a payment through an adjacent quadrilateral. Each orientation
of the flanked side can be used once. -/
noncomputable def reserve (d : D) : ℤ := if Flanked P mark d then 2 else 0

/-- Corner for which the opposite face may need help. The opposite corner has crossing
neighbors on both sides. Each of the two incident faces is either a wedge quadrilateral
or reaches an original vertex immediately. -/
structure Eligible (d : D) : Prop where
  start : X d
  oppositeNext : X (F (S d))
  oppositePrev : X (B (S d))
  next : O (F d) ∨ Q (R d)
  prev : O (B d) ∨ Q (R (B d))

open Classical in
/-- Maximum payment offered to the opposite face. -/
noncomputable def offer (d : D) : ℤ := if Eligible P mark d then 2 else 0

variable {P mark}

/-- Balance at a dart after direct payments, requests through quadrilaterals, and reservations
for both orientations of a flanked side. -/
noncomputable def balance (h : P.TriangleFreeOutside mark) (w : D → ℤ) (d : D) : ℤ :=
  w d - h.demand d - side P mark d + h.demand (R d) + collected P mark d -
    2 * reserve P mark d

omit h in
theorem reserve_bounds (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) :
    0 ≤ reserve P mark d ∧ reserve P mark d ≤ 2 := by
  unfold reserve
  split <;> decide

omit h in
theorem reserve_eq (hf : Flanked P mark d) : reserve P mark d = 2 := ite_eq_left hf

omit h in
theorem reserve_zero (hf : ¬ Flanked P mark d) : reserve P mark d = 0 := ite_eq_right hf

omit h in
theorem offer_bounds (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) :
    0 ≤ offer P mark d ∧ offer P mark d ≤ 2 := by
  unfold offer
  split <;> decide

omit h in
theorem offer_eq (he : Eligible P mark d) : offer P mark d = 2 := ite_eq_left he

omit h in
theorem offer_zero (he : ¬ Eligible P mark d) : offer P mark d = 0 := ite_eq_right he

/-- Ignoring incoming payments gives a lower bound for the balance. -/
theorem balance_lower (w : D → ℤ) (d : D) :
    w d - h.demand d - side P mark d - 2 * reserve P mark d ≤ h.balance w d := by
  have hc : 0 ≤ collected P mark d := by
    by_cases ht : T d
    · exact le_trans (by decide : (0 : ℤ) ≤ 2) (h.collected_bounds ht).lower
    rw [collected_zero ht]
  have hr := (h.demand_bounds (R d)).left
  unfold balance
  omega

theorem demand_not_inner (hn : ¬ P.Inner d) : h.demand d = 0 := by
  by_contra he
  exact hn ⟨(h.demand_corners he).left.left, (h.demand_corners he).right.left⟩

/-- No ordinary transfer is made from or to a marked side. -/
theorem balance_marked (w : D → ℤ) (hd : mark (P.edge d)) :
    h.balance w d = w d ∧ offer P mark d = 0 := by
  have hr : mark (P.edge (R d)) := by rwa [edge_rev]
  have hz : ∀ a, mark (P.edge a) → h.demand a = 0 :=
    fun _ ha ↦ Classical.byContradiction fun hn ↦ (h.demand_corners hn).left.right ha
  have hc := collected_zero (P := P) (mark := mark) (d := d) (fun ht ↦ ht.start.right hd)
  have he := reserve_zero (P := P) (mark := mark) (d := d) (fun ht ↦ ht.start.right hd)
  refine ⟨?_, offer_zero (fun ht ↦ ht.start.right hd)⟩
  rw [balance, h.side_marked hd, hz d hd, hz _ hr, he, hc]
  omega

theorem balance_inner (w : D → ℤ) (hd : X d) (he : X (F d)) (hn : ¬ Flanked P mark d) :
    w d - h.demand d ≤ h.balance w d := by
  have hp := h.balance_lower w d
  rwa [side_inner ⟨hd.left, he.left⟩, reserve_zero hn, mul_zero, sub_zero, sub_zero] at hp

/-- The direct payments and the request across the base exactly meet the deficit. -/
theorem balance_triangle (w : D → ℤ) (ht : T d) : h.balance w d = w d + 6 := by
  have hr : T (R (R d)) := by rwa [P.rev_rev]
  rw [balance, h.triangle_demand_zero ht, side_inner ⟨ht.start.left, ht.finish.left⟩,
    h.demand_triangle hr, P.rev_rev, reserve_zero (fun hf ↦ hf.not_triangle ht.close)]
  omega

omit h in
theorem side_triangle (ht : T d) : side P mark (B d) = 0 ∧ side P mark (F d) = 0 := by
  rw [side_start_formula ht.apex, P.face.apply_symm_apply,
    side_finish_formula (d := F d) (by rw [ht.close]; exact ht.apex), P.face.symm_apply_apply]
  exact ⟨ite_eq_right (fun hs ↦ hs.right ht), ite_eq_right (fun hs ↦ hs.right ht)⟩

theorem balance_original (w : D → ℤ) (hd : O d ∨ O (F d)) :
    w d - side P mark d ≤ h.balance w d := by
  have hn : ¬ P.Inner d := fun he ↦ hd.elim he.left he.right
  have hp := h.balance_lower w d
  rwa [h.demand_not_inner hn, reserve_zero (fun hf ↦ hn ⟨hf.start.left, hf.finish.left⟩),
    mul_zero, sub_zero, sub_zero] at hp

/-- A crossing-only quadrilateral transmits a request without changing its size. -/
theorem balance_square (w : D → ℤ) (hq : Q d) :
    h.balance w d = w d - h.demand d + h.demand (F (F d)) := by
  have hr : Q (R (R d)) := by rwa [P.rev_rev]
  rw [balance, side_inner ⟨hq.start.left, hq.first.left⟩, h.demand_square hr, P.rev_rev,
    collected_zero (fun ht ↦ triangle_not_square ht hq),
    reserve_zero (fun hf ↦ hq.third.left hf.before)]
  omega

variable [Fintype D]

/-- Every direct debit is a credit elsewhere. Only the two reservations per side remain
to be handed on. -/
theorem sum_balance (w : D → ℤ) :
    ∑ d, h.balance w d = ∑ d, w d - 2 * ∑ d, reserve P mark d := by
  have hs : ∑ d, side P mark d = ∑ d, collected P mark d := by
    have hl := (P.face.symm.trans (P.rev.trans P.face.symm)).sum_comp (middle P mark)
    have hr := (P.face.trans (P.rev.trans P.face)).sum_comp (middle P mark)
    have hp := (P.rev.trans P.face).sum_comp (fromLeft P mark)
    have hq := (P.rev.trans P.face.symm).sum_comp (fromRight P mark)
    simp only [Equiv.trans_apply] at hl hr hp hq
    simp only [side, collected, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hl, hr, hp, hq]
    omega
  have hr := Equiv.sum_comp P.rev h.demand
  simp only [balance, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hr, hs]
  omega

end TriangleFreeOutside

end PaperLib.SimpleGraph.Planarization
