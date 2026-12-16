/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
public import LeanPool.BellmanForest.Basic
public import LeanPool.BellmanForest.Reaches

/-!
# Proof trees over whole rotations

Fix a rational heading `u = (a + b i)/c` with `a² + b² = c²`. A plan escaping
the small forest of height `h' = H/K` from every start with heading `u` meets,
for each edge `e`, a point `q_e` of largest pairing with the turned edge
normal, and `Σ_e C_e · q_e ≥ 2cH` for the integer contact vectors
`C_e = c · 2K · conj(u) ℓ_e n_e`. Otherwise the three slacks have a positive
sum, and since the weighted normals of a triangle cancel, a translation keeps
the whole plan strictly inside.

A tree node stands for contacts `(rotation, edge)` met in order. A branching
node adds the three contacts of a new rotation at every position, a leaf
carries multipliers `ν_θ` and a radius `R`: if every suffix sum of
`ν_θ C_{θ,e}` along the sequence stays in the disc of radius `R`, the plan
is at least `Σ_θ ν_θ 2c_θH / R` long. The root only keeps the orders where
edge 0 of the first rotation comes before its edge 2: a plan walked
backwards meets the same contact points in the reverse order.

A pruning tree drops the children whose contact order is not a deque order,
one whose every suffix meets a cyclic arc of directions. Its bound then rests
on `DequeHypothesis`, Lemma A.2: shortest plans meet their contacts in deque
order, proved as `dequeHypothesis` in `Standard/Deque.lean`.
-/

@[expose] public section


open Real

namespace BellmanForest

/-! ### Integer contact vectors -/

/-- `2K ℓ_e n_e` for the base, right side and left side of the forest of
height `H/K`, whose inside is `W_e · z < edgeOffset H e`. -/
def edgeVector (H K : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, -2 * K)
  | 1 => (2 * H, K)
  | _ => (-2 * H, K)

/-- The right-hand side of the integer half-space inequality for an edge. -/
def edgeOffset (H : ℤ) : ℕ → ℤ
  | 0 => 0
  | _ => H

/-- Pythagorean heading `(a + b i)/c`. -/
structure Heading where
  /-- The real numerator of the heading. -/
  a : ℤ
  /-- The imaginary numerator of the heading. -/
  b : ℤ
  /-- The common natural-number denominator of the heading. -/
  c : ℕ

/-- Check positivity of the denominator and the Pythagorean identity. -/
def Heading.valid (heading : Heading) : Bool :=
  decide (0 < heading.c ∧ heading.a * heading.a + heading.b * heading.b = heading.c * heading.c)

/-- `c · conj(u) · W_e`: the edge vector seen from the frame turned by `u`. -/
def Heading.contact (heading : Heading) (H K : ℤ) (edge : ℕ) : ℤ × ℤ :=
  let vector := edgeVector H K edge
  (heading.a * vector.1 + heading.b * vector.2, heading.a * vector.2 - heading.b * vector.1)

/-- The Euclidean scalar product of an integer vector and a complex point. -/
noncomputable def pairing (vector : ℤ × ℤ) (point : ℂ) : ℝ :=
  vector.1 * point.re + vector.2 * point.im

/-- Interpret a Pythagorean heading as a complex number. -/
noncomputable def Heading.unit (heading : Heading) : ℂ :=
  ⟨heading.a / heading.c, heading.b / heading.c⟩

theorem Heading.unit_norm {heading : Heading} (valid : heading.valid = true) :
    ‖heading.unit‖ = 1 := by
  simp only [Heading.valid, decide_eq_true_eq] at valid
  obtain ⟨positive, pythagoras⟩ := valid
  have c_pos : (0 : ℝ) < heading.c := by exact_mod_cast positive
  have pythagoras_real : (heading.a : ℝ) * heading.a + heading.b * heading.b =
      (heading.c : ℝ) * heading.c := by exact_mod_cast pythagoras
  have squared : ‖heading.unit‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Heading.unit]
    field_simp
    linarith
  nlinarith [norm_nonneg heading.unit]

/-- Turning by `u` then pairing with `W_e`, times `c`, is pairing with `C_e`. -/
theorem Heading.pairing_contact (heading : Heading) (positive : 0 < heading.c) (H K : ℤ)
    (edge : ℕ) (point : ℂ) :
    (heading.c : ℝ) * pairing (edgeVector H K edge) (heading.unit * point) =
      pairing (heading.contact H K edge) point := by
  have c_pos : (0 : ℝ) < heading.c := by exact_mod_cast positive
  simp only [pairing, Heading.contact, Heading.unit, Complex.mul_re, Complex.mul_im]
  field_simp
  push_cast
  ring

theorem contact_sum (heading : Heading) (H K : ℤ) :
    heading.contact H K 0 + heading.contact H K 1 + heading.contact H K 2 = 0 := by
  simp only [Heading.contact, edgeVector, Prod.mk_add_mk, Prod.mk_eq_zero]
  constructor <;> ring

/-! ### Escaping a whole rotation -/

/-- Strictly inside the small forest of height `H/K` means inside the real one. -/
theorem mem_openForest {H K : ℕ} (H_pos : 0 < H) (K_pos : 0 < K)
    (below : (H : ℝ) / K ≤ height) {z : ℂ}
    (base : pairing (edgeVector H K 0) z < edgeOffset H 0)
    (right : pairing (edgeVector H K 1) z < edgeOffset H 1)
    (left : pairing (edgeVector H K 2) z < edgeOffset H 2) : z ∈ openForest := by
  simp only [pairing, edgeVector, edgeOffset] at base right left
  push_cast at base right left
  have K_real : (0 : ℝ) < K := by exact_mod_cast K_pos
  have H_real : (0 : ℝ) < H := by exact_mod_cast H_pos
  have above : 0 < z.im := by nlinarith
  have below_height : (H : ℝ) ≤ height * K := by rwa [div_le_iff₀ K_real] at below
  refine ⟨above, ?_⟩
  rcases abs_cases z.re with ⟨absolute, _⟩ | ⟨absolute, _⟩ <;> rw [absolute]
  · -- `2H x + K y < H` scaled by `height / h' ≥ 1`, the base term only helps.
    nlinarith [mul_le_mul_of_nonneg_right below_height above.le,
      mul_lt_mul_of_pos_left right (show (0 : ℝ) < height by linarith [height_pos])]
  · nlinarith [mul_le_mul_of_nonneg_right below_height above.le,
      mul_lt_mul_of_pos_left left (show (0 : ℝ) < height by linarith [height_pos])]

theorem pairing_add (vector : ℤ × ℤ) (first second : ℂ) :
    pairing vector (first + second) = pairing vector first + pairing vector second := by
  simp only [pairing, Complex.add_re, Complex.add_im]
  ring

/-- A plan escaping from every start with heading `u` meets, for each edge,
a contact point, and these satisfy `Σ_e C_e · q_e ≥ 2cH`. -/
theorem escape_contacts {H K : ℕ} (H_pos : 0 < H) (K_pos : 0 < K)
    (below : (H : ℝ) / K ≤ height) {heading : Heading} (valid : heading.valid = true)
    {γ : ℝ → ℂ} (continuous : Continuous γ) (origin : γ 0 = 0) {length : ℝ}
    (escapes : Escapes γ length) :
    ∃ times : ℕ → ℝ, (∀ edge, times edge ∈ Set.Icc 0 length) ∧
      (2 * heading.c * H : ℝ) ≤ ∑ edge ∈ Finset.range 3,
        pairing (heading.contact H K edge) (γ (times edge)) := by
  have unit := Heading.unit_norm valid
  have c_nat_pos : 0 < heading.c := by
    simp only [Heading.valid, decide_eq_true_eq] at valid
    exact valid.1
  have c_pos : (0 : ℝ) < heading.c := by exact_mod_cast c_nat_pos
  have K_real : (0 : ℝ) < K := by exact_mod_cast K_pos
  have H_real : (0 : ℝ) < H := by exact_mod_cast H_pos
  have zero_mem : (0 : ℂ) ∈ forest := by
    refine ⟨le_rfl, ?_⟩
    simp [height_pos.le]
  obtain ⟨_, ⟨after_start, before_end⟩, _⟩ := escapes 0 zero_mem 1 (by simp)
  have nonneg : 0 ≤ length := after_start.trans before_end
  have nonempty : (Set.Icc 0 length).Nonempty := Set.nonempty_Icc.mpr nonneg
  have maxima : ∀ edge : ℕ, ∃ time ∈ Set.Icc 0 length, ∀ other ∈ Set.Icc 0 length,
      pairing (heading.contact H K edge) (γ other) ≤
        pairing (heading.contact H K edge) (γ time) := by
    intro edge
    have pairing_continuous : Continuous fun time =>
        pairing (heading.contact H K edge) (γ time) := by
      unfold pairing
      fun_prop
    obtain ⟨time, within, largest⟩ :=
      isCompact_Icc.exists_isMaxOn nonempty pairing_continuous.continuousOn
    exact ⟨time, within, fun other inside => largest inside⟩
  choose times within largest using maxima
  refine ⟨times, within, ?_⟩
  by_contra small
  push Not at small
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at small
  set best := fun edge => pairing (heading.contact H K edge) (γ (times edge)) with best_def
  -- Slacks `s_e = edgeOffset_e − M_e / c`, with a positive sum `3ε`.
  set slack := fun edge => (edgeOffset H edge : ℝ) - best edge / heading.c with slack_def
  set margin := (slack 0 + slack 1 + slack 2) / 3 with margin_def
  have margin_pos : 0 < margin := by
    simp only [margin_def, slack_def, edgeOffset]
    have total : (best 0 + best 1 + best 2) / heading.c < 2 * H := by
      rw [div_lt_iff₀ c_pos]
      simp only [best_def]
      linarith
    push_cast
    rw [add_div, add_div] at total
    linarith
  set start_im := (margin - slack 0) / (2 * K) with start_im_def
  set start : ℂ := ⟨(slack 1 - margin - K * start_im) / (2 * H), start_im⟩ with start_def
  have start_pairing : ∀ edge < 3,
      pairing (edgeVector H K edge) start = slack edge - margin := by
    intro edge small_edge
    interval_cases edge <;>
      simp only [pairing, edgeVector, start_def, start_im_def, margin_def] <;>
      push_cast <;> field_simp <;> ring
  have turned : ∀ edge < 3, ∀ time ∈ Set.Icc 0 length,
      pairing (edgeVector H K edge) (heading.unit * γ time) ≤ best edge / heading.c := by
    intro edge _ time inside
    rw [le_div_iff₀ c_pos, mul_comm, Heading.pairing_contact heading c_nat_pos]
    exact largest edge time inside
  have inside : ∀ time ∈ Set.Icc 0 length, start + heading.unit * γ time ∈ openForest := by
    intro time within_time
    have strictly : ∀ edge < 3, pairing (edgeVector H K edge)
        (start + heading.unit * γ time) < edgeOffset H edge := by
      intro edge small_edge
      rw [pairing_add, start_pairing edge small_edge]
      have bound := turned edge small_edge time within_time
      simp only [slack_def] at bound ⊢
      linarith
    exact mem_openForest H_pos K_pos below (strictly 0 (by norm_num)) (strictly 1 (by norm_num))
      (strictly 2 (by norm_num))
  have start_open := inside 0 ⟨le_rfl, nonneg⟩
  rw [origin, mul_zero, add_zero] at start_open
  obtain ⟨time, within_time, outside⟩ :=
    escapes start ⟨start_open.1.le, start_open.2.le⟩ heading.unit unit
  exact outside (inside time within_time)

/-! ### Leaves: contacts met in order -/

section Leaf

variable {α : Type*} (vector : α → ℤ × ℤ) (weight : α → ℕ)

/-- Suffix sums of `weight · vector` from the last item back; `none` as soon
as one leaves the disc of radius `radius`. -/
def suffixFold (radius : ℤ) : List α → Option (ℤ × ℤ)
  | [] => some (0, 0)
  | item :: rest =>
    match suffixFold radius rest with
    | some (sx, sy) =>
      let nx := sx + weight item * (vector item).1
      let ny := sy + weight item * (vector item).2
      if nx * nx + ny * ny ≤ radius * radius then some (nx, ny) else none
    | none => none

/-- Summation by parts: what the items pair with their points is at most the
pairing of the suffix sum with the current point plus `radius` times the
time left. -/
theorem suffixFold_le {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) (place : α → ℝ) {radius : ℤ}
    (nonneg : 0 ≤ radius) :
    ∀ (items : List α) (sx sy : ℤ) (start length : ℝ),
      suffixFold vector weight radius items = some (sx, sy) →
      Reaches (fun item time => time = place item) start length items →
      (items.map fun item => (weight item : ℝ) * pairing (vector item) (γ (place item))).sum ≤
        pairing (sx, sy) (γ start) + radius * (length - start) := by
  have radius_nonneg : (0 : ℝ) ≤ radius := by exact_mod_cast nonneg
  intro items
  induction items with
  | nil =>
    intro sx sy start length folded reaches
    simp only [suffixFold, Option.some.injEq, Prod.mk.injEq] at folded
    obtain ⟨rfl, rfl⟩ := folded
    simp only [Reaches] at reaches
    simp only [List.map_nil, List.sum_nil, pairing, Int.cast_zero, zero_mul, add_zero]
    nlinarith
  | cons item rest previous =>
    intro sx sy start length folded reaches
    simp only [suffixFold] at folded
    cases suffix : suffixFold vector weight radius rest with
    | none => simp [suffix] at folded
    | some sums =>
      obtain ⟨sx₀, sy₀⟩ := sums
      simp only [suffix] at folded
      split_ifs at folded with inside
      simp only [Option.some.injEq, Prod.mk.injEq] at folded
      obtain ⟨rfl, rfl⟩ := folded
      obtain ⟨time, after, rfl, onwards⟩ := reaches
      have owed := previous sx₀ sy₀ (place item) length suffix onwards
      have inside_real :
          ((sx₀ + weight item * (vector item).1 : ℤ) : ℝ) *
              ((sx₀ + weight item * (vector item).1 : ℤ) : ℝ) +
            ((sy₀ + weight item * (vector item).2 : ℤ) : ℝ) *
              ((sy₀ + weight item * (vector item).2 : ℤ) : ℝ) ≤ (radius : ℝ) * radius := by
        exact_mod_cast inside
      have step := pairing_le_norm radius_nonneg inside_real (γ (place item) - γ start)
      have travel : ‖γ (place item) - γ start‖ ≤ place item - start := by
        have bound := lipschitz.dist_le_mul (place item) start
        rwa [dist_eq_norm, NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (by linarith)]
          at bound
      have paid := mul_le_mul_of_nonneg_left travel radius_nonneg
      simp only [List.map_cons, List.sum_cons, pairing, Complex.sub_re, Complex.sub_im]
        at owed step ⊢
      push_cast at step owed ⊢
      nlinarith

end Leaf

/-- The three contacts of every rotation of `used`. -/
def triples (used : List ℕ) : List (ℕ × ℕ) := used.flatMap fun rotation =>
  [(rotation, 0), (rotation, 1), (rotation, 2)]

theorem sum_triples {used : List ℕ} {visits : List (ℕ × ℕ)} (perm : visits.Perm (triples used))
    (value : ℕ × ℕ → ℝ) :
    (visits.map value).sum =
      (used.map fun rotation => value (rotation, 0) + value (rotation, 1) +
        value (rotation, 2)).sum := by
  rw [(perm.map value).sum_eq]
  clear perm
  induction used with
  | nil => simp [triples]
  | cons rotation rest previous =>
    simp only [triples, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil] at previous ⊢
    rw [previous]
    ring

theorem sum_map_le {β : Type*} (items : List β) {small large : β → ℝ}
    (pointwise : ∀ item ∈ items, small item ≤ large item) :
    (items.map small).sum ≤ (items.map large).sum := by
  induction items with
  | nil => simp
  | cons item rest previous =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (pointwise item (by simp))
      (previous fun other inside => pointwise other (by simp [inside]))

/-! ### Deque orders

Directions are nonzero integer vectors compared by polar angle, exactly. -/

section Arc

/-- Test membership in the upper half-plane including the positive real ray. -/
def upperHalf (vector : ℤ × ℤ) : Bool := 0 < vector.2 || (vector.2 = 0 && 0 < vector.1)

/-- The signed determinant of two integer planar vectors. -/
def cross (left right : ℤ × ℤ) : ℤ := left.1 * right.2 - left.2 * right.1

/-- Strict order of polar angles in `[0, 2π)`. -/
def angleLt (left right : ℤ × ℤ) : Bool :=
  (upperHalf left && !upperHalf right) ||
    (upperHalf left == upperHalf right && 0 < cross left right)

/-- `vector` turned back by the angle of `base`, up to the factor `|base|`. -/
def relative (base vector : ℤ × ℤ) : ℤ × ℤ :=
  (base.1 * vector.1 + base.2 * vector.2, cross base vector)

/-- Turning counterclockwise from `base`, `left` comes strictly before `right`. -/
def turnsBefore (base left right : ℤ × ℤ) : Bool :=
  angleLt (relative base left) (relative base right)

/-- Widens the arc from `low` counterclockwise to `high` by `direction`; `none`
when the result skips one of `directions`. -/
def widenArc (directions : List (ℤ × ℤ)) (low high direction : ℤ × ℤ) :
    Option ((ℤ × ℤ) × (ℤ × ℤ)) :=
  if !turnsBefore low high direction then some (low, high)
  else if directions.all fun other =>
      !(turnsBefore low high other && turnsBefore low other direction)
  then some (low, direction)
  else if directions.all fun other =>
      !(turnsBefore direction direction other && turnsBefore direction other low)
  then some (direction, high)
  else none

/-- The arc covered by `items`, met last to first: `some none` when empty,
`none` once a suffix stops being an arc of `directions`. -/
def suffixArc (directions : List (ℤ × ℤ)) : List (ℤ × ℤ) → Option (Option ((ℤ × ℤ) × (ℤ × ℤ)))
  | [] => some none
  | direction :: rest =>
    match suffixArc directions rest with
    | none => none
    | some none => some (some (direction, direction))
    | some (some (low, high)) => (widenArc directions low high direction).map some

end Arc

/-! ### Trees -/

/-- A certificate tree node, branching on contact order or discharging a bound. -/
inductive RotationNode
  /-- Multipliers `(rotation, ν)` and the radius of the suffix disc. -/
  | leaf (radius : ℕ) (multipliers : List (ℕ × ℕ))
  /-- One child per insertion of the three contacts of `rotation`. -/
  | branch (rotation : ℕ) (children : List RotationNode)
  /-- Proved on its own, in another part. -/
  | cut

/-- Forest of height `heightNum / heightDen`, rotations `headings`. With
`pruning`, the bound holds under `DequeHypothesis`. -/
structure RotationTree where
  /-- The numerator of the rational forest height. -/
  heightNum : ℕ
  /-- The denominator of the rational forest height. -/
  heightDen : ℕ
  /-- The rational lower bound certified by this tree. -/
  target : ℚ
  /-- The finite list of Pythagorean headings used by the certificate. -/
  headings : List Heading
  /-- The root of the contact-order certificate tree. -/
  root : RotationNode
  /-- Whether to prune contact orders using the deque hypothesis. -/
  pruning : Bool := false

namespace RotationTree

variable (tree : RotationTree)

/-- Look up a rotation, with the identity heading as a default. -/
def heading (rotation : ℕ) : Heading := tree.headings.getD rotation ⟨1, 0, 1⟩

/-- The integer contact vector for a rotation and a forest edge. -/
def contactOf (item : ℕ × ℕ) : ℤ × ℤ :=
  (tree.heading item.1).contact tree.heightNum tree.heightDen item.2

/-- Every suffix of `visits` meets a cyclic arc of its contact directions. -/
def dequeOrdered (visits : List (ℕ × ℕ)) : Bool :=
  let directions := visits.map tree.contactOf
  (suffixArc directions directions).isSome

/-- Look up the multiplier of a rotation, defaulting to zero. -/
def weight (multipliers : List (ℕ × ℕ)) (rotation : ℕ) : ℕ :=
  (multipliers.lookup rotation).getD 0

/-- The sum of edge offsets scaled by the heading denominator. -/
def offset (rotation : ℕ) : ℤ := 2 * (tree.heading rotation).c * tree.heightNum

/-- The weighted sum of rotation offsets in a leaf certificate. -/
def leafValue (used : List ℕ) (multipliers : List (ℕ × ℕ)) : ℤ :=
  (used.map fun rotation => (weight multipliers rotation : ℤ) * tree.offset rotation).sum

/-- Check suffix bounds and the target inequality at a leaf. -/
def checkLeaf (used : List ℕ) (visits : List (ℕ × ℕ)) (radius : ℕ)
    (multipliers : List (ℕ × ℕ)) : Bool :=
  match suffixFold tree.contactOf (fun item => weight multipliers item.1) radius visits with
  | some _ => decide (0 < radius ∧
      tree.target.num * radius ≤ tree.target.den * tree.leafValue used multipliers)
  | none => false

end RotationTree

/-- `item` inserted into `items` at each position, front first. -/
def insertions {α : Type*} (item : α) : List α → List (List α)
  | [] => [[item]]
  | head :: rest => (item :: head :: rest) :: (insertions item rest).map (head :: ·)

theorem mem_insertions {α : Type*} (item : α) :
    ∀ (items : List α) {position : ℕ}, position ≤ items.length →
      items.insertIdx position item ∈ insertions item items
  | [], 0, _ => by simp [insertions]
  | head :: rest, 0, _ => by simp [insertions]
  | head :: rest, position + 1, inside => by
    simp only [List.insertIdx_succ_cons, insertions, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, mem_insertions item rest (by simpa using inside), rfl⟩

/-- Contact orders of the children of a node met as `visits`, adding `rotation`
with edge 0, then 1, then 2 inserted front first. A pruning tree keeps deque
orders only, checked after each insertion: a standard plan meets every set of
contacts in deque order, so a partial order failing it has no completion to
keep, and the filter costs a cubic number of checks instead of a quintic one. -/
def RotationTree.childOrders (tree : RotationTree) (visits : List (ℕ × ℕ)) (rotation : ℕ) :
    List (List (ℕ × ℕ)) :=
  let kept := fun orders : List (List (ℕ × ℕ)) =>
    if tree.pruning then orders.filter tree.dequeOrdered else orders
  (kept (insertions (rotation, 0) visits)).flatMap fun first =>
    (kept (insertions (rotation, 1) first)).flatMap fun second =>
      kept (insertions (rotation, 2) second)

mutual
  /-- Checks `node` as the node of contacts `visits` over rotations `used`,
  returning the pairs of its cuts in the order met, or `none`. Comparing them
  once with the assumed list costs one pass, where a lookup per cut costs a
  pass each. -/
  def RotationTree.collectNode (tree : RotationTree) (used : List ℕ)
      (visits : List (ℕ × ℕ)) : RotationNode → Option (List (List ℕ × List (ℕ × ℕ)))
    | .leaf radius multipliers =>
      if tree.checkLeaf used visits radius multipliers then some [] else none
    | .branch rotation children =>
      if decide (rotation < tree.headings.length) && decide (rotation ∉ used) then
        tree.collectChildren (rotation :: used) (tree.childOrders visits rotation) children
      else none
    | .cut => some [(used, visits)]

  /-- Collects the cuts of each of `children` against the contact order at the same place. -/
  def RotationTree.collectChildren (tree : RotationTree) (used : List ℕ) :
      List (List (ℕ × ℕ)) → List RotationNode → Option (List (List ℕ × List (ℕ × ℕ)))
    | [], [] => some []
    | visits :: orders, child :: rest =>
      match tree.collectNode used visits child, tree.collectChildren used orders rest with
      | some first, some later => some (first ++ later)
      | _, _ => none
    | _, _ => none
end

namespace RotationTree

variable (tree : RotationTree)

/-- The three orders of the first rotation's contacts with edge 0 before edge 2. -/
def rootVisits (rotation : ℕ) : List (List (ℕ × ℕ)) :=
  [[(rotation, 1), (rotation, 0), (rotation, 2)], [(rotation, 0), (rotation, 2), (rotation, 1)],
    [(rotation, 0), (rotation, 1), (rotation, 2)]]

/-- Checks the root: the cuts met, in order, or `none`. -/
def collectRoot : RotationNode → Option (List (List ℕ × List (ℕ × ℕ)))
  | .branch rotation [first, second, third] =>
    if rotation < tree.headings.length then
      match tree.collectNode [rotation] [(rotation, 1), (rotation, 0), (rotation, 2)] first,
        tree.collectNode [rotation] [(rotation, 0), (rotation, 2), (rotation, 1)] second,
        tree.collectNode [rotation] [(rotation, 0), (rotation, 1), (rotation, 2)] third with
      | some firstCuts, some secondCuts, some thirdCuts =>
        some (firstCuts ++ secondCuts ++ thirdCuts)
      | _, _, _ => none
    else none
  | _ => none

/-- Check positive height data and validity of all headings. -/
def checkContext : Bool :=
  decide (0 < tree.heightNum ∧ 0 < tree.heightDen) && tree.headings.all Heading.valid

/-- Check the context and replay a tree without separately discharged cuts. -/
def check : Bool := tree.checkContext && decide (tree.collectRoot tree.root = some [])

/-- `times θ e` is a contact time of edge `e` for every rotation `θ`. -/
def Contacted (γ : ℝ → ℂ) (length : ℝ) (times : ℕ → ℕ → ℝ) : Prop :=
  ∀ rotation < tree.headings.length,
    (∀ edge, times rotation edge ∈ Set.Icc 0 length) ∧
      (tree.offset rotation : ℝ) ≤ ∑ edge ∈ Finset.range 3,
        pairing (tree.contactOf (rotation, edge)) (γ (times rotation edge))

/-- Every order of distinct contacts of the tree met at `times` is a deque order. -/
def Standard (length : ℝ) (times : ℕ → ℕ → ℝ) : Prop :=
  ∀ visits : List (ℕ × ℕ), visits.Nodup →
    (∀ item ∈ visits, item.1 < tree.headings.length ∧ item.2 < 3) →
    Reaches (fun item time => time = times item.1 item.2) 0 length visits →
    tree.dequeOrdered visits = true

/-- Lemma A.2, proved in `Standard/Deque.lean`: at an arbitrarily small cost, an escaping plan gives
way to one with contact times in deque order, walked either way. -/
def DequeHypothesis : Prop :=
  ∀ ⦃γ : ℝ → ℂ⦄ ⦃length : ℝ⦄, LipschitzWith 1 γ → γ 0 = 0 → Escapes γ length →
    ∀ slack > 0, ∃ (standard : ℝ → ℂ) (standardLength : ℝ) (times : ℕ → ℕ → ℝ),
      LipschitzWith 1 standard ∧ standard 0 = 0 ∧ standardLength ≤ length + slack ∧
        tree.Contacted standard standardLength times ∧ tree.Standard standardLength times ∧
          tree.Standard standardLength fun rotation edge => standardLength - times rotation edge

/-- Every plan whose contacts over `used` are met in the order `visits` is at
least `target` long; with `pruning`, every standard plan. -/
def Sound (used : List ℕ) (visits : List (ℕ × ℕ)) : Prop :=
  ∀ ⦃γ : ℝ → ℂ⦄ ⦃length : ℝ⦄ ⦃times : ℕ → ℕ → ℝ⦄, LipschitzWith 1 γ → γ 0 = 0 →
    tree.Contacted γ length times → (∀ rotation ∈ used, rotation < tree.headings.length) →
    used.Nodup → visits.Perm (triples used) →
    Reaches (fun item time => time = times item.1 item.2) 0 length visits →
    (tree.pruning = true → tree.Standard length times) → (tree.target : ℝ) ≤ length

theorem leaf_sound {used : List ℕ} {visits : List (ℕ × ℕ)} {radius : ℕ}
    {multipliers : List (ℕ × ℕ)} (checked : tree.checkLeaf used visits radius multipliers = true) :
    tree.Sound used visits := by
  intro γ length times lipschitz origin contacted used_valid _ perm reaches _
  unfold checkLeaf at checked
  cases folded :
      suffixFold tree.contactOf (fun item => weight multipliers item.1) radius visits with
  | none => simp [folded] at checked
  | some sums =>
    obtain ⟨sx, sy⟩ := sums
    simp only [folded, decide_eq_true_eq] at checked
    obtain ⟨positive, reached⟩ := checked
    have owed := suffixFold_le tree.contactOf (fun item => weight multipliers item.1) lipschitz
      (fun item => times item.1 item.2) (Int.natCast_nonneg radius) visits sx sy 0 length folded
      reaches
    have origin_pairing : pairing (sx, sy) (γ 0) = 0 := by simp [pairing, origin]
    rw [origin_pairing, zero_add, sub_zero, sum_triples perm] at owed
    dsimp only at owed
    have grouped : (tree.leafValue used multipliers : ℝ) ≤
        (used.map fun rotation =>
          (weight multipliers rotation : ℝ) * pairing (tree.contactOf (rotation, 0))
              (γ (times rotation 0)) +
            (weight multipliers rotation : ℝ) * pairing (tree.contactOf (rotation, 1))
              (γ (times rotation 1)) +
            (weight multipliers rotation : ℝ) * pairing (tree.contactOf (rotation, 2))
              (γ (times rotation 2))).sum := by
      rw [leafValue, Int.cast_list_sum, List.map_map]
      apply sum_map_le
      intro rotation inside
      simp only [Function.comp, Int.cast_mul, Int.cast_natCast]
      have reached := (contacted rotation (used_valid rotation inside)).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at reached
      have weight_nonneg : (0 : ℝ) ≤ weight multipliers rotation := by positivity
      nlinarith [mul_le_mul_of_nonneg_left reached weight_nonneg]
    have radius_pos : (0 : ℝ) < radius := by exact_mod_cast positive
    have den_pos : (0 : ℝ) < tree.target.den := by exact_mod_cast tree.target.den_pos
    have reached_real : (tree.target.num : ℝ) * radius ≤
        tree.target.den * tree.leafValue used multipliers := by exact_mod_cast reached
    have target_eq : (tree.target : ℝ) = tree.target.num / tree.target.den := by
      exact_mod_cast (Rat.num_div_den tree.target).symm
    rw [target_eq, div_le_iff₀ den_pos]
    have value_le : (tree.leafValue used multipliers : ℝ) ≤ radius * length := by
      push_cast at owed
      linarith
    nlinarith [mul_le_mul_of_nonneg_left value_le den_pos.le]

theorem collectChildren_mem (used : List ℕ) :
    ∀ (orders : List (List (ℕ × ℕ))) (children : List RotationNode)
      {cuts : List (List ℕ × List (ℕ × ℕ))},
      tree.collectChildren used orders children = some cuts →
      ∀ visits ∈ orders, ∃ child ∈ children, ∃ childCuts,
        tree.collectNode used visits child = some childCuts ∧ childCuts ⊆ cuts
  | [], _, _, _ => by simp
  | _ :: _, [], _, collected => by simp [collectChildren] at collected
  | visits :: orders, child :: rest, cuts, collected => by
    unfold collectChildren at collected
    split at collected
    · next first later child_collected rest_collected =>
      cases collected
      intro other member
      rcases List.mem_cons.mp member with same | later_member
      · exact ⟨child, by simp, first, by rw [same]; exact child_collected,
          List.subset_append_left _ _⟩
      · obtain ⟨node, inside, nodeCuts, node_collected, subset⟩ :=
          collectChildren_mem used orders rest rest_collected other later_member
        exact ⟨node, List.mem_cons_of_mem _ inside, nodeCuts, node_collected,
          fun pair inside => List.mem_append_right _ (subset inside)⟩
    · simp at collected

theorem mem_triples {used : List ℕ} {item : ℕ × ℕ} (member : item ∈ triples used) :
    item.1 ∈ used ∧ item.2 < 3 := by
  simp only [triples, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨rotation, inside, same | same | same⟩ := member <;> subst same <;> simp [inside]

theorem nodup_triples : ∀ {used : List ℕ}, used.Nodup → (triples used).Nodup
  | [], _ => by simp [triples]
  | rotation :: rest, distinct => by
    rw [List.nodup_cons] at distinct
    have later : (triples rest).Nodup := nodup_triples distinct.2
    have fresh : ∀ edge, (rotation, edge) ∉ triples rest := fun edge member =>
      distinct.1 (mem_triples member).1
    have unfolded : triples (rotation :: rest) =
        (rotation, 0) :: (rotation, 1) :: (rotation, 2) :: triples rest := by
      simp [triples]
    rw [unfolded]
    simp [later, fresh]

theorem triples_insert {used : List ℕ} {visits : List (ℕ × ℕ)} (perm : visits.Perm (triples used))
    (rotation : ℕ) {first second third : ℕ} (first_small : first ≤ visits.length)
    (second_small : second ≤ visits.length + 1) (third_small : third ≤ visits.length + 2) :
    (((visits.insertIdx first (rotation, 0)).insertIdx second (rotation, 1)).insertIdx third
      (rotation, 2)).Perm (triples (rotation :: used)) := by
  have first_length := List.length_insertIdx_of_le_length first_small (rotation, 0)
  have second_length := List.length_insertIdx_of_le_length (i := second)
    (as := visits.insertIdx first (rotation, 0)) (by omega) (rotation, 1)
  have inserted :=
    (List.perm_insertIdx (rotation, 2)
        ((visits.insertIdx first (rotation, 0)).insertIdx second (rotation, 1)) (i := third)
        (by omega)).trans
      (((List.perm_insertIdx (rotation, 1) (visits.insertIdx first (rotation, 0)) (i := second)
        (by omega)).trans
        ((List.perm_insertIdx (rotation, 0) visits first_small).cons _)).cons _)
  refine inserted.trans ?_
  have reversed : [(rotation, 2), (rotation, 1), (rotation, 0)].Perm
      [(rotation, 0), (rotation, 1), (rotation, 2)] :=
    List.reverse_perm [(rotation, 0), (rotation, 1), (rotation, 2)]
  simpa [triples] using reversed.append perm

/-- A node whose cuts are sound is sound. -/
theorem collectNode_sound :
    ∀ (node : RotationNode) (used : List ℕ) (visits : List (ℕ × ℕ))
      {cuts : List (List ℕ × List (ℕ × ℕ))}, tree.collectNode used visits node = some cuts →
      (∀ pair ∈ cuts, tree.Sound pair.1 pair.2) → tree.Sound used visits
  | .leaf radius multipliers, used, visits, cuts, collected, _ => by
    unfold collectNode at collected
    split at collected
    · next checked => exact tree.leaf_sound checked
    · simp at collected
  | .branch rotation children, used, visits, cuts, collected, cuts_sound => by
    intro γ length times lipschitz origin contacted used_valid distinct perm reaches standard
    unfold collectNode at collected
    split at collected
    swap
    · simp at collected
    rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨rotation_valid, fresh⟩ := valid
    obtain ⟨contact_times, _⟩ := contacted rotation rotation_valid
    have meets := fun edge => (contact_times edge)
    obtain ⟨first, first_small, first_reaches⟩ :=
      reaches_insert (meets := fun item time => time = times item.1 item.2) (rotation, 0)
        (times rotation 0) rfl visits 0 length reaches (meets 0).1 (meets 0).2
    obtain ⟨second, second_small, second_reaches⟩ :=
      reaches_insert (meets := fun item time => time = times item.1 item.2) (rotation, 1)
        (times rotation 1) rfl _ 0 length first_reaches (meets 1).1 (meets 1).2
    obtain ⟨third, third_small, third_reaches⟩ :=
      reaches_insert (meets := fun item time => time = times item.1 item.2) (rotation, 2)
        (times rotation 2) rfl _ 0 length second_reaches (meets 2).1 (meets 2).2
    have first_length := List.length_insertIdx_of_le_length first_small (rotation, 0)
    have second_length := List.length_insertIdx_of_le_length (i := second)
      (as := visits.insertIdx first (rotation, 0)) second_small (rotation, 1)
    have first_member := mem_insertions (rotation, 0) visits first_small
    have second_member := mem_insertions (rotation, 1) _ second_small
    have third_member := mem_insertions (rotation, 2) _ third_small
    replace second_small : second ≤ visits.length + 1 := by omega
    replace third_small : third ≤ visits.length + 2 := by omega
    have child_valid : ∀ other ∈ rotation :: used, other < tree.headings.length := by
      intro other member
      rcases List.mem_cons.mp member with same | earlier
      · exact same ▸ rotation_valid
      · exact used_valid other earlier
    have child_distinct : (rotation :: used).Nodup := List.nodup_cons.mpr ⟨fresh, distinct⟩
    have child_perm := triples_insert perm rotation first_small second_small third_small
    have full_distinct := (nodup_triples child_distinct).perm child_perm.symm
    have full_valid : ∀ item ∈ ((visits.insertIdx first (rotation, 0)).insertIdx second
        (rotation, 1)).insertIdx third (rotation, 2),
        item.1 < tree.headings.length ∧ item.2 < 3 := by
      intro item inside
      obtain ⟨used_member, edge⟩ := mem_triples (child_perm.subset inside)
      exact ⟨child_valid _ used_member, edge⟩
    have second_sublist := List.sublist_insertIdx
      ((visits.insertIdx first (rotation, 0)).insertIdx second (rotation, 1)) third (rotation, 2)
    have first_sublist := (List.sublist_insertIdx
      (visits.insertIdx first (rotation, 0)) second (rotation, 1)).trans second_sublist
    have member : ((visits.insertIdx first (rotation, 0)).insertIdx second (rotation, 1)).insertIdx
        third (rotation, 2) ∈ tree.childOrders visits rotation := by
      unfold childOrders
      cases pruning : tree.pruning
      · simp only [Bool.false_eq_true, ite_false]
        exact List.mem_flatMap.mpr ⟨_, first_member,
          List.mem_flatMap.mpr ⟨_, second_member, third_member⟩⟩
      · have deque : ∀ order : List (ℕ × ℕ), order.Sublist
            (((visits.insertIdx first (rotation, 0)).insertIdx second (rotation, 1)).insertIdx
              third (rotation, 2)) →
            Reaches (fun item time => time = times item.1 item.2) 0 length order →
            tree.dequeOrdered order = true := fun order sublist order_reaches =>
          standard pruning order (full_distinct.sublist sublist)
            (fun item inside => full_valid item (sublist.subset inside)) order_reaches
        simp only [ite_true]
        exact List.mem_flatMap.mpr ⟨_,
          List.mem_filter.mpr ⟨first_member, deque _ first_sublist first_reaches⟩,
          List.mem_flatMap.mpr ⟨_,
            List.mem_filter.mpr ⟨second_member, deque _ second_sublist second_reaches⟩,
            List.mem_filter.mpr ⟨third_member, deque _ (List.Sublist.refl _) third_reaches⟩⟩⟩
    obtain ⟨node, node_member, nodeCuts, node_collected, subset⟩ :=
      tree.collectChildren_mem _ _ children collected _ member
    exact collectNode_sound node _ _ node_collected
      (fun pair inside => cuts_sound pair (subset inside)) lipschitz origin contacted
      child_valid child_distinct child_perm third_reaches standard
  | .cut, used, visits, cuts, collected, cuts_sound => by
    unfold collectNode at collected
    cases collected
    exact cuts_sound _ (List.mem_singleton_self _)
termination_by node => node
decreasing_by
  have smaller := List.sizeOf_lt_of_mem node_member
  simp only [RotationNode.branch.sizeOf_spec]
  omega

/-- The rotation at a branch node, defaulting to zero otherwise. -/
def rootRotation : RotationNode → ℕ
  | .branch rotation _ => rotation
  | _ => 0

/-- When edge 0 of the first rotation is met before its edge 2, one of the
three root children applies. -/
theorem root_bound {cuts : List (List ℕ × List (ℕ × ℕ))}
    (cuts_sound : ∀ pair ∈ cuts, tree.Sound pair.1 pair.2) {γ : ℝ → ℂ} {length : ℝ}
    {times : ℕ → ℕ → ℝ} (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    (contacted : tree.Contacted γ length times)
    (standard : tree.pruning = true → tree.Standard length times) :
    ∀ root : RotationNode, tree.collectRoot root = some cuts →
      rootRotation root < tree.headings.length ∧
        (times (rootRotation root) 0 ≤ times (rootRotation root) 2 →
          (tree.target : ℝ) ≤ length)
  | .branch rotation [first, second, third], collected => by
    simp only [collectRoot] at collected
    split at collected
    swap
    · simp at collected
    rename_i rotation_valid
    split at collected
    swap
    · simp at collected
    rename_i firstCuts secondCuts thirdCuts first_collected second_collected third_collected
    cases collected
    refine ⟨rotation_valid, fun ordered => ?_⟩
    obtain ⟨within, _⟩ := contacted rotation rotation_valid
    have used_valid : ∀ other ∈ [rotation], other < tree.headings.length := by
      simpa using rotation_valid
    have single : triples [rotation] = [(rotation, 0), (rotation, 1), (rotation, 2)] := by
      simp [triples]
    have sound := fun node visits nodeCuts
        (node_collected : tree.collectNode [rotation] visits node = some nodeCuts)
        (inside : ∀ pair ∈ nodeCuts, pair ∈ firstCuts ++ secondCuts ++ thirdCuts) perm reaches =>
      tree.collectNode_sound node [rotation] visits node_collected
        (fun pair member => cuts_sound pair (inside pair member)) lipschitz origin contacted
        used_valid (List.nodup_singleton rotation) perm reaches standard
    rcases le_total (times rotation 1) (times rotation 0) with middle_first | edge_zero_first
    · refine sound first _ _ first_collected (fun pair member => by simp [member])
        (by rw [single]; exact List.Perm.swap _ _ _) ?_
      exact ⟨_, (within 1).1, rfl, _, middle_first, rfl, _, ordered, rfl, (within 2).2⟩
    rcases le_total (times rotation 1) (times rotation 2) with middle_second | middle_last
    · refine sound third _ _ third_collected (fun pair member => by simp [member])
        (by rw [single]) ?_
      exact ⟨_, (within 0).1, rfl, _, edge_zero_first, rfl, _, middle_second, rfl, (within 2).2⟩
    · refine sound second _ _ second_collected (fun pair member => by simp [member])
        (by rw [single]; exact (List.Perm.swap _ _ _).cons _) ?_
      exact ⟨_, (within 0).1, rfl, _, ordered, rfl, _, middle_last, rfl, (within 1).2⟩
  | .leaf _ _, collected => by simp [collectRoot] at collected
  | .cut, collected => by simp [collectRoot] at collected
  | .branch _ [], collected => by simp [collectRoot] at collected
  | .branch _ [_], collected => by simp [collectRoot] at collected
  | .branch _ [_, _], collected => by simp [collectRoot] at collected
  | .branch _ (_ :: _ :: _ :: _ :: _), collected => by simp [collectRoot] at collected

/-- Walking the plan backwards meets the same contact points. -/
theorem contacted_reverse {γ : ℝ → ℂ} {length : ℝ} {times : ℕ → ℕ → ℝ}
    (contacted : tree.Contacted γ length times) :
    tree.Contacted (fun time => γ (length - time) - γ length) length
      (fun rotation edge => length - times rotation edge) := by
  intro rotation rotation_valid
  obtain ⟨within, reached⟩ := contacted rotation rotation_valid
  refine ⟨fun edge => ⟨by linarith [(within edge).2], by linarith [(within edge).1]⟩, ?_⟩
  have cancel := contact_sum (tree.heading rotation) tree.heightNum tree.heightDen
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at cancel
  have cancel_x : (((tree.heading rotation).contact tree.heightNum tree.heightDen 0).1 : ℝ) +
      ((tree.heading rotation).contact tree.heightNum tree.heightDen 1).1 +
      ((tree.heading rotation).contact tree.heightNum tree.heightDen 2).1 = 0 := by
    exact_mod_cast cancel.1
  have cancel_y : (((tree.heading rotation).contact tree.heightNum tree.heightDen 0).2 : ℝ) +
      ((tree.heading rotation).contact tree.heightNum tree.heightDen 1).2 +
      ((tree.heading rotation).contact tree.heightNum tree.heightDen 2).2 = 0 := by
    exact_mod_cast cancel.2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_sub_cancel, pairing,
    contactOf, Complex.sub_re, Complex.sub_im] at reached ⊢
  linear_combination reached + (γ length).re * cancel_x + (γ length).im * cancel_y

theorem reverse_lipschitz {γ : ℝ → ℂ} (lipschitz : LipschitzWith 1 γ) (length : ℝ) :
    LipschitzWith 1 (fun time => γ (length - time) - γ length) := by
  refine LipschitzWith.of_dist_le_mul fun first second => ?_
  simp only [dist_sub_right, NNReal.coe_one, one_mul]
  calc dist (γ (length - first)) (γ (length - second))
      ≤ dist (length - first) (length - second) := by
        simpa using lipschitz.dist_le_mul (length - first) (length - second)
    _ = dist first second := by
        rw [Real.dist_eq, Real.dist_eq, show length - first - (length - second) =
          -(first - second) by ring, abs_neg]

/-- An escaping plan has contact times for every rotation of the tree. -/
theorem contacted_of_escapes (context : tree.checkContext = true)
    (below : (tree.heightNum : ℝ) / tree.heightDen ≤ height) {γ : ℝ → ℂ} {length : ℝ}
    (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0) (escapes : Escapes γ length) :
    ∃ times, tree.Contacted γ length times := by
  simp only [checkContext, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at context
  obtain ⟨⟨H_pos, K_pos⟩, all_valid⟩ := context
  have each : ∀ rotation, ∃ times : ℕ → ℝ, rotation < tree.headings.length →
      (∀ edge, times edge ∈ Set.Icc 0 length) ∧
        (tree.offset rotation : ℝ) ≤ ∑ edge ∈ Finset.range 3,
          pairing (tree.contactOf (rotation, edge)) (γ (times edge)) := by
    intro rotation
    by_cases rotation_valid : rotation < tree.headings.length
    · have valid : (tree.heading rotation).valid = true := by
        simp only [heading, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem rotation_valid,
          Option.getD_some]
        exact all_valid _ (List.getElem_mem rotation_valid)
      obtain ⟨times, within, reached⟩ :=
        escape_contacts H_pos K_pos below valid lipschitz.continuous origin escapes
      refine ⟨times, fun _ => ⟨within, ?_⟩⟩
      simp only [offset, contactOf]
      push_cast
      exact reached
    · exact ⟨fun _ => 0, fun inside => absurd inside rotation_valid⟩
  choose times chosen using each
  exact ⟨times, fun rotation rotation_valid => chosen rotation rotation_valid⟩

/-- A checked root bounds every plan whose contacts it covers, walked either way. -/
theorem target_le_of_contacted {cuts : List (List ℕ × List (ℕ × ℕ))}
    (cuts_sound : ∀ pair ∈ cuts, tree.Sound pair.1 pair.2) {root : RotationNode}
    (collected : tree.collectRoot root = some cuts) {γ : ℝ → ℂ} {length : ℝ}
    {times : ℕ → ℕ → ℝ} (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0)
    (contacted : tree.Contacted γ length times)
    (forward : tree.pruning = true → tree.Standard length times)
    (backward : tree.pruning = true →
      tree.Standard length fun rotation edge => length - times rotation edge) :
    (tree.target : ℝ) ≤ length := by
  obtain ⟨_, ahead⟩ :=
    tree.root_bound cuts_sound lipschitz origin contacted forward root collected
  rcases le_or_gt (times (rootRotation root) 0) (times (rootRotation root) 2)
    with ordered | reversed
  · exact ahead ordered
  · obtain ⟨_, behind⟩ := tree.root_bound cuts_sound (reverse_lipschitz lipschitz length)
      (by simp) (tree.contacted_reverse contacted) backward root collected
    exact behind (by linarith)

/-- A checked root, given its cuts, bounds Bellman's constant; a
pruning tree also needs `DequeHypothesis`. -/
theorem target_le_of_collectRoot (context : tree.checkContext = true)
    (below : (tree.heightNum : ℝ) / tree.heightDen ≤ height)
    {cuts : List (List ℕ × List (ℕ × ℕ))}
    (cuts_sound : ∀ pair ∈ cuts, tree.Sound pair.1 pair.2) {root : RotationNode}
    (collected : tree.collectRoot root = some cuts)
    (deque : tree.pruning = true → tree.DequeHypothesis := by
      exact fun pruning => absurd pruning (by decide)) :
    (tree.target : ℝ) ≤ bellmanConstant := by
  refine le_csInf ⟨2, by norm_num, escapeLength_two⟩ ?_
  rintro length ⟨_, γ, lipschitz, origin, escapes⟩
  cases pruning : tree.pruning
  · have unpruned : ∀ {claim : Prop}, tree.pruning = true → claim := fun pruned =>
      absurd (pruning.symm.trans pruned) (by decide)
    obtain ⟨times, contacted⟩ := tree.contacted_of_escapes context below lipschitz origin escapes
    exact tree.target_le_of_contacted cuts_sound collected lipschitz origin contacted unpruned
      unpruned
  · refine le_of_forall_pos_le_add fun slack positive => ?_
    obtain ⟨standard, standardLength, times, standard_lipschitz, standard_origin, shorter,
      contacted, forward, backward⟩ := deque pruning lipschitz origin escapes slack positive
    have bound := tree.target_le_of_contacted cuts_sound collected standard_lipschitz
      standard_origin contacted (fun _ => forward) fun _ => backward
    linarith

theorem target_le_bellmanConstant (checked : tree.check = true)
    (below : (tree.heightNum : ℝ) / tree.heightDen ≤ height)
    (deque : tree.pruning = true → tree.DequeHypothesis := by
      exact fun pruning => absurd pruning (by decide)) :
    (tree.target : ℝ) ≤ bellmanConstant := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact tree.target_le_of_collectRoot checked.1 below (cuts := []) (by simp) checked.2 deque

end RotationTree

/-! ### The rational height -/

/-- Rational height used by the generated trees, just below `tan 80° / 2`. -/
def gibbsHeight : ℚ := 2835640909 / 1000000000

theorem gibbsHeight_le : (gibbsHeight : ℝ) ≤ height := by
  have sine_small : sin10 < 1736481776671 / 10000000000000 := by
    -- `4s³ − 3s + 1/2` vanishes at `sin 10°` and decreases on `[0, 1/2]`.
    have below_angle : sin10 < π / 18 := Real.sin_lt (by positivity)
    have pi_bound := Real.pi_lt_d2
    have cubic := triple_sin
    have positive := sin10_pos
    have small : sin10 < 7 / 40 := by linarith
    obtain ⟨bound, bound_def⟩ : ∃ bound : ℝ, bound = 1736481776671 / 10000000000000 :=
      ⟨_, rfl⟩
    rw [← bound_def]
    have decreasing : 4 * (sin10 ^ 2 + sin10 * bound + bound ^ 2) - 3 < 0 := by
      rw [bound_def]; nlinarith
    have factored : (sin10 - bound) * (4 * (sin10 ^ 2 + sin10 * bound + bound ^ 2) - 3) =
        (4 * sin10 ^ 3 - 3 * sin10) - (4 * bound ^ 3 - 3 * bound) := by ring
    have at_bound : 4 * bound ^ 3 - 3 * bound < -1 / 2 := by rw [bound_def]; norm_num
    by_contra too_big
    push Not at too_big
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr too_big) decreasing.le
    linarith
  have positive := sin10_pos
  have cosine := two_height_mul
  have unit := pythagoras
  have cosine_pos := cos10_pos
  unfold gibbsHeight
  push_cast
  by_contra too_high
  push Not at too_high
  nlinarith [mul_lt_mul_of_pos_right too_high (mul_pos positive (by norm_num : (0:ℝ) < 2))]

end BellmanForest
