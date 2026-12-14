/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Cocycle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Winding numbers of closed lattice walks and simple lattice polygons

* `winding w z`: the winding number of a closed walk `w` around the unit square with lower-left
  corner `z`, counted by signed crossings of an upward vertical half-line.
* `winding_eq_of_adj`, `winding_eq_of_walk`: the winding number is constant along walks avoiding
  the closed walk; `winding_eq_zero_of_notMem_Icc`: it vanishes outside every box containing the
  closed walk.
* `exists_winding_of_isCycle`: the Jordan theorem for simple lattice polygons, with orientation.

The general sums `crossSum` and `walkNet` over walks that need not be closed are used by later
files to evaluate winding numbers of explicit closed walks.
-/

@[expose] public section

namespace AhlbergHoffman.Planar

open SimpleGraph

/-- Signed crossings of a walk with the upward vertical half-line from the centre of the unit
square with lower-left corner `z`. -/
def crossSum {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (z : ℤ × ℤ) : ℤ :=
  (w.darts.map fun d => crossing d.fst d.snd z).sum

/-- The winding number of a closed walk around the unit square with lower-left corner `z`. For a
vertex `z` off the walk, the four unit squares at `z` have the same winding number. -/
def winding {u : ℤ × ℤ} (w : squareLattice.Walk u u) (z : ℤ × ℤ) : ℤ :=
  (w.darts.map fun d => crossing d.fst d.snd z).sum

/-- Net number of traversals of the directed edge `x → y` by a walk. -/
def walkNet {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (x y : ℤ × ℤ) : ℤ :=
  (w.darts.map fun d => stepNet x y d.fst d.snd).sum

theorem winding_eq_crossSum {u : ℤ × ℤ} (w : squareLattice.Walk u u) (z : ℤ × ℤ) :
    winding w z = crossSum w z := rfl

@[simp] theorem crossSum_nil {u : ℤ × ℤ} (z : ℤ × ℤ) :
    crossSum (Walk.nil : squareLattice.Walk u u) z = 0 := rfl

@[simp] theorem crossSum_cons {u v w : ℤ × ℤ} (h : squareLattice.Adj u v)
    (p : squareLattice.Walk v w) (z : ℤ × ℤ) :
    crossSum (Walk.cons h p) z = crossing u v z + crossSum p z := by
  simp [crossSum]

@[simp] theorem walkNet_nil {u : ℤ × ℤ} (x y : ℤ × ℤ) :
    walkNet (Walk.nil : squareLattice.Walk u u) x y = 0 := rfl

@[simp] theorem walkNet_cons {u v w : ℤ × ℤ} (h : squareLattice.Adj u v)
    (p : squareLattice.Walk v w) (x y : ℤ × ℤ) :
    walkNet (Walk.cons h p) x y = stepNet x y u v + walkNet p x y := by
  simp [walkNet]

theorem crossSum_append {u v w : ℤ × ℤ} (p : squareLattice.Walk u v)
    (q : squareLattice.Walk v w) (z : ℤ × ℤ) :
    crossSum (p.append q) z = crossSum p z + crossSum q z := by
  simp [crossSum, Walk.darts_append]

theorem crossSum_reverse {u v : ℤ × ℤ} (p : squareLattice.Walk u v) (z : ℤ × ℤ) :
    crossSum p.reverse z = - crossSum p z := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.reverse_cons, crossSum_append, ih, crossSum_cons, crossSum_nil, crossSum_cons,
      crossing_swap]
    ring

theorem crossSum_copy {u v u' v' : ℤ × ℤ} (p : squareLattice.Walk u v) (hu : u = u')
    (hv : v = v') (z : ℤ × ℤ) : crossSum (p.copy hu hv) z = crossSum p z := by
  subst hu hv; rfl

theorem crossSum_eq_zero_of_forall {u v : ℤ × ℤ} (w : squareLattice.Walk u v) {z : ℤ × ℤ}
    (h : ∀ d ∈ w.darts, crossing d.fst d.snd z = 0) : crossSum w z = 0 := by
  unfold crossSum
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  exact h d hd

/-- A walk with no vertex in column `z.1`, or none in column `z.1 + 1`, or none above height
`z.2`, does not cross the half-line above `z`. -/
theorem crossSum_eq_zero_of_support {u v : ℤ × ℤ} (w : squareLattice.Walk u v) {z : ℤ × ℤ}
    (h : (∀ x ∈ w.support, x.1 ≠ z.1) ∨ (∀ x ∈ w.support, x.1 ≠ z.1 + 1) ∨
      (∀ x ∈ w.support, x.2 ≤ z.2)) : crossSum w z = 0 := by
  apply crossSum_eq_zero_of_forall
  intro d hd
  have hf := Walk.dart_fst_mem_support_of_mem_darts _ hd
  have hs := Walk.dart_snd_mem_support_of_mem_darts _ hd
  unfold crossing
  rcases h with h | h | h
  · have h1 := h _ hf; have h2 := h _ hs; split_ifs <;> omega
  · have h1 := h _ hf; have h2 := h _ hs; split_ifs <;> omega
  · have h1 := h _ hf; split_ifs <;> omega

theorem crossSum_vWalk (x y₁ y₂ : ℤ) (z : ℤ × ℤ) : crossSum (vWalk x y₁ y₂) z = 0 := by
  apply crossSum_eq_zero_of_forall
  intro d hd
  apply crossing_eq_zero_of_fst_eq
  rw [(mem_support_vWalk (Walk.dart_fst_mem_support_of_mem_darts _ hd)).1,
    (mem_support_vWalk (Walk.dart_snd_mem_support_of_mem_darts _ hd)).1]

theorem crossSum_hWalk_of_le (y x₁ x₂ : ℤ) {z : ℤ × ℤ} (hz : y ≤ z.2) :
    crossSum (hWalk y x₁ x₂) z = 0 := by
  apply crossSum_eq_zero_of_forall
  intro d hd
  apply crossing_eq_zero_of_snd_le
  rw [(mem_support_hWalk (Walk.dart_fst_mem_support_of_mem_darts _ hd)).1]
  exact hz

/-- Telescoping along a walk. -/
theorem sum_darts_sub {u v : ℤ × ℤ} (f : ℤ × ℤ → ℤ) (w : squareLattice.Walk u v) :
    (w.darts.map fun d => f d.fst - f d.snd).sum = f u - f v := by
  induction w with
  | nil => simp
  | cons h p ih => simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]; ring

theorem crossSum_sub_up {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (z : ℤ × ℤ) :
    crossSum w z - crossSum w (z + (0, 1)) = walkNet w (z + (1, 1)) (z + (0, 1)) := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    rw [crossSum_cons, crossSum_cons, walkNet_cons, ← ih, ← crossing_sub_up]
    ring

theorem crossSum_sub_right {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (z : ℤ × ℤ) :
    crossSum w z - crossSum w (z + (1, 0)) =
      colAbove z u - colAbove z v + walkNet w (z + (1, 0)) (z + (1, 1)) := by
  induction w with
  | nil => simp
  | @cons a b c h p ih =>
    rw [crossSum_cons, crossSum_cons, walkNet_cons]
    have := crossing_sub_right h z
    linarith

theorem walkNet_swap {u v : ℤ × ℤ} (w : squareLattice.Walk u v) (x y : ℤ × ℤ) :
    walkNet w x y = - walkNet w y x := by
  induction w with
  | nil => simp
  | cons h p ih => rw [walkNet_cons, walkNet_cons, ih, stepNet_swap]; ring

theorem walkNet_eq_zero_of_notMem {u v : ℤ × ℤ} {w : squareLattice.Walk u v} {x : ℤ × ℤ}
    (hx : x ∉ w.support) (y : ℤ × ℤ) : walkNet w x y = 0 := by
  unfold walkNet
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
  apply stepNet_eq_zero_of_ne
  · rintro rfl; exact hx (Walk.dart_fst_mem_support_of_mem_darts _ hd)
  · rintro rfl; exact hx (Walk.dart_snd_mem_support_of_mem_darts _ hd)

theorem isWindingPair_winding {u : ℤ × ℤ} (w : squareLattice.Walk u u) :
    IsWindingPair (winding w) (walkNet w) where
  up z := crossSum_sub_up w z
  right z := by
    have := crossSum_sub_right w z
    rw [sub_self, zero_add] at this
    exact this
  antisymm x y := walkNet_swap w x y

theorem winding_eq_of_adj {u : ℤ × ℤ} (w : squareLattice.Walk u u) {y z : ℤ × ℤ}
    (hy : y ∉ w.support) (hz : z ∉ w.support) (hyz : squareLattice.Adj y z) :
    winding w y = winding w z :=
  (isWindingPair_winding w).eq_of_adj (fun _ => walkNet_eq_zero_of_notMem hy _)
    (fun _ => walkNet_eq_zero_of_notMem hz _) hyz

theorem winding_eq_of_walk {u y z : ℤ × ℤ} (w : squareLattice.Walk u u)
    (p : squareLattice.Walk y z) (hp : ∀ v ∈ p.support, v ∉ w.support) :
    winding w y = winding w z :=
  (isWindingPair_winding w).eq_of_walk p fun v hv _ => walkNet_eq_zero_of_notMem (hp v hv) _

/-- The crossing count of a walk lying strictly above a horizontal line is a difference of
half-plane indicators at its endpoints. -/
theorem crossSum_eq_colRight_sub {u v : ℤ × ℤ} (w : squareLattice.Walk u v) {z : ℤ × ℤ}
    (h : ∀ x ∈ w.support, z.2 < x.2) : crossSum w z = colRight z u - colRight z v := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [crossSum_cons, ih (fun x hx => h x (by simp [hx])),
      crossing_eq_colRight_sub hab (h a (by simp))]
    ring

theorem winding_eq_zero_of_notMem_Icc {u : ℤ × ℤ} (w : squareLattice.Walk u u) {a b z : ℤ × ℤ}
    (hw : ∀ v ∈ w.support, v ∈ Set.Icc a b) (hz : z ∉ Set.Icc a b) : winding w z = 0 := by
  rw [winding_eq_crossSum]
  simp only [Set.mem_Icc, Prod.le_def, not_and_or, not_le] at hz hw
  rcases hz with (hz | hz) | (hz | hz)
  · exact crossSum_eq_zero_of_support w (Or.inl fun x hx => by have := hw x hx; omega)
  · rw [crossSum_eq_colRight_sub w fun x hx => by have := hw x hx; omega]; ring
  · exact crossSum_eq_zero_of_support w (Or.inl fun x hx => by have := hw x hx; omega)
  · exact crossSum_eq_zero_of_support w (Or.inr (Or.inr fun x hx => by have := hw x hx; omega))

/-! ### Simple lattice polygons -/

theorem list_sum_map_sub {α : Type*} (L : List α) (f g : α → ℤ) :
    (L.map fun a => f a - g a).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_ite_eq_of_nodup {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup) (t : α) :
    (L.map fun e => if e = t then (1 : ℤ) else 0).sum = if t ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons, ih hL.2]
    by_cases hx : x = t
    · subst hx; simp [hL.1]
    · simp [hx, Ne.symm hx]

section Cycle

variable {u : ℤ × ℤ} {c : squareLattice.Walk u u}

theorem IsCycle.nodup_map_snd_darts (hc : c.IsCycle) : (c.darts.map (·.snd)).Nodup := by
  rw [Walk.map_snd_darts]; exact hc.support_nodup

theorem IsCycle.nodup_map_fst_darts (hc : c.IsCycle) : (c.darts.map (·.fst)).Nodup := by
  have h := hc.reverse.support_nodup
  rw [← Walk.map_snd_darts, Walk.darts_reverse, List.map_reverse, List.map_map,
    List.nodup_reverse] at h
  convert h using 2
  funext d
  rfl

theorem IsCycle.nodup_map_toProd_darts (hc : c.IsCycle) :
    (c.darts.map (·.toProd)).Nodup := by
  apply List.Nodup.of_map Prod.snd
  rw [List.map_map]
  exact IsCycle.nodup_map_snd_darts hc

theorem IsCycle.eq_of_mem_snd (hc : c.IsCycle) {a a' b : ℤ × ℤ}
    (h : (a, b) ∈ c.darts.map (·.toProd)) (h' : (a', b) ∈ c.darts.map (·.toProd)) : a = a' := by
  obtain ⟨d, hd, hde⟩ := List.mem_map.1 h
  obtain ⟨d', hd', hde'⟩ := List.mem_map.1 h'
  have : d = d' := List.inj_on_of_nodup_map (f := fun d : squareLattice.Dart => d.snd)
    (IsCycle.nodup_map_snd_darts hc) hd hd' (by
      show d.toProd.2 = d'.toProd.2; rw [hde, hde'])
  subst this
  rw [hde] at hde'
  exact (Prod.mk.inj hde').1

theorem IsCycle.eq_of_mem_fst (hc : c.IsCycle) {b x x' : ℤ × ℤ}
    (h : (b, x) ∈ c.darts.map (·.toProd)) (h' : (b, x') ∈ c.darts.map (·.toProd)) : x = x' := by
  obtain ⟨d, hd, hde⟩ := List.mem_map.1 h
  obtain ⟨d', hd', hde'⟩ := List.mem_map.1 h'
  have : d = d' := List.inj_on_of_nodup_map (f := fun d : squareLattice.Dart => d.fst)
    (IsCycle.nodup_map_fst_darts hc) hd hd' (by
      show d.toProd.1 = d'.toProd.1; rw [hde, hde'])
  subst this
  rw [hde] at hde'
  exact (Prod.mk.inj hde').2

theorem IsCycle.ne_of_mem (hc : c.IsCycle) {a b x : ℤ × ℤ}
    (h : (a, b) ∈ c.darts.map (·.toProd)) (h' : (b, x) ∈ c.darts.map (·.toProd)) : a ≠ x := by
  rintro rfl
  obtain ⟨d, hd, hde⟩ := List.mem_map.1 h
  obtain ⟨d', hd', hde'⟩ := List.mem_map.1 h'
  have hedge : d.edge = d'.edge := by
    rw [Dart.edge, Dart.edge, hde, hde']; exact Sym2.eq_swap
  have : d = d' := List.inj_on_of_nodup_map hc.edges_nodup hd hd' hedge
  subst this
  rw [hde] at hde'
  have hab : a = b := (Prod.mk.inj hde').1
  exact d.adj.ne (by rw [show d.fst = a from congrArg Prod.fst hde,
    show d.snd = b from congrArg Prod.snd hde, hab])

theorem IsCycle.walkNet_eq (hc : c.IsCycle) (x y : ℤ × ℤ) :
    walkNet c x y = (if (x, y) ∈ c.darts.map (·.toProd) then 1 else 0) -
      (if (y, x) ∈ c.darts.map (·.toProd) then 1 else 0) := by
  have hL := IsCycle.nodup_map_toProd_darts hc
  rw [← sum_map_ite_eq_of_nodup hL, ← sum_map_ite_eq_of_nodup hL, List.map_map, List.map_map,
    walkNet, ← list_sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, stepNet, Prod.ext_iff]

/-- In a cycle, a vertex with incoming step from `a` and outgoing step to `c'` turns once. -/
theorem IsCycle.walkNet_unitVec (hc : c.IsCycle) {a b c' : ℤ × ℤ}
    (h : (a, b) ∈ c.darts.map (·.toProd)) (h' : (b, c') ∈ c.darts.map (·.toProd)) (i : Fin 4) :
    walkNet c b (b + unitVec i) =
      (if i = dirIndex (c' - b) then 1 else 0) - (if i = dirIndex (a - b) then 1 else 0) := by
  have hbc : squareLattice.Adj b c' := by
    obtain ⟨d, -, hde⟩ := List.mem_map.1 h'
    have := d.adj; rwa [show d.fst = b from congrArg Prod.fst hde,
      show d.snd = c' from congrArg Prod.snd hde] at this
  have hab : squareLattice.Adj b a := by
    obtain ⟨d, -, hde⟩ := List.mem_map.1 h
    have := d.adj; rw [show d.fst = a from congrArg Prod.fst hde,
      show d.snd = b from congrArg Prod.snd hde] at this; exact this.symm
  have key : ∀ y : ℤ × ℤ, squareLattice.Adj b y → (b + unitVec i = y ↔ i = dirIndex (y - b)) := by
    intro y hy
    constructor
    · rintro rfl; rw [add_sub_cancel_left, dirIndex_unitVec]
    · rintro rfl; rw [unitVec_dirIndex_sub hy]; exact add_sub_cancel b y
  rw [IsCycle.walkNet_eq hc]
  congr 1
  · by_cases hi : i = dirIndex (c' - b)
    · rw [ite_eq_left hi, ite_eq_left]; rw [(key c' hbc).2 hi]; exact h'
    · rw [ite_eq_right hi, ite_eq_right]
      intro hm
      exact hi ((key c' hbc).1 (IsCycle.eq_of_mem_fst hc hm h'))
  · by_cases hi : i = dirIndex (a - b)
    · rw [ite_eq_left hi, ite_eq_left]; rw [(key a hab).2 hi]; exact h
    · rw [ite_eq_right hi, ite_eq_right]
      intro hm
      exact hi ((key a hab).1 (IsCycle.eq_of_mem_snd hc hm h))

/-- The left squares of two consecutive steps of a cycle have the same winding number. -/
theorem IsCycle.winding_leftFace_eq (hc : c.IsCycle) {a b c' : ℤ × ℤ}
    (h : (a, b) ∈ c.darts.map (·.toProd)) (h' : (b, c') ∈ c.darts.map (·.toProd)) :
    winding c (leftFace a b) = winding c (leftFace b c') := by
  have hab : squareLattice.Adj a b := by
    obtain ⟨d, -, hde⟩ := List.mem_map.1 h
    have := d.adj; rwa [show d.fst = a from congrArg Prod.fst hde,
      show d.snd = b from congrArg Prod.snd hde] at this
  have hne : dirIndex (a - b) ≠ dirIndex (c' - b) := by
    intro he
    have hbc : squareLattice.Adj b c' := by
      obtain ⟨d, -, hde⟩ := List.mem_map.1 h'
      have := d.adj; rwa [show d.fst = b from congrArg Prod.fst hde,
        show d.snd = c' from congrArg Prod.snd hde] at this
    exact IsCycle.ne_of_mem hc h h' (eq_of_dirIndex_sub_eq hab.symm hbc he)
  rw [leftFace, leftFace, face_dirIndex_sub_sub_one hab,
    (isWindingPair_winding c).face_eq_of_turn hne (IsCycle.walkNet_unitVec hc h h')]
  rw [ite_eq_left]
  · ring
  · by_cases he : dirIndex (a - b) - 1 = dirIndex (c' - b)
    · exact Or.inl he
    · right
      revert he hne
      generalize dirIndex (a - b) = α
      generalize dirIndex (c' - b) = γ
      intro hne he
      revert α γ; simp only [Fin.sbtw_iff]; decide

/-- Every function on a finite list is bounded above. -/
theorem exists_bound_list {α : Type*} (L : List α) (f : α → ℤ) : ∃ M, ∀ x ∈ L, f x < M := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (f a + 1), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hM x hx) (le_max_left _ _)

theorem isChain_forall_eq {α β : Type*} {R : α → α → Prop} {f : α → β} :
    ∀ {l : List α}, l.IsChain R → (∀ x ∈ l, ∀ y ∈ l, R x y → f x = f y) →
      ∀ x ∈ l, ∀ y ∈ l, f x = f y
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: l, hl, hf => by
    rw [List.isChain_cons_cons] at hl
    have ih := isChain_forall_eq hl.2
      (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hab : f a = f b := hf a (by simp) b (by simp) hl.1
    have key : ∀ x ∈ a :: b :: l, f x = f b := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hab
      · exact ih x hx b (by simp)
    intro x hx y hy
    rw [key x hx, key y hy]

/-- Jordan theorem for simple lattice polygons, with orientation. There is `k ∈ {0, 1}` (`1` for
counterclockwise) such that every vertex off the polygon has winding number `k` or `k - 1`, and a
neighbour `y` off the polygon of a polygon vertex `b`, entered from `a` and left towards `c`, has
winding number `k` if it lies strictly to the left (counterclockwise from `c - b` to `a - b`) and
`k - 1` otherwise. -/
theorem exists_winding_of_isCycle {u : ℤ × ℤ} {w : squareLattice.Walk u u} (hw : w.IsCycle) :
    ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ (∀ z ∉ w.support, winding w z = k ∨ winding w z = k - 1) ∧
      ∀ a b c y : ℤ × ℤ, (a, b) ∈ w.darts.map (·.toProd) → (b, c) ∈ w.darts.map (·.toProd) →
        squareLattice.Adj b y → y ∉ w.support →
          winding w y = if CcwSBtw (c - b) (y - b) (a - b) then k else k - 1 := by
  -- the common value of the left squares
  have hne : w.darts ≠ [] := by
    intro h
    apply hw.not_nil
    rw [← Walk.length_eq_zero_iff, ← Walk.length_darts, h, List.length_nil]
  obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil _ hne
  have hconst : ∀ d ∈ w.darts, winding w (leftFace d.fst d.snd) =
      winding w (leftFace d₀.fst d₀.snd) := by
    intro d hd
    refine isChain_forall_eq (f := fun d : squareLattice.Dart => winding w (leftFace d.fst d.snd))
      (Walk.isChain_dartAdj_darts w) ?_ d hd d₀ hd₀
    intro x hx y hy hxy
    have hxy' : x.snd = y.fst := hxy
    have hm : ∀ d ∈ w.darts, (d.fst, d.snd) ∈ w.darts.map (·.toProd) :=
      fun d hd => List.mem_map.2 ⟨d, hd, rfl⟩
    have hy' : (x.snd, y.snd) ∈ w.darts.map (·.toProd) := by rw [hxy']; exact hm y hy
    have h1 := IsCycle.winding_leftFace_eq hw (hm x hx) hy'
    exact h1.trans (by rw [hxy'])
  obtain ⟨k, hk⟩ : ∃ k, winding w (leftFace d₀.fst d₀.snd) = k := ⟨_, rfl⟩
  rw [hk] at hconst
  have hkey : ∀ a b c y : ℤ × ℤ, (a, b) ∈ w.darts.map (·.toProd) →
      (b, c) ∈ w.darts.map (·.toProd) → squareLattice.Adj b y → y ∉ w.support →
        winding w y = if CcwSBtw (c - b) (y - b) (a - b) then k else k - 1 := by
    intro a b c y h h' hby hy
    have hab : squareLattice.Adj a b := by
      obtain ⟨d, -, hde⟩ := List.mem_map.1 h
      have := d.adj; rwa [show d.fst = a from congrArg Prod.fst hde,
        show d.snd = b from congrArg Prod.snd hde] at this
    have hbc : squareLattice.Adj b c := by
      obtain ⟨d, -, hde⟩ := List.mem_map.1 h'
      have := d.adj; rwa [show d.fst = b from congrArg Prod.fst hde,
        show d.snd = c from congrArg Prod.snd hde] at this
    have hne : dirIndex (a - b) ≠ dirIndex (c - b) := fun he =>
      IsCycle.ne_of_mem hw h h' (eq_of_dirIndex_sub_eq hab.symm hbc he)
    have hP := isWindingPair_winding w
    have hy' : y = b + unitVec (dirIndex (y - b)) := by
      rw [unitVec_dirIndex_sub hby]; exact (add_sub_cancel b y).symm
    have hval : winding w y = winding w (face b (dirIndex (y - b))) := by
      conv_lhs => rw [hy']
      apply hP.eq_face_of_untouched
      intro i
      rw [← hy']
      exact walkNet_eq_zero_of_notMem hy _
    have hkb : winding w (face b (dirIndex (c - b))) = k := by
      obtain ⟨d, hd, hde⟩ := List.mem_map.1 h'
      have := hconst d hd
      rw [show d.fst = b from congrArg Prod.fst hde,
        show d.snd = c from congrArg Prod.snd hde] at this
      exact this
    rw [hval, hP.face_eq_of_turn hne (IsCycle.walkNet_unitVec hw h h'), hkb]
    have hyc : dirIndex (y - b) ≠ dirIndex (c - b) := fun he => by
      have := eq_of_dirIndex_sub_eq hby hbc he
      subst this
      obtain ⟨d, hd, hde⟩ := List.mem_map.1 h'
      exact hy (by rw [← show d.snd = y from congrArg Prod.snd hde]
                   exact Walk.dart_snd_mem_support_of_mem_darts _ hd)
    by_cases hs : CcwSBtw (c - b) (y - b) (a - b)
    · rw [ite_eq_left (Or.inr (show sbtw (dirIndex (c - b)) (dirIndex (y - b))
        (dirIndex (a - b)) from hs)), ite_eq_left hs]; ring
    · rw [ite_eq_right (show ¬ (dirIndex (y - b) = dirIndex (c - b) ∨
        sbtw (dirIndex (c - b)) (dirIndex (y - b)) (dirIndex (a - b))) from by
          rintro (h | h)
          · exact hyc h
          · exact hs h), ite_eq_right hs]
  -- every vertex of the cycle has an incoming and an outgoing step
  have hinout : ∀ b ∈ w.support, ∃ a c, (a, b) ∈ w.darts.map (·.toProd) ∧
      (b, c) ∈ w.darts.map (·.toProd) := by
    intro b hb
    have hin : b ∈ w.darts.map (·.snd) := by
      rw [Walk.map_snd_darts]
      by_cases hbu : b = u
      · subst hbu; exact Walk.end_mem_tail_support hw.not_nil
      · rw [← Walk.cons_tail_support] at hb
        exact (List.mem_cons.1 hb).resolve_left hbu
    have hout : b ∈ w.darts.map (·.fst) := by
      have := Walk.map_fst_darts_append w
      rw [← this, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hb
      · cases w with
        | nil => exact absurd hw.not_nil (by simp)
        | cons h p => simp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hin
    obtain ⟨d', hd', hd'e⟩ := List.mem_map.1 hout
    refine ⟨d.fst, d'.snd, List.mem_map_of_mem hd, ?_⟩
    rw [← hd'e]
    exact List.mem_map_of_mem hd'
  have hvals : ∀ z ∉ w.support, winding w z = k ∨ winding w z = k - 1 := by
    intro z hz
    obtain ⟨p⟩ := squareLattice_connected.preconnected z u
    obtain ⟨y, b, hy, hb, hyb, q, hq⟩ :=
      exists_adj_mem_of_walk (S := {v | v ∈ w.support}) p hz (Walk.start_mem_support w)
    rw [winding_eq_of_walk w q hq]
    obtain ⟨a, c, h, h'⟩ := hinout b hb
    rw [hkey a b c y h h' hyb.symm hy]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨k, ?_, hvals, hkey⟩
  -- a vertex to the right of the whole cycle has winding number zero
  obtain ⟨M, hM⟩ := exists_bound_list w.support (·.1)
  have hz0 : ((M, 0) : ℤ × ℤ) ∉ w.support := fun h => by have := hM _ h; simp at this
  have hw0 : winding w (M, 0) = 0 := by
    rw [winding_eq_crossSum]
    exact crossSum_eq_zero_of_support w (Or.inl fun x hx => by have := hM x hx; simp; omega)
  rcases hvals _ hz0 with h | h <;> omega

end Cycle

end AhlbergHoffman.Planar
