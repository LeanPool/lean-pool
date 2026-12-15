/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Line
public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Strip
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Winding numbers of column-finite lines and the Jordan theorem for lines

For a two-sided lattice path `ℓ` meeting each vertical line at finitely many indices
(`ColumnFinite ℓ`), the crossing count `lineWinding ℓ z` of the upward half-line above the unit
square `z` is finite and satisfies the jump relations of a winding number. For a simple line
(`IsLine`) the squares to the left of its steps share one value `leftValue ℓ ∈ {0, 1}` and the
squares to the right have that value minus one. Consequently:

* `not_isLeftOf_and_isRightOf`: no vertex lies on both sides of the line;
* `isLeftOf_iff`, `isRightOf_iff`: the side of a neighbour of the line is given by the turn of the
  line there;
* `isLeftOf_iff_lineWinding`, `isRightOf_iff_lineWinding`: sides are level sets of the winding
  number.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

/-! ### Two consequences of a single turn, for any winding pair -/

section TurnLemmas

variable {W : ℤ × ℤ → ℤ} {N : ℤ × ℤ → ℤ × ℤ → ℤ}

theorem sbtw_or_eq_sub_one (α γ : Fin 4) (hne : α ≠ γ) : α - 1 = γ ∨ sbtw γ (α - 1) α := by
  revert α γ; simp only [Fin.sbtw_iff]; decide

/-- The left squares of two consecutive steps through a vertex where the curve turns once have
the same value. -/
theorem IsWindingPair.leftFace_eq_of_turn (hP : IsWindingPair W N) {a b c : ℤ × ℤ}
    (hab : squareLattice.Adj a b) (hne : dirIndex (a - b) ≠ dirIndex (c - b))
    (hN : ∀ i, N b (b + unitVec i) =
      (if i = dirIndex (c - b) then 1 else 0) - (if i = dirIndex (a - b) then 1 else 0)) :
    W (leftFace a b) = W (leftFace b c) := by
  rw [leftFace, leftFace, face_dirIndex_sub_sub_one hab, hP.face_eq_of_turn hne hN,
    ite_eq_left (sbtw_or_eq_sub_one _ _ hne)]
  ring

/-- The value at an untouched neighbour of a vertex where the curve turns once. -/
theorem IsWindingPair.neighbor_eq_of_turn (hP : IsWindingPair W N) {a b c y : ℤ × ℤ}
    (hbc : squareLattice.Adj b c) (hne : dirIndex (a - b) ≠ dirIndex (c - b))
    (hN : ∀ i, N b (b + unitVec i) =
      (if i = dirIndex (c - b) then 1 else 0) - (if i = dirIndex (a - b) then 1 else 0))
    (hby : squareLattice.Adj b y) (hy : ∀ i, N y (y + unitVec i) = 0) (hyc : y ≠ c) :
    W y = if CcwSBtw (c - b) (y - b) (a - b) then W (leftFace b c) else W (leftFace b c) - 1 := by
  have hy' : y = b + unitVec (dirIndex (y - b)) := by
    rw [unitVec_dirIndex_sub hby]; exact (add_sub_cancel b y).symm
  have hval : W y = W (face b (dirIndex (y - b))) := by
    conv_lhs => rw [hy']
    apply hP.eq_face_of_untouched
    intro i
    rw [← hy']
    exact hy i
  have hyc' : dirIndex (y - b) ≠ dirIndex (c - b) := fun he => hyc (eq_of_dirIndex_sub_eq hby hbc
  he)
  rw [hval, hP.face_eq_of_turn hne hN, leftFace]
  by_cases hs : CcwSBtw (c - b) (y - b) (a - b)
  · rw [ite_eq_left (Or.inr (show sbtw (dirIndex (c - b)) (dirIndex (y - b))
      (dirIndex (a - b)) from hs)), ite_eq_left hs]; ring
  · rw [ite_eq_right (show ¬ (dirIndex (y - b) = dirIndex (c - b) ∨
      sbtw (dirIndex (c - b)) (dirIndex (y - b)) (dirIndex (a - b))) from by
        rintro (h | h)
        · exact hyc' h
        · exact hs h), ite_eq_right hs]

end TurnLemmas

/-! ### Crossing sums along walks given by sequences -/

theorem crossSum_seqWalk (f : ℕ → ℤ × ℤ) (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (i k : ℕ) (z : ℤ × ℤ) :
    crossSum (seqWalk f hf i k) z = ∑ j ∈ Finset.range k, crossing (f (i + j)) (f (i + j + 1)) z :=
    by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seqWalk, Walk.concat_eq_append, crossSum_append, crossSum_cons, crossSum_nil, ih,
      Finset.sum_range_succ, add_zero]
    rfl

theorem walkNet_seqWalk (f : ℕ → ℤ × ℤ) (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (i k : ℕ) (x y : ℤ × ℤ) :
    walkNet (seqWalk f hf i k) x y = ∑ j ∈ Finset.range k, stepNet x y (f (i + j)) (f (i + j + 1))
    := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seqWalk, Walk.concat_eq_append, walkNet, Walk.darts_append, List.map_append,
      List.sum_append, ← walkNet, ih, Finset.sum_range_succ]
    simp only [Walk.darts_cons, Walk.darts_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rfl

/-! ### Lines meeting each column finitely often -/

variable {ℓ : ℤ → ℤ × ℤ}

/-- Signed crossings of a line with the upward vertical half-line above the unit square `z`. -/
noncomputable def lineWinding (ℓ : ℤ → ℤ × ℤ) (z : ℤ × ℤ) : ℤ :=
  ∑ᶠ n : ℤ, crossing (ℓ n) (ℓ (n + 1)) z

/-- Net number of traversals of the directed edge `x → y` by a line. -/
noncomputable def lineNet (ℓ : ℤ → ℤ × ℤ) (x y : ℤ × ℤ) : ℤ :=
  ∑ᶠ n : ℤ, stepNet x y (ℓ n) (ℓ (n + 1))

/-- A window of indices containing every visit of finitely many columns, with a margin. -/
theorem ColumnFinite.exists_window (hc : ColumnFinite ℓ) (S : Finset ℤ) :
    ∃ K : ℕ, ∀ n : ℤ, (ℓ n).1 ∈ S → -(K : ℤ) < n ∧ n + 1 < K := by
  have hfin : {n : ℤ | (ℓ n).1 ∈ S}.Finite := by
    have : {n : ℤ | (ℓ n).1 ∈ S} = ⋃ M ∈ S, {n : ℤ | (ℓ n).1 = M} := by ext n; simp
    rw [this]
    exact Set.Finite.biUnion S.finite_toSet fun M _ => hc M
  obtain ⟨a, ha⟩ := hfin.bddAbove
  obtain ⟨b, hb⟩ := hfin.bddBelow
  refine ⟨(|a| + |b| + 2).toNat, fun n hn => ?_⟩
  have h1 := ha hn
  have h2 := hb hn
  have h3 : ((|a| + |b| + 2).toNat : ℤ) = |a| + |b| + 2 := Int.toNat_of_nonneg (by positivity)
  rw [h3]
  constructor
  · have := neg_abs_le b; linarith [abs_nonneg a]
  · have := le_abs_self a; linarith [abs_nonneg b]

/-- The truncation of a line to the indices `-K, …, K`. -/
noncomputable def truncWalk (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (K : ℕ) :
    squareLattice.Walk (ℓ (-K)) (ℓ K) :=
  (seqWalk (fun k : ℕ => ℓ (-(K : ℤ) + k))
    (fun k => by have h := hadj (-(K : ℤ) + k); push_cast; rw [← add_assoc]; exact h)
    0 (2 * K)).copy (by simp) (by congr 1; push_cast; ring)

theorem finsum_eq_sum_window (F : ℤ → ℤ) (K : ℕ) (hF : ∀ n, F n ≠ 0 → -(K : ℤ) ≤ n ∧ n < K) :
    ∑ᶠ n : ℤ, F n = ∑ j ∈ Finset.range (2 * K), F (-(K : ℤ) + j) := by
  rw [finsum_eq_sum_of_support_subset F (s := (Finset.range (2 * K)).image
    (fun j : ℕ => -(K : ℤ) + j))]
  · rw [Finset.sum_image]
    intro a _ b _ h
    simpa using h
  · intro n hn
    obtain ⟨h1, h2⟩ := hF n hn
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨(n + K).toNat, ?_, ?_⟩
    · omega
    · omega

theorem crossSum_truncWalk (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (K : ℕ)
    (z : ℤ × ℤ) : crossSum (truncWalk hadj K) z =
      ∑ j ∈ Finset.range (2 * K), crossing (ℓ (-(K : ℤ) + j)) (ℓ (-(K : ℤ) + j + 1)) z := by
  rw [truncWalk, crossSum_copy, crossSum_seqWalk]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; simp only [zero_add, add_assoc]

theorem walkNet_truncWalk (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1))) (K : ℕ)
    (x y : ℤ × ℤ) : walkNet (truncWalk hadj K) x y =
      ∑ j ∈ Finset.range (2 * K), stepNet x y (ℓ (-(K : ℤ) + j)) (ℓ (-(K : ℤ) + j + 1)) := by
  rw [truncWalk]
  have : ∀ {u v u' v' : ℤ × ℤ} (p : squareLattice.Walk u v) (hu : u = u') (hv : v = v'),
      walkNet (p.copy hu hv) x y = walkNet p x y := by
    intro u v u' v' p hu hv; subst hu hv; rfl
  rw [this, walkNet_seqWalk]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; simp only [zero_add, add_assoc]

theorem crossing_ne_zero_fst {p q z : ℤ × ℤ} (h : crossing p q z ≠ 0) :
    p.1 = z.1 ∨ p.1 = z.1 + 1 := by
  unfold crossing at h; split_ifs at h <;> omega

theorem stepNet_ne_zero {x y p q : ℤ × ℤ} (h : stepNet x y p q ≠ 0) : p = x ∨ q = x := by
  by_contra hcon
  simp only [not_or] at hcon
  exact h (stepNet_eq_zero_of_ne _ _ _ _ hcon.1 hcon.2)

theorem lineWinding_eq_crossSum (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    {z : ℤ × ℤ} {K : ℕ} (hK : ∀ n : ℤ, (ℓ n).1 ∈ ({z.1, z.1 + 1} : Finset ℤ) →
      -(K : ℤ) < n ∧ n + 1 < K) :
    lineWinding ℓ z = crossSum (truncWalk hadj K) z := by
  rw [crossSum_truncWalk, lineWinding]
  refine (finsum_eq_sum_window _ K fun n hn => ?_).trans (Finset.sum_congr rfl fun j _ => ?_)
  · have := hK n (by rcases crossing_ne_zero_fst hn with h | h <;> simp [h])
    omega
  · rfl

theorem lineNet_eq_walkNet (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    {x y : ℤ × ℤ} {K : ℕ} (hK : ∀ n : ℤ, (ℓ n).1 ∈ ({x.1} : Finset ℤ) →
      -(K : ℤ) < n ∧ n + 1 < K) :
    lineNet ℓ x y = walkNet (truncWalk hadj K) x y := by
  rw [walkNet_truncWalk, lineNet]
  refine (finsum_eq_sum_window _ K fun n hn => ?_).trans (Finset.sum_congr rfl fun j _ => ?_)
  · rcases stepNet_ne_zero hn with h | h
    · have := hK n (by simp [h]); omega
    · have := hK (n + 1) (by simp [h]); omega
  · rfl

theorem isWindingPair_line (hadj : ∀ n, squareLattice.Adj (ℓ n) (ℓ (n + 1)))
    (hc : ColumnFinite ℓ) : IsWindingPair (lineWinding ℓ) (lineNet ℓ) where
  up z := by
    obtain ⟨K, hK⟩ := hc.exists_window {z.1, z.1 + 1}
    rw [lineWinding_eq_crossSum hadj hK, lineWinding_eq_crossSum hadj (z := z + (0, 1))
      (by simpa using hK), lineNet_eq_walkNet hadj (K := K) (fun n hn => hK n (by
        simp only [Finset.mem_singleton, Prod.fst_add] at hn; simp [hn])),
      crossSum_sub_up]
  right z := by
    obtain ⟨K, hK⟩ := hc.exists_window {z.1, z.1 + 1, z.1 + 2}
    have hK1 : ∀ n : ℤ, (ℓ n).1 ∈ ({z.1, z.1 + 1} : Finset ℤ) → -(K : ℤ) < n ∧ n + 1 < K :=
      fun n hn => hK n (by simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢; omega)
    have hK2 : ∀ n : ℤ, (ℓ n).1 ∈ ({(z + (1, 0)).1, (z + (1, 0)).1 + 1} : Finset ℤ) →
        -(K : ℤ) < n ∧ n + 1 < K :=
      fun n hn => hK n (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.fst_add] at hn ⊢; omega)
    rw [lineWinding_eq_crossSum hadj hK1, lineWinding_eq_crossSum hadj hK2,
      lineNet_eq_walkNet hadj (K := K) (fun n hn => hK n (by
        simp only [Finset.mem_singleton, Prod.fst_add] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega)),
      crossSum_sub_right]
    have e1 : colAbove z (ℓ (-(K : ℤ))) = 0 := by
      unfold colAbove
      rw [ite_eq_right]
      rintro ⟨h, -⟩
      have := hK (-(K : ℤ)) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      omega
    have e2 : colAbove z (ℓ (K : ℤ)) = 0 := by
      unfold colAbove
      rw [ite_eq_right]
      rintro ⟨h, -⟩
      have := hK (K : ℤ) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      omega
    rw [e1, e2]; ring
  antisymm x y := by
    obtain ⟨K, hK⟩ := hc.exists_window {x.1, y.1}
    rw [lineNet_eq_walkNet hadj (K := K) (fun n hn => hK n (by
          simp only [Finset.mem_singleton] at hn; simp [hn])),
      lineNet_eq_walkNet hadj (K := K) (fun n hn => hK n (by
          simp only [Finset.mem_singleton] at hn; simp [hn])),
      walkNet_swap]

theorem lineNet_eq_zero_of_notMem {x : ℤ × ℤ} (hx : x ∉ Set.range ℓ) (y : ℤ × ℤ) :
    lineNet ℓ x y = 0 := by
  rw [lineNet]
  have : (fun n : ℤ => stepNet x y (ℓ n) (ℓ (n + 1))) = fun _ => 0 := by
    funext n
    exact stepNet_eq_zero_of_ne _ _ _ _ (fun h => hx ⟨n, h⟩) (fun h => hx ⟨n + 1, h⟩)
  rw [this, finsum_zero]

/-- A simple line turns once at each of its vertices. -/
theorem lineNet_unitVec (hℓ : IsLine squareLattice ℓ) (m : ℤ) (i : Fin 4) :
    lineNet ℓ (ℓ m) (ℓ m + unitVec i) =
      (if i = dirIndex (ℓ (m + 1) - ℓ m) then 1 else 0) -
        (if i = dirIndex (ℓ (m - 1) - ℓ m) then 1 else 0) := by
  set y := ℓ m + unitVec i with hy
  have key : ∀ c : ℤ × ℤ, squareLattice.Adj (ℓ m) c →
      (c = y ↔ i = dirIndex (c - ℓ m)) := by
    intro c hc
    constructor
    · rintro rfl; rw [hy, add_sub_cancel_left, dirIndex_unitVec]
    · rintro rfl; rw [hy, unitVec_dirIndex_sub hc]; exact (add_sub_cancel (ℓ m) c).symm
  have h1 : squareLattice.Adj (ℓ m) (ℓ (m + 1)) := hℓ.adj m
  have h2 : squareLattice.Adj (ℓ m) (ℓ (m - 1)) := adj_pred_of_adj hℓ.adj m
  rw [lineNet, finsum_eq_sum_of_support_subset _ (s := {m - 1, m})]
  · have hne : m - 1 ≠ m := by omega
    rw [Finset.sum_pair hne]
    unfold stepNet
    have a1 : ¬ (ℓ (m - 1) = ℓ m) := fun h => by have := hℓ.injective h; omega
    have a2 : ¬ (ℓ (m + 1) = ℓ m) := fun h => by have := hℓ.injective h; omega
    rw [sub_add_cancel]
    simp only [a1, false_and, true_and, a2, and_false, ite_false]
    simp only [and_true, key _ h1, key _ h2]
    ring
  · intro n hn
    simp only [Function.mem_support, ne_eq] at hn
    rcases stepNet_ne_zero hn with h | h
    · have := hℓ.injective h; simp [this]
    · have := hℓ.injective h
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      left; omega

/-- The common value of the squares to the left of a line. -/
noncomputable def leftValue (ℓ : ℤ → ℤ × ℤ) : ℤ := lineWinding ℓ (leftFace (ℓ 0) (ℓ 1))

/-- The winding number vanishes above every visit of the line to the two columns of `z`. -/
theorem lineWinding_eq_zero_of_above {z : ℤ × ℤ}
    (h : ∀ n, (ℓ n).1 = z.1 ∨ (ℓ n).1 = z.1 + 1 → (ℓ n).2 ≤ z.2) : lineWinding ℓ z = 0 := by
  rw [lineWinding]
  have : (fun n : ℤ => crossing (ℓ n) (ℓ (n + 1)) z) = fun _ => 0 := by
    funext n
    by_contra hn
    have h1 := crossing_ne_zero_fst hn
    have h2 := h n h1
    exact hn (crossing_eq_zero_of_snd_le h2)
  rw [this, finsum_zero]

section Simple

variable (hℓ : IsLine squareLattice ℓ) (hc : ColumnFinite ℓ)
include hℓ hc

theorem lineWinding_leftFace_succ (n : ℤ) :
    lineWinding ℓ (leftFace (ℓ n) (ℓ (n + 1))) =
      lineWinding ℓ (leftFace (ℓ (n + 1)) (ℓ (n + 1 + 1))) := by
  have hne : dirIndex (ℓ n - ℓ (n + 1)) ≠ dirIndex (ℓ (n + 1 + 1) - ℓ (n + 1)) := by
    intro h
    have e := eq_of_dirIndex_sub_eq (adj_pred_of_adj hℓ.adj (n + 1)) (hℓ.adj (n + 1))
      (by rw [add_sub_cancel_right]; exact h)
    rw [add_sub_cancel_right] at e
    have := hℓ.injective e; omega
  refine (isWindingPair_line hℓ.adj hc).leftFace_eq_of_turn (hℓ.adj n) hne ?_
  intro i
  rw [lineNet_unitVec hℓ, add_sub_cancel_right]

theorem lineWinding_leftFace (n : ℤ) :
    lineWinding ℓ (leftFace (ℓ n) (ℓ (n + 1))) = leftValue ℓ := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [← ih]; exact (lineWinding_leftFace_succ hℓ hc n).symm
  | pred n ih =>
    rw [← ih, lineWinding_leftFace_succ hℓ hc (-(n : ℤ) - 1)]
    congr 3 <;> ring

/-- The winding number at a neighbour of the line, off the line. -/
theorem lineWinding_neighbor {m : ℤ} {y : ℤ × ℤ} (hy : squareLattice.Adj (ℓ m) y)
    (hyℓ : y ∉ Set.range ℓ) :
    lineWinding ℓ y = if CcwSBtw (ℓ (m + 1) - ℓ m) (y - ℓ m) (ℓ (m - 1) - ℓ m) then
      leftValue ℓ else leftValue ℓ - 1 := by
  have hne : dirIndex (ℓ (m - 1) - ℓ m) ≠ dirIndex (ℓ (m + 1) - ℓ m) := by
    intro h
    have := hℓ.injective (eq_of_dirIndex_sub_eq (adj_pred_of_adj hℓ.adj m) (hℓ.adj m) h)
    omega
  rw [(isWindingPair_line hℓ.adj hc).neighbor_eq_of_turn (hℓ.adj m) hne (lineNet_unitVec hℓ m) hy
    (fun i => lineNet_eq_zero_of_notMem hyℓ _) (fun h => hyℓ ⟨m + 1, h.symm⟩),
    lineWinding_leftFace hℓ hc]

theorem lineWinding_eq_of_walk {y z : ℤ × ℤ} (p : squareLattice.Walk y z)
    (hp : ∀ v ∈ p.support, v ∉ Set.range ℓ) : lineWinding ℓ y = lineWinding ℓ z :=
  (isWindingPair_line hℓ.adj hc).eq_of_walk p fun v hv _ => lineNet_eq_zero_of_notMem (hp v hv) _

theorem IsLeftOf.lineWinding_eq {z : ℤ × ℤ} (h : IsLeftOf ℓ z) :
    lineWinding ℓ z = leftValue ℓ := by
  obtain ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩ := h
  rw [lineWinding_eq_of_walk hℓ hc p hp, lineWinding_neighbor hℓ hc h1 h2, ite_eq_left h3]

theorem IsRightOf.lineWinding_eq {z : ℤ × ℤ} (h : IsRightOf ℓ z) :
    lineWinding ℓ z = leftValue ℓ - 1 := by
  obtain ⟨n, y, ⟨h1, h2, h3⟩, p, hp⟩ := h
  rw [lineWinding_eq_of_walk hℓ hc p hp, lineWinding_neighbor hℓ hc h1 h2, ite_eq_right]
  intro h4
  exact not_sbtw_and_sbtw_fin4 _ _ _ ⟨h4, h3⟩

/-- Jordan theorem for a line: no vertex is on both sides. -/
theorem not_isLeftOf_and_isRightOf (z : ℤ × ℤ) : ¬ (IsLeftOf ℓ z ∧ IsRightOf ℓ z) := by
  rintro ⟨h1, h2⟩
  have := (IsLeftOf.lineWinding_eq hℓ hc h1).symm.trans (IsRightOf.lineWinding_eq hℓ hc h2)
  omega

theorem isLeftOf_iff_lineWinding {z : ℤ × ℤ} (hz : z ∉ Set.range ℓ) :
    IsLeftOf ℓ z ↔ lineWinding ℓ z = leftValue ℓ := by
  refine ⟨IsLeftOf.lineWinding_eq hℓ hc, fun h => ?_⟩
  rcases isLeftOf_or_isRightOf hℓ hz with h' | h'
  · exact h'
  · have := IsRightOf.lineWinding_eq hℓ hc h'; omega

theorem isRightOf_iff_lineWinding {z : ℤ × ℤ} (hz : z ∉ Set.range ℓ) :
    IsRightOf ℓ z ↔ lineWinding ℓ z = leftValue ℓ - 1 := by
  refine ⟨IsRightOf.lineWinding_eq hℓ hc, fun h => ?_⟩
  rcases isLeftOf_or_isRightOf hℓ hz with h' | h'
  · have := IsLeftOf.lineWinding_eq hℓ hc h'; omega
  · exact h'

theorem leftValue_eq_zero_or_one : leftValue ℓ = 0 ∨ leftValue ℓ = 1 := by
  obtain ⟨K, hK⟩ := hc.exists_window {0, 1}
  obtain ⟨T, hT⟩ := exists_bound_range (fun k => (ℓ (-(K : ℤ) + k)).2) (2 * K)
  have hz : ∀ n, (ℓ n).1 = (0 : ℤ) ∨ (ℓ n).1 = 0 + 1 → (ℓ n).2 ≤ T := by
    intro n hn
    have := hK n (by rcases hn with h | h <;> simp [h])
    have h2 := hT (n + K).toNat (by omega)
    have e : -(K : ℤ) + ((n + K).toNat : ℕ) = n := by omega
    simp only [e] at h2
    omega
  have h0 : lineWinding ℓ (0, T) = 0 := lineWinding_eq_zero_of_above hz
  have hnot : ((0 : ℤ), T) ∉ Set.range ℓ := by
    rintro ⟨n, hn⟩
    have h3 := hK n (by rw [hn]; simp)
    have h4 := hT (n + K).toNat (by omega)
    have e : -(K : ℤ) + ((n + K).toNat : ℕ) = n := by omega
    rw [e, hn] at h4
    exact lt_irrefl _ h4
  rcases isLeftOf_or_isRightOf hℓ hnot with h | h
  · have := IsLeftOf.lineWinding_eq hℓ hc h; omega
  · have := IsRightOf.lineWinding_eq hℓ hc h; omega

/-- A walk from the left side to the right side meets the line. -/
theorem exists_mem_range_of_isLeftOf_of_isRightOf {z z' : ℤ × ℤ} (hz : IsLeftOf ℓ z)
    (hz' : IsRightOf ℓ z') (p : squareLattice.Walk z z') :
    ∃ v ∈ p.support, v ∈ Set.range ℓ := by
  by_contra h
  simp only [not_exists, not_and] at h
  exact not_isLeftOf_and_isRightOf hℓ hc z' ⟨hz.of_walk p h, hz'⟩

theorem isLeftOf_iff {n : ℤ} {y : ℤ × ℤ} (hy : squareLattice.Adj (ℓ n) y)
    (hyℓ : y ∉ Set.range ℓ) :
    IsLeftOf ℓ y ↔ CcwSBtw (ℓ (n + 1) - ℓ n) (y - ℓ n) (ℓ (n - 1) - ℓ n) := by
  refine ⟨fun h => ?_, fun h => IsLeftNeighbor.isLeftOf ⟨hy, hyℓ, h⟩⟩
  rcases isLeftNeighbor_or_isRightNeighbor hℓ hy hyℓ with h' | h'
  · exact h'.2.2
  · exact absurd ⟨h, h'.isRightOf⟩ (not_isLeftOf_and_isRightOf hℓ hc y)

theorem isRightOf_iff {n : ℤ} {y : ℤ × ℤ} (hy : squareLattice.Adj (ℓ n) y)
    (hyℓ : y ∉ Set.range ℓ) :
    IsRightOf ℓ y ↔ CcwSBtw (ℓ (n - 1) - ℓ n) (y - ℓ n) (ℓ (n + 1) - ℓ n) := by
  refine ⟨fun h => ?_, fun h => IsRightNeighbor.isRightOf ⟨hy, hyℓ, h⟩⟩
  rcases isLeftNeighbor_or_isRightNeighbor hℓ hy hyℓ with h' | h'
  · exact absurd ⟨h'.isLeftOf, h⟩ (not_isLeftOf_and_isRightOf hℓ hc y)
  · exact h'.2.2

end Simple

end AhlbergHoffman.Planar
