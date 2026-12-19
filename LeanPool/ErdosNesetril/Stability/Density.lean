/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

/-! Reduced patterns (Definition 3.1), their densities, and Proposition 3.6
of draft v3. All tests on pattern data are decidable. -/

@[expose] public section

/- EN.Patterns -/
section


namespace EN

open scoped BigOperators

universe u v

/-- Definition 3.1. Label the a active positions by Fin a. Each inactive position
is determined up to isomorphism by its active parent, so we store the number of
leaves at each parent. There are at most five leaves because the marks require
at least two active positions. The marks may coincide. -/
structure LabelledPattern (a : ℕ) where
  /-- The adjacency bit mask on the active positions. -/
  mask : Fin (2 ^ (a.choose 2))
  /-- The ordered pair of endpoints of the first marked edge. -/
  firstMark : Fin a × Fin a
  /-- The ordered pair of endpoints of the second marked edge. -/
  secondMark : Fin a × Fin a
  /-- The count of attached leaves at each active position. -/
  leaves : Fin a → Fin 6
  deriving DecidableEq, Fintype

namespace LabelledPattern

variable {a : ℕ}

/-- Definition 3.1, encoding used by gen2.py. The zero-based index of a pair
of distinct positions in (0,1), (0,2), …, (a−2,a−1), independent of orientation. -/
def pairIndex (x y : Fin a) : ℕ :=
  let i := min x.val y.val
  let j := max x.val y.val
  i * (2 * a - i - 1) / 2 + (j - i - 1)

/-- Definition 3.1. Adjacency in the simple graph on the active positions. -/
def adjacent (T : LabelledPattern a) (i j : Fin a) : Bool :=
  (i != j) && T.mask.val.testBit (pairIndex i j)

/-- Definition 3.1. A labelling of the active positions determines a key.
The graph mask comes first, followed by the sorted mark indices and then the
leaf counts in the new order. This is the order in gen2.py, function canon. -/
def key (T : LabelledPattern a) (σ : Equiv.Perm (Fin a)) : List ℕ :=
  let mask : ℕ := ∑ i : Fin a, ∑ j : Fin a,
    if i < j ∧ T.adjacent i j = true then 2 ^ pairIndex (σ i) (σ j) else 0
  let m := pairIndex (σ T.firstMark.1) (σ T.firstMark.2)
  let n := pairIndex (σ T.secondMark.1) (σ T.secondMark.2)
  [mask, min m n, max m n] ++ List.ofFn (fun i => (T.leaves (σ.symm i)).val)

/-- Definition 3.1. Every nonempty proper subset of the active positions
has an edge to its complement. This expresses connectedness of the active part. -/
def activeConnected (T : LabelledPattern a) : Prop :=
  ∀ S : Finset (Fin a), S.Nonempty → S ≠ Finset.univ →
    ∃ i ∈ S, ∃ j : Fin a, j ∉ S ∧ T.adjacent i j = true

/-- Decision procedure for the connectedness condition in Definition 3.1. -/
instance (T : LabelledPattern a) : Decidable T.activeConnected := by
  unfold activeConnected
  infer_instance

/-- Definition 3.1. Check the position bound, the active graph, and the marks.
Orient each mark increasingly, order the two marks by pair index, and retain
the least key over all permutations of the active positions. -/
def valid (T : LabelledPattern a) : Prop :=
  a + (∑ i, (T.leaves i).val) ≤ 7 ∧
  T.activeConnected ∧
  T.firstMark.1 < T.firstMark.2 ∧ T.adjacent T.firstMark.1 T.firstMark.2 = true ∧
  T.secondMark.1 < T.secondMark.2 ∧ T.adjacent T.secondMark.1 T.secondMark.2 = true ∧
  pairIndex T.firstMark.1 T.firstMark.2 ≤ pairIndex T.secondMark.1 T.secondMark.2 ∧
  ∀ σ : Equiv.Perm (Fin a), T.key (Equiv.refl _) ≤ T.key σ

/-- Decision procedure for a canonical representative of Definition 3.1. -/
instance (T : LabelledPattern a) : Decidable T.valid := by
  unfold valid
  infer_instance

end LabelledPattern

/-- Definition 3.1. One representative for each reduced pattern up to isomorphism
and exchange of marks. The first coordinate stores the number of active positions minus two. -/
abbrev Pattern :=
  {p : (n : Fin 6) × LabelledPattern (n.val + 2) // p.2.valid}

/-- Definition 3.1. The active positions of K. -/
abbrev Pattern.Active (K : Pattern) := Fin (K.val.1.val + 2)

/-- Definition 3.1. The marked active graph and leaf multiplicities of K. -/
abbrev Pattern.data (K : Pattern) := K.val.2

/-- Section 3, immediately before (1). A faithful map preserves and reflects
adjacency between distinct active positions. Its values on nonadjacent positions may coincide. -/
def Faithful {V : Type u} (K : Pattern) (H : SimpleGraph V) (π : K.Active → V) : Prop :=
  ∀ i j, i ≠ j → (K.data.adjacent i j = true ↔ H.Adj (π i) (π j))

/-- Decidability of the faithfulness test preceding (1). -/
instance {V : Type u} (K : Pattern) (H : SimpleGraph V) [DecidableRel H.Adj]
    (π : K.Active → V) : Decidable (Faithful K H π) := by
  unfold Faithful
  infer_instance

/-- Section 3, (1). Read an edge weight at two images of active positions.
The zero extension makes the lookup total. Faithfulness sends each mark to an edge. -/
def weightAt {V : Type u} {R : Type v} [Zero R] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → R) (x y : V) : R :=
  if h : H.Adj x y then w ⟨s(x, y), H.mem_edgeSet.mpr h⟩ else 0

/-- Section 3, (1). The sum is over maps from the labelled active positions.
At a parent with k leaves the product contains k copies of its degree deficit.
The field parameter permits exact evaluation on rational weights and
specialization to real weights in Proposition 3.6. -/
def tK {V : Type u} [Fintype V] [DecidableEq V] {R : Type v} [Field R]
    (K : Pattern) (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → R) (D : ℕ) : R :=
  let T := K.data
  let num := ∑ π : K.Active → V,
    if Faithful K H π then
      weightAt H w (π T.firstMark.1) (π T.firstMark.2) *
      weightAt H w (π T.secondMark.1) (π T.secondMark.2) *
      ∏ i : K.Active, (1 - (H.degree (π i) : R) / (D : R)) ^ (T.leaves i).val
    else 0
  num / (2 * (D : R) ^ (Fintype.card K.Active - 2) * W₂ H w)

/-- Section 3, after Lemma 3.4. Membership in ℘₅ requires zero inactive
positions and a map preserving and reflecting adjacency into the 5-cycle.
The two additions in Fin 5 are modulo five. -/
def P5 : Set Pattern :=
  {K | (∀ i, K.data.leaves i = 0) ∧
    ∃ φ : K.Active → Fin 5, ∀ i j,
      K.data.adjacent i j = true ↔ φ i + 1 = φ j ∨ φ j + 1 = φ i}

/-- Decision procedure for membership in ℘₅ as defined after Lemma 3.4. -/
instance (K : Pattern) : Decidable (K ∈ P5) := by
  unfold P5
  change Decidable (_ ∧ _)
  infer_instance

/-- Claim 3.5 and Proposition 3.6. The exact slack constant. -/
def c₀ : ℚ := 2998 / 10 ^ 7

/-- Proposition 3.6. The main inequality with slack, for every nonzero
nonnegative real edge weighting and every positive integral degree bound. -/
def MainInequality : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ), 1 ≤ D → H.maxDegree ≤ D → ∀ w : Edge H → ℝ,
    (∀ e, 0 ≤ w e) → w ≠ 0 →
    (∑ e, w e * loss H D w e) ≤
      ((5 / 2 : ℝ) - (c₀ : ℝ) * ∑ K : Pattern with K ∉ P5, tK K H w D) *
        (D : ℝ) ^ 2 * W₂ H w

end EN
end

/- EN.Stability.Density -/
section
/- Facts about (1) used by the direct density estimates in Section 6. -/

namespace EN

open scoped BigOperators

universe u

variable {V : Type u}
variable {H : SimpleGraph V} [DecidableRel H.Adj] {D : ℕ} {w : Edge H → ℝ}

/-- The zero extension of a nonnegative edge weighting is nonnegative. -/
theorem weightAt_nonneg (hw : ∀ e, 0 ≤ w e) (x y : V) : 0 ≤ weightAt H w x y := by
  unfold weightAt
  split
  · exact hw _
  · exact le_rfl

/-- The endpoint order does not affect the lookup of an unordered edge weight. -/
theorem weightAt_comm (x y : V) : weightAt H w x y = weightAt H w y x := by
  unfold weightAt
  by_cases h : H.Adj x y
  · rw [dite_eq_left h, dite_eq_left h.symm]
    congr 1
    exact Subtype.ext Sym2.eq_swap
  · rw [dite_eq_right h, dite_eq_right (fun h' => h h'.symm)]

variable [Fintype V]

/-- The factor x_v in (1) is nonnegative when D bounds all the degrees. -/
theorem degreeDeficit_nonneg (hD : H.maxDegree ≤ D) (v : V) :
    0 ≤ 1 - (H.degree v : ℝ) / (D : ℝ) := by
  by_cases hzero : D = 0
  · simp [hzero]
  have hpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hle : (H.degree v : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (H.degree_le_maxDegree v).trans hD
  exact sub_nonneg.mpr ((div_le_one hpos).mpr hle)

/-- The normalization W₂ is positive for a weighting that is not identically zero. -/
theorem W₂_pos (hw : w ≠ 0) : 0 < W₂ H w := by
  have hex : ∃ e, w e ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  obtain ⟨e, he⟩ := hex
  exact (sq_pos_of_ne_zero he).trans_le
    (Finset.single_le_sum (fun e _ => sq_nonneg (w e)) (Finset.mem_univ e))

variable [DecidableEq V]

/-- Section 6. Every summand in (1) is nonnegative for the hosts used in stability. -/
theorem tK_nonneg (K : Pattern) (hD : H.maxDegree ≤ D) (hw : ∀ e, 0 ≤ w e) :
    0 ≤ tK K H w D := by
  unfold tK
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro π _
    split
    · exact mul_nonneg
        (mul_nonneg (weightAt_nonneg hw _ _) (weightAt_nonneg hw _ _))
        (Finset.prod_nonneg fun i _ => pow_nonneg (degreeDeficit_nonneg hD (π i)) _)
    · exact le_rfl
  · unfold W₂
    positivity

/-- Section 6. This is the sum denoted by ε in the stability proof. -/
noncomputable def badPatternMass (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) : ℝ :=
  ∑ K : Pattern with K ∉ P5, tK K H w D

/-- Every pattern outside ℘₅ contributes at most the total mass ε. -/
theorem tK_le_badPatternMass (K : Pattern) (hK : K ∉ P5)
    (hD : H.maxDegree ≤ D) (hw : ∀ e, 0 ≤ w e) :
    tK K H w D ≤ badPatternMass H w D := by
  unfold badPatternMass
  apply Finset.single_le_sum (f := fun K => tK K H w D)
  · exact fun K _ => tK_nonneg K hD hw
  · rw [Finset.mem_filter]
    constructor
    · with_reducible exact Finset.mem_univ K
    · exact hK

end EN
end
