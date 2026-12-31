/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.Rotation

/-! # Error allowance at a strict decrease in rank -/

@[expose] public section

namespace BabaiDiameter

-- HexErrorCost.lean
section

namespace Hexagon
open Real
variable {P r t L k : ℕ} {u : ℝ}

theorem double_room (hp : (2 : ℝ) ≤ P) (ht : t < r) :
    room P k r + room P k r ≤ room P k t := by
  have h₀ : 0 < (P : ℝ) := by linarith only [hp]
  unfold room
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show t + 1 ≤ r from ht)
  rw [pow_succ] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg h₀.le k)]

theorem word_errors (hp : (2 : ℝ) ≤ P) (hr : (2 : ℝ) ^ r ≤ (P : ℝ) ^ 2)
    (hu : u ≤ (P : ℝ)) (hl : L ≤ P ^ 102) :
    (L : ℝ) ^ 2 * (1 / (P : ℝ) ^ 1200) ^ 2 ≤ room P 1850 r ∧
    (L : ℝ) ^ 2 * (1 / (P : ℝ) ^ 1200) * u ≤ room P 800 r := by
  have hp' : (1 : ℝ) ≤ P := by linarith only [hp]
  have h₀ := zero_lt_one.trans_le hp'
  have hl' : (L : ℝ) ≤ (P : ℝ) ^ 102 := by exact_mod_cast hl
  have he : (L : ℝ) ^ 2 ≤ (P : ℝ) ^ 204 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hl' 2).trans_eq (by rw [← pow_mul])
  have h (k : ℕ) : 1 / (P : ℝ) ^ (k + 2) ≤ room P k r := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  constructor
  · refine le_trans ?_ (h 1850)
    rw [div_pow, one_pow,← pow_mul,← mul_div_assoc, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hp' (by decide)
  · refine le_trans ?_ (h 800)
    rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hb := (mul_le_mul_of_nonneg_left hu (sq_nonneg (L : ℝ))).trans
      (mul_le_mul_of_nonneg_right he h₀.le)
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [← pow_succ,← pow_add]
    exact pow_le_pow_right₀ hp' (by decide)

theorem repeat_cost {n m : ℕ} (hn : n ≤ P) (hm : m ≤ n ^ 2) (hl : L ≤ (P ^ 10) ^ 10) :
    L * m ≤ P ^ 102 := by
  refine (Nat.mul_le_mul hl (hm.trans (Nat.pow_le_pow_left hn _))).trans_eq ?_
  rw [← pow_mul,← pow_add]

end Hexagon

end

-- HexFactorCenter.lean
section

/-! # Centering and the two-term comparison operator -/
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {a b θ : ℝ}

omit [DecidableEq V] in
lemma center_cost (G K : Kernel V) (hz : ∀ x p, ∑ z, G x p z = 0) :
    frob G (center K) ≤ frob G K := by
  refine sum_le_sum fun p _ => sum_le_sum fun x _ => ?_
  have ht := center_contraction K x p (G x p) (hz x p)
  have hs (a b : ℝ) : (a-b) ^ 2 = (b-a) ^ 2 := by ring
  exact le_trans (sum_congr rfl (fun z _ => hs (G x p z) (center K x p z))).le
    (ht.trans_eq (sum_congr rfl (fun z _ => hs _ _)))

omit [DecidableEq V] in
lemma center_op (K : Kernel V) (h : Operator K θ) (ht : 0 ≤ θ) :
    Operator (center K) θ := by
  intro u
  let v (x z : V) := u x z - Observe.mean (u x)
  have hs : ∑ x, ∑ z, v x z ^ 2 ≤ ∑ x, ∑ z, u x z ^ 2 :=
    sum_le_sum fun x _ => center_squares (fun y _ => u y) x (fun _ => x)
  have he (x : V) (p : Test V) :
      (∑ z, u x z * center K x p z) = ∑ z, v x z * K x p z := by
    simp only [center, v, Observe.mean, mul_sub, sub_mul, sum_sub_distrib,← sum_mul,← mul_sum]
    ring
  simp_rw [he]
  exact (h v).trans (mul_le_mul_of_nonneg_left hs (by positivity))

lemma model_op (a b : ℝ) (u : V → V → ℝ) :
    ∑ i, ∑ j, act (model a b) u i j ^ 2 ≤
      2 * (a ^ 2 + b ^ 2) * (∑ i, ∑ j, u i j ^ 2) := by
  have he (i j : V) :
      act (model a b) u i j ^ 2 ≤ 2 * a ^ 2 * u i j ^ 2 + 2 * b ^ 2 * u j i ^ 2 := by
    rw [act_model]
    linarith only [sq_nonneg (a * u i j-b * u j i)]
  have h := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => he i j
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_comm (f:=fun i j => u j i ^ 2)] at h
  exact h.trans_eq (by ring)

end
end Hexagon.Factor

end

-- HexFactorModel.lean
section

/-! # A canonical matrix on pairs

Taking a positive square root after multiplying out the triple
coordinates keeps a total of at most four free indices. -/
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] {a b θ : ℝ}

/-- The pairs given by `Rows (V × V)`. -/
abbrev Pairs (V : Type) := Rows (V × V)
/-- The triples given by `Rows (Test V)`. -/
abbrev Triples (V : Type) := Rows (Test V)

/-- The column given by `G s.1 p s.2`. -/
def column (G : Kernel V) (s : V × V) (p : Test V) := G s.1 p s.2
/-- The op given by `asMap (column G)`. -/
def op (G : Kernel V) := asMap (column G)
/-- The read op given by `fun x p z => entries T (x, z) p`. -/
def readOp (T : Pairs V →ₗ[ℝ] Triples V) : Kernel V :=
  fun x p z => entries T (x, z) p
/-- The square given by `asMap (fun s t : V × V => H t.1 t.2 s.1 s.2)`. -/
def square (H : PairOp V) := asMap (fun s t : V × V => H t.1 t.2 s.1 s.2)
/-- The read sq given by `fun i j x z => entries T (x, z) (i, j)`. -/
def readSq (T : Pairs V →ₗ[ℝ] Pairs V) : PairOp V :=
  fun i j x z => entries T (x, z) (i, j)
/-- The root given by `readSq (make (op G)).H`. -/
def root (G : Kernel V) := readSq (make (op G)).H
/-- The vector given by `WithLp.toLp 2 (fun s : V × V => u s.1 s.2)`. -/
def vec (u : V → V → ℝ) : Pairs V :=
  WithLp.toLp 2 (fun s : V × V => u s.1 s.2)

lemma op_read (T : Pairs V →ₗ[ℝ] Triples V) : op (readOp T) = T := map_entries T

lemma square_read (T : Pairs V →ₗ[ℝ] Pairs V) : square (readSq T) = T := map_entries T

lemma op_sq (G : Kernel V) (u : V → V → ℝ) :
    ‖op G (vec u)‖^2 = ∑ p, (∑ x, ∑ z, u x z * G x p z) ^ 2 := by
  rw [rows_sq]
  refine sum_congr rfl fun p _ => ?_
  rw [op, as_apply, Fintype.sum_prod_type]
  rfl

lemma square_sq (H : PairOp V) (u : V → V → ℝ) :
    ‖square H (vec u)‖^2 = ∑ i, ∑ j, act H u i j ^ 2 := by
  rw [rows_sq, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [square, as_apply, Fintype.sum_prod_type]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => mul_comm _ _

lemma root_rep (G : Kernel V) : Represents G (root G) := by
  intro u
  rw [← square_sq,← op_sq, root, square_read]
  exact (make (op G)).represent _

lemma op_distance (G K : Kernel V) :
    mass (unitVec (V × V)) (op G - op K) = frob G K := by
  rw [distance, sum_comm]
  simp only [op, entries_map, column, frob, Fintype.sum_prod_type]

lemma sq_distance (A B : PairOp V) :
    mass (unitVec (V × V)) (square A - square B) =
       ∑ i, ∑ j, ∑ x, ∑ z, (A i j x z - B i j x z) ^ 2 := by
  rw [distance, sum_comm]
  simp only [square, entries_map, Fintype.sum_prod_type]

lemma root_error [DecidableEq V] (G : Kernel V) (a b : ℝ) :
    mass (unitVec (V × V)) ((make (op G)).H - square (model a b)) = defect (root G) a b := by
  have h := sq_distance (root G) (model a b)
  rw [root, square_read] at h
  exact h

end
end Hexagon.Factor

end

-- HexFactorSurrogate.lean
section

/-! # A substitute for singular-value truncation

Apply the contractive polar part to the two-term model, and center
each row again. The Frobenius error cannot exceed the error of the
model, while its operator bound is inherited from the model. -/
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {a b θ : ℝ}

/-- The candidate given by `readOp ((make (op G)).lift.comp (square (model a b)))`. -/
def candidate (G : Kernel V) (a b : ℝ) :=
  readOp ((make (op G)).lift.comp (square (model a b)))

theorem candidate_cost (G : Kernel V) (a b : ℝ) :
    frob G (candidate G a b) ≤ defect (root G) a b := by
  rw [← op_distance, candidate, op_read,← root_error]
  exact approximation _ _ _

theorem candidate_size (G : Kernel V) (a b : ℝ)
    (h : a ^ 2 + b ^ 2 ≤ 8 * (Fintype.card V : ℝ) ^ 3 * θ) :
    Operator (candidate G a b) θ := by
  intro u
  rw [← op_sq, candidate, op_read, LinearMap.comp_apply]
  refine ((make (op G)).contract _).trans ?_
  rw [square_sq]
  refine (model_op a b u).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · linarith only [h]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {r : ℕ} {ν : Law.Prob V}
theorem matrix_input (G : (Fin r → V) → Kernel V)
    (ht : 0 ≤ θ)
    (hg : ∀ Y x p z, |G Y x p z| ≤ 1)
    (hs : ∀ Y x p, ∑ z, G Y x p z ^ 2 ≤ 10 * (Fintype.card V : ℝ) * θ)
    (hz : ∀ Y x p, ∑ z, G Y x p z = 0)
    (hm : (∑ X : Tuple V r, prefixWeight X * ν.E
      (fun g => frob (G X) (Observe.pull (G (g ∘ X)) g))) ≤
      (Fintype.card V : ℝ) ^ 5 * θ / 10 ^ 27)
    (hl : (Fintype.card V : ℝ) ^ 3 * θ / 4 ≤ a ^ 2 + b ^ 2)
    (hu : a ^ 2 + b ^ 2 ≤ 8 * (Fintype.card V : ℝ) ^ 3 * θ)
    (he : (∑ X : Tuple V r, prefixWeight X * defect (root (G X)) a b) ≤
      (Fintype.card V : ℝ) ^ 5 * θ / 10 ^ 27) :
    MatrixInput ν θ a b G (fun Y => center (candidate (G Y) a b))
      (fun X => root (G X)) := by
  refine ⟨hg, hs, fun _ => sum_center _, fun Y =>
    center_op _ (candidate_size _ _ _ hu) ht,?_, hm, fun _ => root_rep _, hl, he⟩
  refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ?_) he
  · exact (center_cost _ _ (hz _)).trans (candidate_cost _ _ _)
  · unfold prefixWeight
    positivity

end
end Hexagon.Factor

end

-- HexFixedEntries.lean
section

/-! # Comparing an entry with the model on the two marked points -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [DecidableEq V] {r : ℕ}

lemma fresh_mark {X : Tuple V r} {i j x z : V}
    (hx : x ∉ Set.range X) (hne : x ≠ z) (hm : x ∈ fringe X i j z) :
    x = i ∨ x = j := by
  simp only [fringe, mem_insert, mem_map, mem_univ, true_and] at hm
  rcases hm with e|e|e|e
  · exact (hne e).elim
  · exact Or.inl e
  · exact Or.inr e
  · exact (hx e).elim

lemma fresh_case {X : Tuple V r} {i j x z : V}
    (hx : x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X)
    (h₁ : ¬ (i = x ∧ j = z)) (h₂ : ¬ (i = z ∧ j = x)) :
    z ∉ fringe X i j x ∨ x ∉ fringe X i j z := by
  by_contra! h
  rcases fresh_mark hx.2.1 hx.1 h.2 with he|he <;>
    rcases fresh_mark hx.2.2 hx.1.symm h.1 with hf|hf
  · exact hx.1 (he.trans hf.symm)
  · exact h₁ ⟨he.symm, hf.symm⟩
  · exact h₂ ⟨hf.symm, he.symm⟩
  · exact hx.1 (he.trans hf.symm)

lemma entries_le {f : Tuple V r → PairOp V} {a b : ℝ}
    (hd : ∀ (X : Tuple V r) (i j : V), i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b)
    (X : Tuple V r) (H : PairOp V) (i j x z : V) :
    (H i j x z - model a b i j x z) ^ 2 ≤
      (H i j x z - f X i j x z) ^ 2 +
      (if z ∈ fringe X i j x then 0 else H i j x z ^ 2) +
      (if x ∈ fringe X i j z then 0 else H i j x z ^ 2) +
      2 * (if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0 else H i j x z ^ 2) +
      2 * (if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0 else model a b i j x z ^ 2) := by
  have h₁ : 0 ≤ (if z ∈ fringe X i j x then 0 else H i j x z ^ 2) := by
    split <;> positivity
  have h₂ : 0 ≤ (if x ∈ fringe X i j z then 0 else H i j x z ^ 2) := by
    split <;> positivity
  have h₃ := sq_nonneg (H i j x z - f X i j x z)
  by_cases hx : x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X
  · simp only [ite_eq_left hx, mul_zero, add_zero]
    by_cases hs : i = x ∧ j = z
    · obtain ⟨hs₁, hs₂⟩ := hs
      subst x z
      have hm : model a b i j i j = f X i j i j := by simp [model, hx.1, (hd X i j hx).1]
      rw [hm]
      exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
    by_cases ht : i = z ∧ j = x
    · obtain ⟨ht₁, ht₂⟩ := ht
      subst x z
      have hh := (hd X i j ⟨hx.1.symm, hx.2.2, hx.2.1⟩).2
      have hm : model a b i j j i = f X i j j i := by simp [model, hx.1.symm, hh]
      rw [hm]
      exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
    have hm : model a b i j x z = 0 := by simp only [model, hs, ht,↓reduceIte, add_zero]
    rw [hm, sub_zero]
    rcases fresh_case hx hs ht with hz|hz
    · rw [ite_eq_right hz]
      linarith only [h₂, h₃]
    · rw [ite_eq_right hz]
      linarith only [h₁, h₃]
  simp only [hx,↓reduceIte]
  linarith only [h₁, h₂, h₃, sq_nonneg (H i j x z + model a b i j x z)]

end
end Hexagon.Variance

end

-- HexFixedOrbits.lean
section

/-! # The free coordinates of an invariant matrix

Appending the two marked points to a tuple makes one orbit of
all admissible triples. A transposition suffices when only one
of the last two labels varies. Both arguments allow empty orbits.
-/
namespace Hexagon.Variance
open Finset Equiv LowDegree Observe
noncomputable section
variable {V : Type} {r : ℕ} {f : Tuple V r → PairOp V}

/-- The marked data in the variance construction. -/
def marked (X : Tuple V r) (i j : V)
    (h : i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X) : (Fin r ⊕ Bool) ↪ V where
  toFun := Sum.elim X (fun b => if b then i else j)
  inj' := by
    rintro (a|u) (b|v) e
    · exact congrArg Sum.inl (X.injective e)
    · cases v
      · exact (h.2.2 ⟨a, e⟩).elim
      · exact (h.2.1 ⟨a, e⟩).elim
    · cases u
      · exact (h.2.2 ⟨b, e.symm⟩).elim
      · exact (h.2.1 ⟨b, e.symm⟩).elim
    · cases u <;> cases v
      · rfl
      · exact (h.1 e.symm).elim
      · exact (h.1 e).elim
      · rfl

theorem invariant.diagonals [Finite V] (h : invariant f) :
    ∃ a b : ℝ, ∀ (X : Tuple V r) (i j : V),
      i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b := by
  let := Fintype.ofFinite V
  by_cases hex : ∃ (Y : Tuple V r) (u v : V),
      u ≠ v ∧ u ∉ Set.range Y ∧ v ∉ Set.range Y
  · obtain ⟨Y, u, v, hy⟩ := hex
    refine ⟨f Y u v u v, f Y u v v u, fun X i j hx => ?_⟩
    obtain ⟨g, hg⟩ := ExtendTuples.extend (marked Y u v hy) (marked X i j hx)
    have hX : onTuple r g Y = X := Function.Embedding.ext fun t => hg (.inl t)
    have hi : g u = i := hg (.inr true)
    have hj : g v = j := hg (.inr false)
    simpa only [hX, hi, hj] using And.intro (h g Y u v u v) (h g Y u v v u)
  exact ⟨0, 0, fun X i j hi => (hex ⟨X, i, j, hi⟩).elim⟩

variable [DecidableEq V]

theorem invariant.fringe_pair (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ a b : ℝ, ∀ z ∉ fringe X i j x, f X i j x z = a ∧ f X i j z x = b := by
  by_cases hex : ∃ y, y ∉ fringe X i j x
  · obtain ⟨y, hy⟩ := hex
    refine ⟨f X i j x y, f X i j y x, fun z hz => ?_⟩
    let g := swap y z
    have hg (a : V) (ha : a ∈ fringe X i j x) : g a = a :=
      swap_apply_of_ne_of_ne (fun e => hy (e ▸ ha)) (fun e => hz (e ▸ ha))
    have hX : onTuple r g X = X := by
      refine Function.Embedding.ext fun t => hg (X t) ?_
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr
        ⟨t, mem_univ _, rfl⟩)))
    have hi := hg i (by simp [fringe])
    have hj := hg j (by simp [fringe])
    have hx := hg x (by simp [fringe])
    have hyz : g y = z := swap_apply_left _ _
    simpa only [hX, hi, hj, hx, hyz] using And.intro (h g X i j x y) (h g X i j y x)
  exact ⟨0, 0, fun z hz => (hex ⟨z, hz⟩).elim⟩

theorem invariant.fringe_right (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ c : ℝ, ∀ z ∉ fringe X i j x, f X i j x z = c := by
  obtain ⟨a, _, ha⟩ := h.fringe_pair X i j x
  exact ⟨a, fun z hz => (ha z hz).1⟩

theorem invariant.fringe_left (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ c : ℝ, ∀ z ∉ fringe X i j x, f X i j z x = c := by
  obtain ⟨_, b, hb⟩ := h.fringe_pair X i j x
  exact ⟨b, fun z hz => (hb z hz).2⟩

end
end Hexagon.Variance

end

-- HexGeometry.lean
section

/-! # Geometric input for the compression in Lemma 16

The assumptions concern one intermediate rotation at the current
dimension. The conclusion only involves the original letters.
-/
namespace Hexagon
open RotationWord Module

/-- The uniform condition on geometry used in the hexagon argument. -/
def Geometry : Prop :=
  ∀ {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P : ℕ}
    (A : Action J E) (_hp : 100 ≤ P) (_hn : 2 ≤ n) (_hnp : n ≤ P)
    (_hr : finrank ℝ E ≤ P) (_hj : ∀ a, ‖A.step a‖ ≤ (P : ℝ))
    (_hP : A.PowerBound ((P ^ 4) ^ 10) n (error (P ^ 4)))
    (_hR : ∀ u v : List J, u.length ≤ 4 * P → v.length ≤ 4 * P →
      gap (A.rot u) 1 ≤ 1 / 10 → gap (A.rot v) 1 ≤ 1 / 10 →
      gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ 1 / (P : ℝ) ^ 1700)
    (w : List J) (_hw : w.length ≤ 2 * P) (_hlo : cutoff n ≤ gap (A.rot w) 1)
    (_hhi : gap (A.rot w) 1 ≤ 1 / 10) {m : ℕ} (_hm : 1 ≤ m) (_hm' : m ≤ n ^ 2)
    (_hpw : gap (A.rot w ^ m) 1 ≤ 1 / (P : ℝ) ^ 1700),
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P : ℝ) ^ 10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
          1 / (P : ℝ) ^ 1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1 / (P : ℝ) ^ 16

end Hexagon

end

-- HexLastHub.lean
section

/-! # Inputs for the induction on the degree

The smaller actions are only known to be nine-transitive and their
generating sets may be large. All estimates in this part therefore
use the same hypotheses on the action.
-/
namespace Hexagon.Induct
open Real WordBall Equiv Sixteen Diameter
noncomputable section

/-- The frame data used by `Induct`, carrying `symm`, `nine`, `degree`, `large`, `logs`. -/
structure Frame {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  nine : Nine S
  degree : 10 ^ 16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)
  logs : 100000 ≤ log (log (Fintype.card V))

/-- The base given by `⌈(100 / alpha) * log n⌉₊`. -/
def base (n : ℕ) := ⌈(100 / alpha) * log n⌉₊
/-- The mark given by `⌈log n ^ 4⌉₊`. -/
def mark (n : ℕ) := ⌈log n ^ 4⌉₊

/-- A first accurate law at a polynomial radius suffices. -/
def Initial (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ R : ℕ, 1 ≤ R → H * log n ≤ exponent S R →
      ∃ W : ℕ, R ≤ W ∧ log W ≤ log R + B * log n ∧
        (Small S W ∨ Sixteen.Ready S W (base n))

/-- Stop at the first smaller action, before applying induction. -/
def First (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → H * log n ≤ exponent S W → Sixteen.Ready S W (base n) →
      ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + B * log n ∧
        (Small S R ∨ 4 * (mark n : ℝ) ≤ exponent S R ∨ Child S R H (19 * log (log n)))

/-- The uniform condition on prefix used in the induct argument. -/
def Prefix (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → Middle.target n ≤ exponent S W →
      Sixteen.Ready S W (mark n) → Last.PrefixInput S W (1 / log (log n)) c

/-- The uniform condition on recurse used in the induct argument. -/
def Recurse (V : Type) [Fintype V] [DecidableEq V] (H C : ℝ) : Prop :=
  ∀ (Y : Finset V) (P : Finset (Perm ↥Y)), 9 ≤ Y.card → Y.card < Fintype.card V →
    (∀ g ∈ P, g⁻¹ ∈ P) → Nine P → H * log Y.card ≤ exponent P 1 →
    Covers P ⌊budget Y.card C⌋₊

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {R W : ℕ} {A B C H : ℝ}

theorem Frame.nine_le (h : Frame S) : 9 ≤ Fintype.card V :=
  le_trans (by decide) h.degree

theorem Frame.pos (h : Frame S) : 0 < log (Fintype.card V) := by
  linarith only [h.large]

theorem Recurse.specialize (ih : Recurse V H C) : Middle.Induction V H C :=
  fun Y P hy hlt _ _ => ih Y P hy hlt

end
end Hexagon.Induct

end

-- HexLastLarge.lean
section

/-! # A large order from one accurate law

Use one disjoint cycle of each length through ⌈10 log n⌉. The direct
sum of finite cyclic types records all marked points and avoids a
choice of labels for the rest. -/
namespace Hexagon.Middle
open Equiv Finset Real WordBall LowDegree

theorem many_lengths {n m : ℕ} (hL : 100000000 ≤ log n)
    (hm : m = ⌈10 * log n⌉₊) :
    n < Nat.lcmUpto m ∧ m ^ 2 ≤ ⌈log n ^ 4⌉₊ := by
  have hp : 0 < log n := by linarith only [hL]
  have hl : 10 * log n ≤ (m : ℝ) := hm.symm ▸ Nat.le_ceil _
  constructor
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr
      ((by decide : 0 < 100000000).trans_le (Five.n_of_log _ hL))
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < ((m : ℝ) + 1) / 4)
    rw [log_div (by positivity) (by norm_num)] at hlog
    have hg := Chebyshev.psi_ge m
    rw [Chebyshev.psi_eq_log_lcmUpto] at hg
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply (log_lt_log_iff hn (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))).mp
    linarith only [hl, hL, hg, hlog, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]
  · have hs : (m : ℝ) ≤ (log n) ^ 2 := by
      rw [hm]
      have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * log n by positivity)
      nlinarith only [h, hL]
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
      ((show ((log n) ^ 2) ^ 2 = log n ^ 4 by ring).le.trans (Nat.le_ceil _))

/-- The blocks given by `Σ i : Fin m, Fin (i.val + 1)`. -/
abbrev Blocks (m : ℕ) := Σ i : Fin m, Fin (i.val + 1)

theorem blocks_fit (m : ℕ) : Fintype.card (Blocks m) ≤ m ^ 2 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin m, m := sum_le_sum fun i _ => by rw [Fintype.card_fin]; exact i.isLt
    _ = m ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sq]

variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W D m : ℕ}

omit [Fintype V] [DecidableEq V] in
open Fin.NatCast in
theorem forced_order (e : Blocks m ↪ V) (g : Perm V)
    (hg : ∀ (i : Fin m) (j : Fin (i.val + 1)), g (e ⟨i, j⟩) = e ⟨i, j + 1⟩) :
    Nat.lcmUpto m ∣ orderOf g := by
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hd
  let i : Fin m := ⟨d-1, by omega⟩
  have h (k : ℕ) : (g ^ k) (e ⟨i, 0⟩) = e ⟨i, (Nat.cast k : Fin (i.val + 1))⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : (Nat.cast k : Fin (i.val + 1)) + 1 = Nat.cast (k + 1) := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_natCast, Fin.val_natCast, Fin.val_one',← Nat.add_mod]
      rw [pow_succ', Perm.mul_apply, ih, hg, hsucc]
  have hp := h (orderOf g)
  rw [pow_orderOf_eq_one, Perm.one_apply] at hp
  have ht : (Nat.cast (orderOf g) : Fin (i.val + 1)) = 0 := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective hp.symm)).2
  have ha := Fin.natCast_eq_zero.mp ht
  rwa [show i.val + 1 = d by unfold i; simp; omega] at ha

end Hexagon.Middle

end

-- HexLastMimic.lean
section

/-! # A law on words fixing a prefix

The two laws below can be supported on permutations with exactly the
same number of moved points. This lets the orbit argument use a
constant multiplier for every edge of a path.
-/
namespace Hexagon.Anchor
open Equiv Real LowDegree Law WordBall Induct
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ}

/-- The width given by `⌈10 * log n⌉₊`. -/
def width (n : ℕ) := ⌈10 * log n⌉₊
/-- The error given by `exp (-1000 * (log n) ^ 2)`. -/
def error (n : ℕ) := exp (-1000 * (log n) ^ 2)

/-- The uniform condition `∀ j, g (P j) = P j`. -/
def fixes (P : Tuple V i) (g : Perm V) : Prop := ∀ j, g (P j) = P j

/-- The uniform condition `∀ g h : Perm V, (∀ x ∈ U, g x = h x) → f g = f h`. -/
def localOn (U : Finset V) (f : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ x ∈ U, g x = h x) → f g = f h

/-- The witness data used by `Anchor`, carrying `κ`, `ρ`, `d`, `many`, `supported`. -/
structure Witness (S : Finset (Perm V)) (R : ℕ) (P : Tuple V i) where
  /-- The `κ` component of `Witness`, of type `Prob V`. -/
  κ : Prob V
  /-- The `ρ` component of `Witness`, of type `Prob V`. -/
  ρ : Prob V
  /-- The `d` component of `Witness`, of type `ℕ`. -/
  d : ℕ
  many : 51 * Fintype.card V < 100 * d
  supported : κ.Supported S (4 * R)
  fixed : ∀ g, κ.w g ≠ 0 → fixes P g ∧ g.supportFinset.card = d
  model : ∀ g, ρ.w g ≠ 0 → fixes P g ∧ g.supportFinset.card = d
  symm : ∀ t, fixes P t → ∀ g, ρ.w (t * g * t⁻¹) = ρ.w g
  approx : ∀ U : Finset V, U.card ≤ width (Fintype.card V) →
    ∀ f : Perm V → ℝ, localOn U f → (∀ g, |f g| ≤ 1) →
      |κ.E f - ρ.E f| ≤ error (Fintype.card V)

/-- The existence condition on law used in the anchor argument. -/
def law (S : Finset (Perm V)) (R i : ℕ) : Prop :=
  ∃ G : Finset (Tuple V i),
    ((Finset.univ \ G).card : ℝ) ≤ error (Fintype.card V) * Fintype.card (Tuple V i) ∧
      ∀ P ∈ G, Nonempty (Witness S R P)

/-- The uniform condition on lemma seven used in the anchor argument. -/
def LemmaSeven : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ R : ℕ, 1 ≤ R → Middle.target n ≤ exponent S R →
      Sixteen.Ready S R (mark n) → ¬ Small S (12 * R) →
      ∀ i : ℕ, (i : ℝ) ≤ (1-(log (exponent S R) / log n) / 100000000 / 4) * exponent S R →
      law S R i

end
end Hexagon.Anchor

end

-- HexLastSecond.lean
section

/-! # Constructing the retained word in one polynomial enlargement -/
namespace Hexagon.Induct
open Equiv Finset Real WordBall BoundaryDecay Middle
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ}

theorem mark_bounds (h : Frame S) :
    let n := Fintype.card V
    let L := log n
    L ≤ (base n : ℝ) ∧ base n ≤ mark n ∧ mark n ≤ n ∧
      (mark n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) ∧
      (mark n : ℝ) ≤ Middle.target n ∧ log (mark n) ≤ 10 * log L := by
  intro n L
  have hl : 100000000 ≤ L := h.large
  have hl' : 1 ≤ L := by linarith only [hl]
  have ha : 100000 ≤ log L := h.logs
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 9) h.nine_le)
  have hb : (base n : ℝ) ≤ L ^ 3 := (Sixteen.start_degree n hl ha).2.2.1
  have hm : L ^ 4 ≤ (mark n : ℝ) := Nat.le_ceil _
  have hs : (mark n : ℝ) ≤ L ^ 5 := by
    have hu : 4 * (mark n : ℝ) ≤ 5 * L ^ 4 := (Sixteen.threshold n hl).1
    rw [pow_succ L 4]
    linarith only [hu, mul_le_mul_of_nonneg_left hl (show 0 ≤ L ^ 4 by positivity), hm,
      show 0 ≤ L ^ 4 by positivity]
  have hL : L ≤ (base n : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    unfold L
    norm_num [alpha, eta]
    linarith only [h.pos]
  have hM : base n ≤ mark n := Nat.cast_le.mp
    (hb.trans ((pow_le_pow_right₀ hl' (by decide : 3 ≤ 4)).trans hm))
  have hp := (zero_lt_one.trans_le hl').trans_le (hL.trans (Nat.cast_le.mpr hM))
  have hc : (mark n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
    have hbound := (Sixteen.threshold n hl).1.trans (Sixteen.threshold n hl).2.1
    exact (le_mul_of_one_le_left hp.le (by norm_num : (1 : ℝ) ≤ 4)).trans
      (hbound.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have ht := log_le_log hp hs
  rw [log_pow, Nat.cast_ofNat] at ht
  refine ⟨hL, hM, Nat.cast_le.mp (hc.trans ((rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1 : ℝ) / 1000 ≤ 1)).trans_eq (rpow_one _))), hc,?_, by linarith only [ht, ha]⟩
  change (mark n : ℝ) ≤ exp (L / log L)
  rw [← log_le_iff_le_exp hp, le_div_iff₀ (by linarith only [ha] : 0 < log L)]
  have hh : 5 * (log L) ^ 2 ≤ L := by
    have hu := log_le_sub_one_of_pos (by positivity : 0 < √L / 10)
    rw [log_div (by positivity) (by norm_num), log_sqrt (by positivity)] at hu
    have h10 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    have hh : 3 * log L ≤ √L := by linarith only [hu, h10, ha]
    have hn := pow_le_pow_left₀ (by linarith only [ha]) hh 2
    rw [sq_sqrt (by positivity)] at hn
    linarith only [hn, sq_nonneg (log L)]
  linarith only [hh, mul_le_mul_of_nonneg_right ht (by linarith only [ha] : 0 ≤ log L)]

end Hexagon.Induct

end

-- HexLastSeed.lean
section

/-! # A single separating point for the two generators

Coding a lift by its inverse at one point and its two commutators
suffices. All the binary words in the two generators must have
distinct images at the chosen point. -/
namespace Hexagon.Seed
open Finset Equiv Real WordBall LowDegree BoundaryDecay Twelve
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
    {S : Finset (Perm V)} {U W j : ℕ} {F : ℝ}

theorem separate (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hf : ∀ g ∈ ball S (2 * W), g ≠ 1 → ((fixed g).card : ℝ) ≤ F)
    (hu : 0 ≤ F) (hc : (Fintype.card ι : ℝ) ^ 2 * F < Fintype.card V)
    (g : ι → Perm V) (hg : ∀ a, g a ∈ ball S W) (hi : Function.Injective g) :
    ∃ z : V, Function.Injective fun a => g a z := by
  classical
  let bad (p : ι × ι) := if p.1 = p.2 then (∅ : Finset V) else fixed ((g p.2)⁻¹ * g p.1)
  have hh (p : ι × ι) : ((bad p).card : ℝ) ≤ F := by
    unfold bad
    split
    · simpa using hu
    · rename_i hne
      exact hf _ (quotient_mem hs (hg p.1) (hg p.2)) (fun h => hne (hi (inv_mul_eq_one.mp h).symm))
  have hsmall : (univ.biUnion bad).card < Fintype.card V := by
    refine Nat.cast_lt (α:=ℝ) |>.mp (lt_of_le_of_lt ?_ hc)
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    exact (sum_le_sum fun p _ => hh p).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sq])
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.biUnion bad).card < (univ : Finset V).card by simpa using hsmall)
  refine ⟨z, fun a b he => ?_⟩
  by_contra hne
  apply hz
  refine mem_biUnion.mpr ⟨(a, b), mem_univ _,?_⟩
  simp only [bad, hne,↓reduceIte]
  exact mem_filter.mpr ⟨mem_univ _, (show (g b)⁻¹ (g a z) = z by
    rw [show g a z = g b z from he]; exact (g b).symm_apply_apply _)⟩

/-- The filtered set `(ball S (8 * U)).filter (fun g => onTuple j g x = x)` used by `Seed`. -/
def stab (S : Finset (Equiv.Perm V)) (U : ℕ) (x : Tuple V j) :=
  (ball S (8 * U)).filter (fun g => onTuple j g x = x)

/-- Each tuple image has at least as many representatives as there
are short words fixing the original tuple. -/
theorem product_count (x : Tuple V j) :
    (Eleven.imagesOf S U x).card * (stab S U x).card ≤ (ball S (10 * U)).card := by
  let Y := Eleven.imagesOf S U x
  have hy (y : ↥Y) : ∃ g ∈ ball S U, onTuple j g x = y.val :=
    mem_image.mp y.property
  choose g hg he using hy
  let f : ↥Y × ↥(stab S U x) → ↥(ball S (10 * U)) :=
    fun a => ⟨g a.1 * a.2.val, ball_mono (by omega : U + 8 * U ≤ 10 * U)
      (WordBall.mul_mem (hg a.1) (mem_filter.mp a.2.property).1)⟩
  have hf (a : ↥Y × ↥(stab S U x)) : onTuple j (f a).val x = a.1.val := by
    change onTuple j (g a.1 * a.2.val) x = _
    rw [onTuple_mul, (mem_filter.mp a.2.property).2, he]
  have hinj : Function.Injective f := by
    rintro ⟨y, a⟩ ⟨z, b⟩ h
    have hyz : y = z := Subtype.ext ((hf (y, a)).symm.trans
      ((congrArg (fun t => onTuple j t.val x) h).trans (hf (z, b))))
    subst z
    have hmul : g y * a.val = g y * b.val := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

/-- The comm given by `(v * h)⁻¹ * (h * v)`. -/
def comm (v h : Equiv.Perm V) := (v * h)⁻¹ * (h * v)

theorem comm_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (v h : Equiv.Perm V) (hv : v ∈ ball S (2 * U)) (hh : h ∈ ball S (2 * U))
    (he : ∀ t, v (h (x t)) = h (v (x t))) :
    comm v h ∈ stab S U x := by
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact ball_mono (by omega : 2 * (2 * U + 2 * U) ≤ 8 * U)
      (quotient_mem hs (WordBall.mul_mem hh hv) (WordBall.mul_mem hv hh))
  · have hfix : onTuple j (h * v) x = onTuple j (v * h) x :=
      Function.Embedding.ext fun t => (he t).symm
    rw [comm, onTuple_mul, hfix, ← onTuple_mul, inv_mul_cancel, onTuple_one]

omit [Fintype V] [DecidableEq V] in
theorem commute {a b h : Equiv.Perm V} (he : comm a h = comm b h) :
    (b * a⁻¹) * h = h * (b * a⁻¹) := by
  simp only [comm, mul_inv_rev, mul_assoc] at he
  have he' : a⁻¹ * (h * a) = b⁻¹ * (h * b) := mul_left_cancel he
  suffices ((b * a⁻¹) * h) * a = (h * (b * a⁻¹)) * a from mul_right_cancel this
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  rw [he', mul_inv_cancel_left]

omit [Fintype V] [DecidableEq V] in
lemma comm_prod (d : Perm V) (h : Bool → Perm V) (he : ∀ b, d * h b = h b * d)
    (w : List Bool) : d * (w.map h).prod = (w.map h).prod * d := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons,← mul_assoc, he, mul_assoc, ih, mul_assoc]

theorem code (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V j)
    (hx : Fintype.card (Tuple V j) < 2 * (Eleven.imagesOf S U x).card)
    (t : ℕ) (ht : 1 ≤ t) (htj : 2 * t ≤ j)
    (hf : ∀ g ∈ ball S (2 * (2 * U * t)), g ≠ 1 → ((fixed g).card : ℝ) ≤ F)
    (hF : 0 ≤ F) (hlo : F < (2 : ℝ) ^ t) (hhi : ((2 : ℝ) ^ t) ^ 2 * F < Fintype.card V) :
    ∃ C : ℕ, 1 ≤ C ∧ (j-2 * t).factorial ≤ Fintype.card V * C ^ 25 ∧
      (Fintype.card V).descFactorial j * C ≤ 2 * (ball S (10 * U)).card := by
  obtain ⟨h, _, v, words, hb, _, hv, hvB, hcomm, hw, hi, _⟩ := seeds hs x hx t ht htj
  let f (a : Fin t → Bool) := ((words a).map h).prod
  have hw' (a) : f a ∈ ball S (2 * U * t) :=
    ball_mono (Nat.mul_le_mul_left _ (hw a)) (word_length hb _)
  obtain ⟨z, hz⟩ := separate hs hf hF (by simpa using hhi :
    (Fintype.card (Fin t → Bool) : ℝ) ^ 2 * F < Fintype.card V) f hw' hi
  have hc : 1 ≤ (stab S U x).card := card_pos.mpr
    ⟨1, mem_filter.mpr ⟨one_mem _ _, onTuple_one _ _⟩⟩
  refine ⟨(stab S U x).card, hc,?_,?_⟩
  · let enc (a : Perm (Fin (j-2 * t))) : V × (Bool → ↥(stab S U x)) :=
      ((v a)⁻¹ z, fun b => ⟨comm (v a) (h b),
        comm_mem hs x _ _ (hvB a) (hb b) (hcomm a b)⟩)
    have hinj : Function.Injective enc := by
      intro a b he
      have he' : (v a)⁻¹ z = (v b)⁻¹ z := congrArg Prod.fst he
      let d := v b * (v a)⁻¹
      have hbase : d z = z := by
        change v b ((v a)⁻¹ z) = z
        rw [he']
        exact (v b).apply_symm_apply _
      have heq (i) : d * h i = h i * d :=
        commute (congrArg Subtype.val (congrFun (congrArg Prod.snd he) i))
      have hball : d ∈ ball S (2 * (2 * U * t)) := by
        have hl := Nat.le_mul_of_pos_right (2 * U) ht
        exact ball_mono (by omega : 2 * U + 2 * U ≤ 2 * (2 * U * t))
          (WordBall.mul_mem (hvB b) (inv_mem hs (hvB a)))
      have hone : d = 1 := by
        by_contra hdne
        have hh : Fintype.card (Fin t → Bool) ≤ (fixed d).card := by
          refine Fintype.card_le_of_injective
            (fun w => (⟨f w z, mem_filter.mpr ⟨mem_univ _,?_⟩⟩ : ↥(fixed d))) ?_ |>.trans_eq
              (Fintype.card_coe _)
          · change (d * f w) z = f w z
            rw [show d * f w = f w * d from comm_prod d h heq (words w), Perm.mul_apply, hbase]
          · exact fun a b h => hz (congrArg Subtype.val h)
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hh
        exact hlo.not_ge ((by exact_mod_cast hh : (2 : ℝ) ^ t ≤ (fixed d).card).trans (hf d hball
          hdne))
      exact hv (mul_inv_eq_one.mp hone).symm
    have hcard := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Fintype.card_perm, Fintype.card_fin] at hcard
    exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by decide)))
  · rw [WordBall.label_card] at hx
    refine (Nat.mul_le_mul_right _ hx.le).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (product_count x)

end
end Hexagon.Seed

end

-- HexLastSlice.lean
section

/-! # Restricting a transition matrix to one movement count

No regularity of a conjugacy class is assumed. A single relatively
frequent positive movement count suffices, at a loss of order n.
-/
namespace Hexagon.Anchor
open Equiv LowDegree Finset Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {s d : ℕ} {δ : ℝ}

theorem conjugate_size (h g : Perm V) :
    (h * g * h⁻¹).supportFinset.card = g.supportFinset.card := by
  have he : (h * g * h⁻¹).supportFinset = g.supportFinset.map h.toEmbedding := by
    ext x
    rw [Perm.mem_supportFinset_iff, mem_map]
    constructor
    · intro hx
      refine ⟨h⁻¹ x, Perm.mem_supportFinset_iff.mpr ?_, h.apply_symm_apply x⟩
      intro h'
      apply hx
      rw [Perm.mul_apply, Perm.mul_apply, h']
      exact h.apply_symm_apply x
    · rintro ⟨y, hy, rfl⟩
      change h (g (h⁻¹ (h y))) ≠ h y
      simpa using (Perm.mem_supportFinset_iff.mp hy)
  rw [he, card_map]

/-- The cut given by `if g.supportFinset.card = d then p.w g else 0`. -/
def cut (p : Prob V) (d : ℕ) (g : Perm V) := if g.supportFinset.card = d then p.w g else 0
/-- The sum over `g` of `cut p d g`. -/
def weight (p : Prob V) (d : ℕ) := ∑ g, cut p d g

theorem cut_nn (p : Prob V) (d : ℕ) (g : Perm V) : 0 ≤ cut p d g := by
  unfold cut
  split
  · exact p.nonneg g
  exact le_rfl

theorem choose_weight (p : Prob V) (hn : 1 < Fintype.card V) (hp : p.w 1 ≤ 1 / 2) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card V ∧ 1 / 2 ≤ Fintype.card V * weight p d := by
  let n := Fintype.card V
  have ht : ∑ d ∈ range (n + 1), weight p d = 1 := by
    unfold weight
    rw [sum_comm]
    refine Eq.trans ?_ p.total
    refine sum_congr rfl fun g _ => ?_
    have hg : g.supportFinset.card ∈ range (n + 1) :=
      mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
    simp [cut, hg]
  have hz : weight p 0 = p.w 1 := by simp [weight, cut]
  let D := (range (n + 1)).erase 0
  have h0 : 0 ∈ range (n + 1) := mem_range.mpr (by omega)
  have hc : D.card = n := by unfold D; rw [card_erase_of_mem h0, card_range]; omega
  obtain ⟨d, hd, hm⟩ := D.exists_max_image (weight p)
    ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_range.mpr (by unfold n; omega)⟩⟩
  have ha : (∑ k ∈ D, weight p k) + weight p 0 = 1 :=
    (sum_erase_add _ _ h0).trans ht
  have hb := sum_le_sum hm
  rw [sum_const, nsmul_eq_mul, hc] at hb
  obtain ⟨hd', h⟩ := mem_erase.mp hd
  exact ⟨d, Nat.pos_of_ne_zero hd', Nat.le_of_lt_succ (mem_range.mp h),
    by change 1 / 2 ≤ (n : ℝ) * weight p d; linarith only [ha, hb, hz, hp]⟩

/-- The numerical conditioned used in the anchor estimate. -/
def conditioned (p : Prob V) (d : ℕ) (h : 0 < weight p d) : Prob V where
  w g := cut p d g / weight p d
  nonneg g := div_nonneg (cut_nn p d g) h.le
  total := by rw [← sum_div]; exact div_self h.ne'

theorem conditioned_mem {p : Prob V} {h : 0 < weight p d} {g : Perm V}
    (hg : (conditioned p d h).w g ≠ 0) : p.w g ≠ 0 ∧ g.supportFinset.card = d := by
  by_cases he : g.supportFinset.card = d
  · exact ⟨fun hz => hg (by simp [conditioned, cut, he, hz]), he⟩
  exact False.elim (hg (by simp [conditioned, cut, he]))

/-- The sum over `g` of `if onTuple s g z = t then cut p d g else 0`. -/
def entry (p : Prob V) (d : ℕ) (z t : Tuple V s) :=
  ∑ g, if onTuple s g z = t then cut p d g else 0

theorem entry_le (p : Prob V) (d : ℕ) (z t : Tuple V s) : |entry p d z t| ≤ 1 := by
  have h : 0 ≤ entry p d z t :=
    sum_nonneg fun g _ => by
      split
      · exact cut_nn p d g
      · exact le_rfl
  rw [abs_of_nonneg h]
  refine le_trans ?_ p.total.le
  refine sum_le_sum fun g _ => ?_
  unfold cut
  split_ifs <;> first | exact le_rfl | exact p.nonneg _

omit [DecidableEq V] in
theorem test_lift (hs : s ≤ Fintype.card V) (U : Finset V) (hu : U.card ≤ s)
    (f : Perm V → ℝ) (hf : localOn U f) (hb : ∀ g, |f g| ≤ 1) :
    ∃ (z : Tuple V s) (a : Tuple V s → ℝ), (∀ t, |a t| ≤ 1) ∧
      ∀ g : Perm V, f g = a (onTuple s g z) := by
  classical
  obtain ⟨B, hB, hc⟩ := exists_superset_card_eq hu hs
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hc)).symm
  let z : Tuple V s := e.toEmbedding.trans (Function.Embedding.subtype _)
  let a (t : Tuple V s) := if h : ∃ g, onTuple s g z = t then f h.choose else 0
  refine ⟨z, a, fun t => ?_, fun g => ?_⟩
  · unfold a
    split
    · exact hb _
    simp
  have hex : ∃ g', onTuple s g' z = onTuple s g z := ⟨g, rfl⟩
  unfold a
  rw [dite_eq_left hex]
  apply hf
  intro x hx
  obtain ⟨j, hj⟩ := e.surjective ⟨x, hB hx⟩
  have hh : g (e j).val = hex.choose (e j).val := DFunLike.congr_fun hex.choose_spec.symm j
  rwa [hj] at hh

theorem test_compare {p q : Prob V} (hs : s ≤ Fintype.card V) (hδ : 0 ≤ δ)
    (he : ∀ z t : Tuple V s, |entry p d z t - entry q d z t| ≤ δ)
    (U : Finset V) (hu : U.card ≤ s) (f : Perm V → ℝ) (hf : localOn U f)
    (hb : ∀ g, |f g| ≤ 1) :
    |(∑ g, cut p d g * f g) - (∑ g, cut q d g * f g)| ≤ (Fintype.card V : ℝ) ^ s * δ := by
  obtain ⟨z, a, ha, h⟩ := test_lift hs U hu f hf hb
  have hsum (u : Prob V) : (∑ g, cut u d g * f g) = ∑ t, entry u d z t * a t := by
    simp only [entry, sum_mul]
    rw [sum_comm (s := (univ : Finset (Tuple V s)))]
    exact sum_congr rfl fun g _ => by simp [h g, ite_mul]
  rw [hsum, hsum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Tuple V s, δ := by
      refine sum_le_sum fun t _ => ?_
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ha t)).trans (he z t)
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, label_card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow _ _) hδ

theorem condition_compare {p q : Prob V} {a b : ℝ}
    (hp : 0 < weight p d) (hq : 0 < weight q d)
    (h₁ : |weight p d - weight q d| ≤ a) (h₂ : 2 * a ≤ b * weight p d)
    (f : Perm V → ℝ) (hb : ∀ g, |f g| ≤ 1)
    (h₃ : |(∑ g, cut p d g * f g) - (∑ g, cut q d g * f g)| ≤ a) :
    |(conditioned p d hp).E f - (conditioned q d hq).E f| ≤ b := by
  have he (u : Prob V) (h : 0 < weight u d) :
      weight u d * (conditioned u d h).E f = ∑ g, cut u d g * f g := by
    rw [Prob.E, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    change _ * (cut u d g / weight u d * f g) = _
    rw [← mul_assoc, mul_div_cancel₀ _ h.ne']
  rw [← he p hp,← he q hq] at h₃
  have h₄ := mul_le_of_le_one_right (abs_nonneg (weight p d-weight q d))
    ((conditioned q d hq).abs_E_le f hb)
  rw [← abs_mul] at h₄
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← show ∀ x, |weight p d * x| = weight p d*|x| from
    fun x => by rw [abs_mul, abs_of_pos hp]]
  apply abs_le.mpr
  constructor <;> linarith only [h₂, (abs_le.mp (h₄.trans h₁)).1, (abs_le.mp (h₄.trans h₁)).2,
    (abs_le.mp h₃).1, (abs_le.mp h₃).2]

end
end Hexagon.Anchor

end

-- HexLastToEnd.lean
section

/-! # Reaching the retained degree and leaving the middle range

The iteration on the sum of the logs also handles the one-time
increase to the marked degree. The first coordinate is constant
in this application.
-/
namespace Hexagon.Induct
open Real Equiv WordBall Diameter Sixteen Middle
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {W : ℕ} {H C : ℝ}

theorem up_to_mark (h : Frame S) (hw : 1 ≤ W)
    (ht : 4 * (mark (Fintype.card V) : ℝ) ≤ exponent S W)
    (hr : Sixteen.Ready S W (base (Fintype.card V))) :
    let n := Fintype.card V
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10 ^ 26 * log n ∧
      (Small S R ∨ Sixteen.Ready S R (mark n)) := by
  intro n
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  obtain ⟨hd, hb, hm, hcap, hmt, _⟩ := mark_bounds h
  have hd' : 1 ≤ base n := by
    exact_mod_cast (show 1 ≤ (base n : ℝ) by change L ≤ (base n : ℝ) at hd; linarith only [hL, hd])
  let Good (R d : ℕ) := base n ≤ d ∧ d ≤ mark n ∧ Sixteen.Ready S R d
  let Done (R : ℕ) := Small S R ∨ Sixteen.Ready S R (mark n)
  refine Middle.loop (fun _ => 1) Good Done hL hw
    (show Good W (base n) from ⟨le_rfl, hb, hr⟩) ?_ ?_ ?_
  · intro R d _ hg
    exact ⟨le_rfl, hd'.trans hg.1, (Nat.cast_le.mpr hg.2.1).trans hmt⟩
  · intro R _ ha
    have hp : 0 < L / log L := div_pos hl (by linarith only [show 100000 ≤ log L from h.logs])
    exact False.elim ((one_lt_exp_iff.mpr hp).not_ge ha)
  intro R d hwr hg _
  obtain ⟨hbd, hdm, hrd⟩ := hg
  have hR := hw.trans hwr
  have h₂ : 2 * R ≤ rad R L 10 := by
    simpa only [rad, pow_zero, mul_one] using
      rad_factor R hL (by decide : 2 ≤ 100000000) (by decide : 0 < 10)
  have hc := rad_cost R 10 L hR (by decide) hL
  by_cases hns : Small S (2 * R)
  · have hp : 0 < ((2 * R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Or.inl ⟨2 * R, by omega, (log_le_log hp (Nat.cast_le.mpr h₂)).trans hc, Or.inl hns⟩
  have hno : NoSmall S R := by
    intro g hg hne
    by_contra! hle
    apply hns
    refine ⟨g, hg, hne,?_⟩
    rwa [show g.supportFinset = Finset.univ.filter (fun x => g x ≠ x) by ext; simp]
  have hmark : (mark n : ℝ) ≤ (1-eta) * exponent S R := by
    have hh := ht.trans (exp_mono S h.large hwr)
    change 4 * (mark n : ℝ) ≤ exponent S R at hh
    norm_num [eta]
    linarith only [hh, Nat.cast_nonneg (α:=ℝ) (mark n)]
  have hbase : (100 / alpha) * log (Fintype.card V) ≤ (base n : ℝ) := Nat.le_ceil _
  rcases extend_law h.symm hno hL (hbase.trans (Nat.cast_le.mpr hbd))
    (hdm.trans hm) hmark hcap hrd with ⟨e, he, hem, hgap, hready⟩ | ⟨hfull, _⟩
  · exact Or.inr ⟨rad R L 10, e, by omega, hc, ⟨hbd.trans he.le, hem, hready⟩,
      by simpa only [log_one, zero_add] using hgap⟩
  · exact Or.inl ⟨rad R L 10, by omega, hc, Or.inr hfull⟩

end Hexagon.Induct

end

-- HexLastTrace.lean
section

/-! # Averaging the error over the last coordinate

A first collision contributes the average diagonal of the collision
matrix over the permitted last points. The trace bound on the full
space survives both relabelling and averaging over supersets. -/

namespace Hexagon.Pairing
open Finset LowDegree PrefixMixing MatrixTransfer WordBall
open Law Law.Prob StepBridge TupleSplit _root_.BabaiDiameter.Complement Ten
open WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {i m : ℕ}

theorem relabel_trace (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Prob V) (M : Rows (Entry V m 1)) {B : ℝ}
    (hM : ∀ Q : Layer V m, (∑ z : V, M (Q, WordBall.single z, WordBall.single z)) ≤
      B) (x : Tuple V i) :
    (∑ z : V, relabel i σ.w M (index x, WordBall.single z, WordBall.single z)) ≤ B := by
  have he (z : V) : relabel i σ.w M (index x, WordBall.single z, WordBall.single z) =
      ∑ h : Equiv.Perm V, ∑ Q : Layer V m,
        ClassWalk.coeff i m σ.w x h Q * M (Q, WordBall.single (h z), WordBall.single (h z)) := by
    unfold relabel
    rw [walk_apply]
    apply sum_congr rfl
    intro h _
    change σ.w h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
      ∑ Q : Layer V m, if (onLayer i h (index x)).val ⊆ Q.val then
        M (Q, WordBall.single (h z), WordBall.single (h z)) else 0) = _
    rw [← mul_assoc, mul_one_div, mul_sum]
    apply sum_congr rfl
    intro Q _
    unfold ClassWalk.coeff
    split
    · rfl
    · rw [zero_mul, mul_zero]
  simp only [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ h, σ.w h * B := by
      refine sum_le_sum fun h _ => ?_
      rw [sum_comm,← ClassWalk.coeff_sum hi hm σ.w x h, sum_mul]
      refine sum_le_sum fun Q _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (ClassWalk.coeff_nonneg σ.w σ.nonneg x h Q)
      rw [Equiv.sum_comp h (fun z => M (Q, WordBall.single z, WordBall.single z))]
      exact hM Q
    _ = _ := by rw [← sum_mul, σ.total, one_mul]

lemma valid_one {x : Tuple V i} {z : Fin 1 → V} (hz : z 0 ∈ outside x) :
    valid (prefixRow x) z := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro j
  rw [show j = 0 from Subsingleton.elim _ _]
  exact mem_outside.mp hz

lemma last_outside (y : Tuple V (i + 1)) :
    right y 0 ∈ outside (left y) :=
  mem_outside.mpr ((ok y).2 0)

lemma outside_size (x : Tuple V i) : (outside x).card = Fintype.card V - i := by
  rw [← Fintype.card_coe, Complement.card]

lemma row_const {x : Tuple V i} {v : V} (hv : v ∈ outside x)
    (f : Tuple V (i + 1) → ℝ) :
    rowTest f x (fun _ => v) =
      f (TupleSplit.join x (fun _ : Fin 1 => v) (valid_one (z := fun _ => v) hv)) := by
  unfold rowTest
  rw [dite_eq_left (valid_one (z := fun _ => v) hv)]

omit [DecidableEq V] in
lemma denom_pos (hi : i < Fintype.card V) :
    0 < ((Fintype.card V-i : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)

omit [DecidableEq V] in
theorem average (hi : i < Fintype.card V) (d : Tuple V i → (Fin 1 → V) → ℝ)
    {l B c : ℝ} (hl : 0 ≤ l) (hd : ∀ x z, 0 ≤ d x z)
    (ht : ∀ x, (∑ z : V, d x (fun _ => z)) ≤ B) :
    av (fun y : Tuple V (i + 1) => l * d (left y) (right y) + c) ≤
      l * B / ((Fintype.card V-i : ℕ) : ℝ) + c := by
  classical
  let f (y : Tuple V (i + 1)) := l * d (left y) (right y) + c
  have h (x : Tuple V i) : bar f x ≤ l * B / ((Fintype.card V-i : ℕ) : ℝ) + c := by
    have hs : (∑ z ∈ outside x, d x (fun _ => z)) ≤ B :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ (outside x)) fun _ _ _ => hd x _).trans (ht x)
    unfold bar
    have he : (∑ y ∈ outside x, rowTest f x (fun _ => y)) =
        ∑ y ∈ outside x, (l * d x (fun _ => y) + c) := by
      refine sum_congr rfl fun y hy => ?_
      rw [row_const hy]
      simp only [f, left_join, right_join]
    rw [he, sum_add_distrib,← mul_sum, sum_const, nsmul_eq_mul, outside_size, add_div,
      mul_div_cancel_left₀ _ (denom_pos hi).ne']
    exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl)
      (denom_pos hi).le) le_rfl
  rw [← av_bar]
  refine (av_mono h).trans_eq ?_
  have hc : (Fintype.card (Tuple V i) : ℝ) ≠ 0 := by
    rw [label_card]
    exact (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi.le)).ne'
  rw [av, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

/-- The centered given by `if z 0 ∈ outside x then rowTest f x z - bar f x else 0`. -/
def centered (f : Tuple V (i + 1) → ℝ) (x : Tuple V i) (z : Fin 1 → V) : ℝ :=
  if z 0 ∈ outside x then rowTest f x z - bar f x else 0

lemma centered_harmonic (hi : i < Fintype.card V) (f : Tuple V (i + 1) → ℝ)
    (x : Tuple V i) : harmonic prefixRow x (centered f x) := by
  constructor
  · intro z hz
    rw [centered, ite_eq_right (fun h => hz (valid_one h))]
  · intro z j
    have hu (y : V) : Function.update z j y = (fun _ => y) := by
      funext k
      rw [show k = j from Subsingleton.elim _ _, Function.update_self]
    simp only [centered, hu]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib,
      sum_const, nsmul_eq_mul, outside_size, bar, mul_div_cancel₀ _ (denom_pos hi).ne', sub_self]

lemma centered_bound (hi : i < Fintype.card V) {f : Tuple V (i + 1) → ℝ}
    (hf : unitTest f) (x : Tuple V i) (z : Fin 1 → V) : |centered f x z| ≤ 1 := by
  unfold centered
  split
  · rename_i hz
    have hb := unit_bar hi hf x
    unfold rowTest
    rw [dite_eq_left (valid_one hz)]
    have hf' := hf (TupleSplit.join x z (valid_one hz))
    exact abs_le.mpr ⟨by linarith only [hb.2, hf'.1], by linarith only [hb.1, hf'.2]⟩
  · simp

/-- The uniform condition on strong used in the pairing argument. -/
def Strong (w : Prob V) (i : ℕ) (a : Tuple V i → (Fin 1 → V) → ℝ) : Prop :=
  ∀ f : Tuple V i → (Fin 1 → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
    (∀ x z, |f x z| ≤ 1) → ∀ x z, |w.E (act f x z)| ≤ a x z

theorem Strong.mean {w : Prob V} {a : Tuple V i → (Fin 1 → V) → ℝ}
    (hw : Strong w i a) (hi : i < Fintype.card V) :
    meanTV w (i + 1) ≤ meanTV w i + av (fun y : Tuple V (i + 1) => a (left y) (right y)) := by
  have row (y : Tuple V (i + 1)) :
      Ten.dist w y ≤ Ten.dist w (left y) + a (left y) (right y) := by
    apply dist_le
    intro f hf
    have h := hw (centered f) (centered_harmonic hi f) (centered_bound hi hf)
      (left y) (right y)
    have he : act (centered f) (left y) (right y) =
        fun g => f (onTuple (i + 1) g y) - bar f (onTuple i g (left y)) := by
      funext g
      unfold act centered
      rw [← left_act, ← right_act, ite_eq_left (last_outside _), row_full]
    rw [he, E_sub] at h
    have h' := eval_le w (left y) (unit_bar hi hf)
    rw [av_bar] at h'
    change |evalRow w y f - evalRow w (left y) (bar f)| ≤ a (left y) (right y) at h
    linarith only [(abs_le.mp h).2, h']
  refine (av_mono row).trans_eq ?_
  rw [av_add, av_left hi]
  rfl

end
end Hexagon.Pairing

end

-- HexLastYoung.lean
section

/-! # Two steps of the conditional walk

Apply the weighted inequality for a product to the two factors in
the cell pairing. This keeps the diagonal entry of the collision
matrix visible until the last point is averaged.
-/
namespace Hexagon.Pairing
open PrefixMixing Finset

variable {G A B C : Type} [Fintype G] [Fintype B] [Fintype C]
    {W : Walk G A B} {l : ℝ}

theorem young (hl : 0 < l) (a b : ℝ) : |a * b| ≤ l * a ^ 2 + b ^ 2 / l := by
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [mul_add, mul_div_cancel₀ _ hl.ne', abs_mul]
  have h := sq_nonneg (l*|a|-|b|)
  have he : l ^ 2 * |a|^2 = l ^ 2 * a ^ 2 := by rw [sq_abs]
  linarith only [h, he, sq_abs b, sq_nonneg (l*|a|), sq_nonneg |b|]

theorem pair (hl : 0 < l) (a b : B → ℝ) :
    |∑ z, a z * b z| ≤ l * PrefixMixing.sq a + PrefixMixing.sq b / l := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold PrefixMixing.sq
  rw [mul_sum, sum_div,← sum_add_distrib]
  exact sum_le_sum fun _ _ => young hl _ _

variable [DecidableEq B]

/-- The point given by `if t = z then (1 : ℝ) else 0`. -/
def point (z : B) (t : B) := if t = z then (1 : ℝ) else 0

theorem diagonal (J : Cells W C) (s : G → Equiv.Perm B) (x : A) (z : B) :
    J.energy s x (point z) = J.matrix s x z z := by
  rw [J.energy_eq_form]
  simp [form, point, mul_ite]

omit [Fintype B] in
theorem diag_nonneg [Finite B] (J : Cells W C) (s : G → Equiv.Perm B) (x : A) (z : B) :
    0 ≤ J.matrix s x z z := by
  let := Fintype.ofFinite B
  rw [← diagonal]
  exact sum_nonneg fun t _ => mul_nonneg (J.wt_nonneg x t) (sum_nonneg fun _ _ => sq_nonneg _)

theorem step (J : Cells W C) (s : G → Equiv.Perm B) (hs : ∀ g z, W.s g z = s g z)
    (hl : 0 < l) {f : A → B → ℝ} {R : ℝ} (hR : ∀ y, PrefixMixing.sq (f y) ≤ R) (x : A) (z : B) :
    |W.step f x z| ≤ l * J.matrix s x z z + R / l := by
  let a := J.action s x (point z)
  have he : W.step f x z = ∑ t, J.wt x t * ∑ y, a t y * f (J.Y x t) y := by
    simpa [point, ite_mul, a] using J.pairing s hs x f (point z)
  rw [he, ← diagonal]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t, J.wt x t * (l * PrefixMixing.sq (a t) + R / l) := by
      refine sum_le_sum fun t _ => ?_
      rw [abs_mul, abs_of_nonneg (J.wt_nonneg x t)]
      exact mul_le_mul_of_nonneg_left ((pair hl (a t) (f (J.Y x t))).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (hR _) hl.le))) (J.wt_nonneg x t)
    _ = _ := by
      unfold Cells.energy
      simp only [a, mul_add, sum_add_distrib,← sum_mul, J.wt_one, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem two (J : Cells W C) (s : G → Equiv.Perm B) (hs : ∀ g z, W.s g z = s g z)
    (hl : 0 < l) {f : A → B → ℝ} (hf : ∀ x z, |f x z| ≤ 1)
    (bad : A → Prop) [DecidablePred bad] {R : ℝ} (hr : 0 ≤ R)
    (hR : ∀ y, ¬ bad y → PrefixMixing.sq (W.step f y) ≤ R) (x : A) (z : B) :
    |(W.step ^[2] f) x z| ≤ W.avg (fun y => if bad y then 1 else 0) x +
      (l * J.matrix s x z z + R / l) := by
  let g (y : A) (u : B) := if bad y then 0 else W.step f y u
  have hg : ∀ y, PrefixMixing.sq (g y) ≤ R := by
    intro y
    by_cases h : bad y
    · simpa [g, h, PrefixMixing.sq] using hr
    · simpa [g, h, PrefixMixing.sq] using hR y h
  have hdiff (y : A) (u : B) :
      |W.step f y u - g y u| ≤ if bad y then 1 else 0 := by
    by_cases h : bad y
    · simpa [g, h] using W.step_le hf y u
    · simp [g, h]
  have ha := W.diff_le hdiff x z
  have hb := step J s hs hl hg x z
  change |W.step (W.step f) x z| ≤ _
  exact (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp ha).1, (abs_le.mp ha).2,
    (abs_le.mp hb).1, (abs_le.mp hb).2]))

end Hexagon.Pairing

end

-- HexObserveAcceptance.lean
section

/-! # Simultaneous control of the size and matrix error of a trial -/
namespace Hexagon.Observe
open Finset Equiv Law Four LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

lemma accepted {I : Type} [Fintype I] (w s E : I → ℝ) {L t : ℝ}
    (hl : 0 < L) (ht : 0 < t) (hnn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hs : ∀ i, s i ≤ t) (he : ∀ i, 0 ≤ E i)
    (hs' : t - (∑ i, w i * s i) ≤ t / 10 ^ 6) (he' : ∑ i, w i * E i ≤ L * t / 10 ^ 20) :
    ∃ H : Finset I, 9 / 10 ≤ ∑ i ∈ H, w i ∧
      ∀ i ∈ H, t / 2 ≤ s i ∧ E i ≤ L * t / 10 ^ 6 := by
  classical
  let good (i : I) := t / 2 ≤ s i ∧ E i ≤ L * t / 10 ^ 6
  let H := univ.filter good
  refine ⟨H,?_, fun i hi => (mem_filter.mp hi).2⟩
  have h (i : I) : w i * (L * t) ≤ (if good i then w i else 0) * (L * t) +
      2 * L * (w i * t - w i * s i) + 10 ^ 6 * (w i * E i) := by
    have h₁ := mul_le_mul_of_nonneg_left (hs i) (mul_nonneg hl.le (hnn i))
    have h₂ := mul_nonneg (hnn i) (he i)
    split
    · linarith only [h₁, h₂]
    rename_i hh
    by_cases hx : t / 2 ≤ s i
    · have hh' := (lt_of_not_ge (fun h' => hh ⟨hx, h'⟩))
      linarith only [h₁, mul_le_mul_of_nonneg_left hh'.le (hnn i)]
    linarith only [h₂, mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le
      (mul_nonneg hl.le (hnn i))]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,
    ← mul_sum,← mul_sum, sum_sub_distrib,← sum_mul, hw, one_mul, one_mul] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hl ht)
  unfold H
  linarith only [hh, mul_le_mul_of_nonneg_left hs' hl.le, he', mul_pos hl ht]

/-- The trial given by `(Tuple V r × S.I) × Perm V`. -/
abbrev Trial (S : Scheme V) (r : ℕ) := (Tuple V r × S.I) × Perm V

/-- The weight given by `prefixWeight p.1.1 * S.w p.1.2 * ξ.w p.2`. -/
def weight (S : Scheme V) (ξ : Prob V) (p : Trial S r) :=
  prefixWeight p.1.1 * S.w p.1.2 * ξ.w p.2

omit [DecidableEq V] in
lemma prefix_total (hr : r ≤ Fintype.card V) :
    ∑ X : Tuple V r, prefixWeight X = 1 := by
  have : Nonempty (Tuple V r) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hr)
  unfold prefixWeight
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

lemma weight_nn (S : Scheme V) (ξ : Prob V) (p : Trial S r) : 0 ≤ weight S ξ p :=
  mul_nonneg (mul_nonneg (by unfold prefixWeight; positivity) (S.nn _)) (ξ.nonneg _)

lemma by_prefix (S : Scheme V) (ξ : Prob V) (F : Trial S r → ℝ) :
    (∑ p, weight S ξ p * F p) =
      ∑ X, prefixWeight X * ∑ i, S.w i * ξ.E (fun h => F ((X, i), h)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [weight, Prob.E, mul_assoc,← mul_sum]

lemma weight_total (S : Scheme V) (ξ : Prob V) (hr : r ≤ Fintype.card V) :
    ∑ p : Trial S r, weight S ξ p = 1 := by
  simpa only [mul_one, Prob.E_const, S.total, prefix_total hr] using
    by_prefix S ξ (fun _ : Trial S r => (1 : ℝ))

lemma weight_size (S : Scheme V) (ξ : Prob V) (hr : r ≤ Fintype.card V) :
    (∑ p : Trial S r, weight S ξ p * ((S.U p.1.2).card : ℝ)) =
      ∑ i, S.w i * ((S.U i).card : ℝ) := by
  rw [by_prefix S ξ (fun p : Trial S r => ((S.U p.1.2).card : ℝ))]
  simp only [Prob.E_const,← sum_mul, prefix_total hr, one_mul]

end
end Hexagon.Observe

end

end BabaiDiameter

namespace BabaiDiameter

-- HexPrefixScore.lean
section

/-! # A single scalar inequality for the product estimate

A path from the input to y via x has mass p x times R x y.
Charge its own contribution to the product of the two logarithmic
losses, and charge all other paths to off-diagonal coincidences.
No truncation of the matrix or of the input is needed.
-/
namespace HexPrefix
open Real Finset
noncomputable section

/-- The excess given by `max 0 (log (n * t))`. -/
def excess (n t : ℝ) := max 0 (log (n * t))
/-- The phi given by `t * excess n t`. -/
def phi (n t : ℝ) := t * excess n t
/-- The sum over `x` of `phi n (p x)`. -/
def loss {X : Type*} [Fintype X] (n : ℝ) (p : X → ℝ) := ∑ x, phi n (p x)

variable {n p r t u : ℝ}

lemma excess_nonneg (n t : ℝ) : 0 ≤ excess n t := le_max_left _ _

lemma excess_le (hn : 1 < n) (ht : 0 ≤ t) (hu : t ≤ 1) : excess n t ≤ log n := by
  apply max_le (log_pos hn).le
  rcases ht.eq_or_lt with he|he
  · rw [← he, mul_zero, log_zero]; exact (log_pos hn).le
  exact log_le_log (by have := zero_lt_one.trans hn; positivity)
    (mul_le_of_le_one_right (zero_lt_one.trans hn).le hu)

theorem excess_mul (hn : 1 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    excess n (p * r) ≤ excess n p * excess n r / log n := by
  have hL := log_pos hn
  have h₀ := zero_lt_one.trans hn
  have hnn := div_nonneg (mul_nonneg (excess_nonneg n p) (excess_nonneg n r)) hL.le
  apply max_le hnn
  rcases (mul_nonneg hp hr).eq_or_lt with he|he
  · rwa [← he, mul_zero, log_zero]
  have ha := pos_of_mul_pos_left he hr
  have hb := pos_of_mul_pos_right he hp
  have h₁ : log (n * r) ≤ excess n r := le_max_right _ _
  have h₂ : log (n * p) ≤ excess n p := le_max_right _ _
  have h₃ := mul_nonneg (sub_nonneg.mpr (excess_le hn hp hp'))
    (sub_nonneg.mpr (excess_le hn hr hr'))
  rw [log_mul h₀.ne' he.ne', log_mul ha.ne' hb.ne', le_div_iff₀ hL]
  rw [log_mul h₀.ne' hb.ne'] at h₁
  rw [log_mul h₀.ne' ha.ne'] at h₂
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ hL.le, mul_le_mul_of_nonneg_left h₂ hL.le]

lemma excess_sum (hn : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    excess n (t + u) ≤ excess n t + n * u := by
  let a := max 1 (n * t)
  have ha : 1 ≤ a := le_max_left _ _
  have ha₀ := zero_lt_one.trans_le ha
  have he : log a ≤ excess n t := by
    rcases le_total 1 (n * t) with h|h
    · rw [show a = n * t from max_eq_right h]; exact le_max_right _ _
    · rw [show a = 1 from max_eq_left h, log_one]; exact excess_nonneg _ _
  have hnu := mul_nonneg hn.le hu
  apply max_le (add_nonneg (excess_nonneg _ _) hnu)
  rcases (add_nonneg ht hu).eq_or_lt with h|h
  · rw [← h, mul_zero, log_zero]; exact add_nonneg (excess_nonneg _ _) hnu
  have h₁ : n * (t + u) ≤ a + n * u := by
    rw [mul_add]; exact add_le_add (le_max_right _ _) le_rfl
  refine (log_le_log (mul_pos hn h) h₁).trans ?_
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < (a + n * u) / a)
  rw [log_div (by positivity) ha₀.ne', add_div, div_self ha₀.ne'] at h₂
  linarith only [h₂, he, div_le_self hnu ha]

lemma charge (hn : 1 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : 0 ≤ u) :
    p * r * excess n (p * r + u) ≤ phi n p * phi n r / log n + n * (p * r) * u := by
  have h := (excess_sum (zero_lt_one.trans hn) (mul_nonneg hp hr) hu).trans
    (add_le_add (excess_mul hn hp hp' hr hr') le_rfl)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hp hr)).trans_eq (by unfold phi; ring)

lemma score_le (hn : 0 < n) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    t * log (n * u) ≤ phi n t + u := by
  rcases ht.eq_or_lt with he|he
  · simpa [phi,← he] using hu
  rcases hu.eq_or_lt with hf|hf
  · rw [← hf, mul_zero, log_zero, mul_zero, add_zero]
    exact mul_nonneg ht (excess_nonneg _ _)
  have h := log_le_sub_one_of_pos (by positivity : 0 < u / t)
  rw [log_div hf.ne' he.ne'] at h
  have ha : log (n * t) ≤ excess n t := le_max_right _ _
  rw [log_mul hn.ne' he.ne'] at ha
  rw [log_mul hn.ne' hf.ne', phi]
  have hb := mul_le_mul_of_nonneg_left h ht
  rw [mul_sub t (u / t), mul_div_cancel₀ _ he.ne'] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left ha ht, ht]

end
end HexPrefix

end

-- HexRotationImpossibility.lean
section

/-! # The small-dimensional obstruction at the parameters of the walk -/
namespace HexRotation
open RotationWord

theorem small_impossible {J E : Type*} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n D d : ℕ} {u h : ℝ}
    (A : RotationWord.Action J E) (w : J → ℝ) (b : RotationWord.Budget n D u)
    (hd : Module.finrank ℝ E ≤ d) (hc : ((128 ^ (d ^ 2) : ℕ) : ℝ) ≤ u)
    (hx : 1 ≤ (d : ℝ) * h * u) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hj : ∀ a, ‖A.step a‖ ≤ u) (hm : ‖∑ a, w a • A.step a‖ ≤ 1 / (D : ℝ) ^ 8)
    (hv : 2 / 5 * ((d : ℝ) * h) ≤ ∑ a, w a * ‖A.step a‖ ^ 2)
    (h41 : HexRotation.Relations A D (RotationWord.error D)) : False := by
  have he : error D ≤ 1 / 100 := by
    have h₁ := mul_le_mul_of_nonneg_right b.large (error_nonneg D)
    linarith only [h₁, b.error_small, error_nonneg D]
  have hc' : ((41 ^ (d ^ 2) : ℕ) : ℝ) ≤ u :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_left (by decide : 41 ≤ 128) _)).trans hc
  have hb (v : List J) (hv : v.length ≤ D) : ‖A.shift v‖ ≤ u ^ 3 := by
    refine (short_displacement A hd h41 he b.pos.le hj v hv).trans ?_
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4)
      (error_nonneg D))).trans (b.label_radius hc')
  exact (b.escape hx).not_ge (A.bounded_moment w hw ht hm hv D hb)

end HexRotation

end

-- HexRotationInvariant.lean
section

/-! # A common almost fixed space and almost invariance

Use the subspace obtained by rounding the product over a selected
list. At the stopping point it is nearly fixed by each average up
to the next length. Conjugation then controls the image of the
subspace under each letter. -/
namespace HexRotation
open RotationWord Module
open scoped RealInnerProductSpace
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : I → End ℝ E} {d : ℕ} {ε δ : ℝ}

lemma chain_fixes (h : ∀ i, Shrinks (F i)) (x : E) (L : List I)
    (hx : ∀ i ∈ L, ‖F i x - x‖ ≤ δ) :
    ‖chain F L x - x‖ ≤ L.length * δ := by
  induction L with
  | nil => simp [chain]
  | cons i L ih =>
    have hb := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    change ‖F i (chain F L x) - x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F i x) _).trans
      (add_le_add ?_ (hx _ List.mem_cons_self))
    rw [← map_sub]
    exact (h i _).trans hb

variable [FiniteDimensional ℝ E]

theorem selected (h : ∀ i, Shrinks (F i)) (he : 0 ≤ ε) (he' : ε ≤ 1 / 4)
    (depth : I → ℕ) (i₀ : I) (hzero : depth i₀ = 0)
    (hP : ∀ L : List I, ∃ P : Submodule ℝ E, L.length ≤ d + 1 →
      ∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε* ‖x‖)
    (hfirst : ∀ P : Submodule ℝ E, (∀ x, ‖F i₀ x - P.starProjection x‖ ≤ ε* ‖x‖) →
      finrank ℝ P < d) :
    ∃ (L : List I) (P : Submodule ℝ E), L.length ≤ d ∧ finrank ℝ P < d ∧
      (∀ i ∈ L, depth i < L.length) ∧
      (∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε* ‖x‖) ∧
      ∀ i, depth i ≤ L.length → ∀ x ∈ P, ‖F i x - x‖ ≤ 8 * ε* ‖x‖ := by
  choose Q hQ using hP
  have h₀ := hfirst (Q [i₀]) (by
    simpa [chain] using hQ [i₀] (by simp))
  obtain ⟨L, hl, hr, ht, hmin⟩ := pick_list (fun L => finrank ℝ (Q L)) depth i₀ hzero h₀
  have hb := hQ L (by omega)
  refine ⟨L, Q L, hl, hr, ht, hb,?_⟩
  intro i hi x hx
  have hc (y : E) : ‖F i ((Q L).starProjection y) - (Q (i::L)).starProjection y‖ ≤
      2 * ε*‖y‖ := by
    have hu := hQ (i::L) (by simp [hl]) y
    change ‖F i (chain F L y) - _‖ ≤ _ at hu
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F i (chain F L y)) _).trans ?_
    rw [← map_sub]
    have hv := h i ((Q L).starProjection y - chain F L y)
    rw [norm_sub_rev ((Q L).starProjection y)] at hv
    linarith only [hv, hu, hb y]
  have hf := fixed_of_rank (by positivity) (by linarith only [he']) hc (hmin i hi) hx
  exact hf.trans_eq (by ring)

theorem chain_invariant {P : Submodule ℝ E} (h : ∀ i, Shrinks (F i)) (V : Rot E)
    (L : List I) (hc : ∀ x, ‖chain F L x - P.starProjection x‖ ≤ ε * ‖x‖)
    (hv : ∀ i ∈ L, ∀ x ∈ P, ‖F i (V x) - V x‖ ≤ 8 * ε * ‖x‖)
    {x : E} (hx : x ∈ P) :
    ‖V x - P.starProjection (V x)‖ ≤ (1 + 8 * (L.length : ℝ)) * ε* ‖x‖ := by
  have ha := chain_fixes h (V x) L (fun i hi => hv i hi x hx)
  have hb := hc (V x)
  rw [V.norm_map] at hb
  rw [norm_sub_rev] at ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ (chain F L (V x)) _).trans
    (by linarith only [ha, hb])

lemma off_diagonal {P : Submodule ℝ E} (V : Rot E) (he : 0 ≤ ε)
    (h : ∀ y ∈ P, ‖V⁻¹ y - P.starProjection (V⁻¹ y)‖ ≤ ε * ‖y‖)
    (x : E) (hx : P.starProjection x = 0) :
    ‖P.starProjection (V x)‖ ≤ ε* ‖x‖ := by
  let y := P.starProjection (V x)
  have hy : y ∈ P := by simp [y]
  have ident : ‖y‖^2 = ⟪V⁻¹ y - P.starProjection (V⁻¹ y), x⟫ := by
    rw [inner_sub_left, P.inner_starProjection_left_eq_right, hx, inner_zero_right, sub_zero,
      ← V.inner_map_map,← rot_mul, mul_inv_cancel, rot_one]
    have hxy := P.inner_starProjection_left_eq_right y (V x)
    rw [P.starProjection_eq_self_iff.mpr hy] at hxy
    exact (real_inner_self_eq_norm_sq y).symm.trans hxy.symm
  change ‖y‖ ≤ _
  by_cases hpos : 0 < ‖y‖
  · apply le_of_mul_le_mul_right _ hpos
    rw [← sq, ident, mul_right_comm ε]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _)))
  exact (not_lt.mp hpos).trans (mul_nonneg he (norm_nonneg _))

theorem projection_commutator {P : Submodule ℝ E} (V : Rot E) (he : 0 ≤ ε)
    (h : ∀ y ∈ P, ‖V y - P.starProjection (V y)‖ ≤ ε * ‖y‖)
    (hi : ∀ y ∈ P, ‖V⁻¹ y - P.starProjection (V⁻¹ y)‖ ≤ ε * ‖y‖)
    (x : E) :
    ‖P.starProjection (V x) - V (P.starProjection x)‖ ≤ 3 * ε* ‖x‖ := by
  have hu := off_diagonal V he hi (x-P.starProjection x) (by
    rw [map_sub, P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _), sub_self])
  have hv := P.norm_starProjection_apply_le x
  have hw := h (P.starProjection x) (by simp)
  rw [map_sub, map_sub] at hu
  rw [norm_sub_rev] at hw
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.starProjection (V (P.starProjection x))) _).trans
    (by linarith only [hu, hw, mul_le_mul_of_nonneg_left hv he,
      mul_le_mul_of_nonneg_left (norm_sub_le x (P.starProjection x)) he])

end HexRotation

end

-- HexRotationMargins.lean
section

/-! # Total error for the center and the selected subspace -/
namespace HexRotation.Scale
noncomputable section
variable {P l : ℕ}

/-- The error when moving an average past all factors, then
comparing its translation to its projection. -/
def cost (P : ℕ) : ℝ :=
  P * (tau P 700 + tau P 1600 * (P : ℝ) ^ 6) + (tau P 700 + 10 * tau P 1600 * (P : ℝ) ^ 5)

lemma cost_nonneg (hp : 100 ≤ P) : 0 ≤ cost P := by
  unfold cost
  have h₁ := positive hp 700
  have h₂ := positive hp 1600
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg P)
    (add_nonneg h₁.le (mul_nonneg h₂.le (by positivity))))
    (add_nonneg h₁.le (mul_nonneg (mul_nonneg (by norm_num) h₂.le) (by positivity)))

lemma cost_bound (hp : 100 ≤ P) :
    cost P ≤ (P : ℝ) ^ 2 * tau P 700 := by
  have h₁ : tau P 1600 * (P : ℝ) ^ 6 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have h₂ : tau P 1600 * (P : ℝ) ^ 5 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have he : 2 * (P : ℝ) + 11 ≤ (P : ℝ) ^ 2 := by nlinarith only [large hp]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg P), h₂,
    mul_le_mul_of_nonneg_right he (positive hp 700).le]

lemma center_cost (hp : 100 ≤ P) (hl : l ≤ P) :
    (l : ℝ) * (tau P 700 + tau P 1600 * (P : ℝ) ^ 6) + (tau P 700 + 10 * tau P 1600 * (P : ℝ) ^ 5) ≤
      cost P := by
  unfold cost
  have h₁ := positive hp 700
  have h₂ := positive hp 1600
  have he : 0 ≤ tau P 700 + tau P 1600 * (P : ℝ) ^ 6 :=
    add_nonneg h₁.le (mul_nonneg h₂.le (by positivity))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) he) le_rfl

lemma image_bound (hp : 100 ≤ P) :
    (P : ℝ) + (P : ℝ) ^ 6 ≤ (P : ℝ) ^ 7 := by
  have h := le_self_pow₀ (one hp) (by decide : 6 ≠ 0)
  rw [pow_succ (P : ℝ) 6]
  linarith only [h, mul_le_mul_of_nonneg_left (large hp) (by positivity : 0 ≤ (P : ℝ) ^ 6),
    show 0 ≤ (P : ℝ) ^ 6 by positivity]

lemma final_center (hp : 100 ≤ P) (hl : l ≤ P) :
    (l : ℝ) * (tau P 700 + cost P) + tau P 1600 * (P : ℝ) ^ 7 ≤ tau P 16 := by
  have h₁ : tau P 1600 * (P : ℝ) ^ 7 ≤ tau P 700 := by
    rw [mul_comm]
    exact spare hp (by decide)
  have h₂ : (l : ℝ) ≤ (P : ℝ) := by exact_mod_cast hl
  have h₃ : (l : ℝ) * (tau P 700 + cost P) ≤
      (P : ℝ) * (tau P 700 + (P : ℝ) ^ 2 * tau P 700) :=
    mul_le_mul h₂ (add_le_add le_rfl (cost_bound hp))
      (add_nonneg (positive hp _).le (cost_nonneg hp)) (Nat.cast_nonneg _)
  have h₄ : (P : ℝ) + (P : ℝ) ^ 3 + 1 ≤ (P : ℝ) ^ 4 := by
    have h := le_self_pow₀ (one hp) (by decide : 3 ≠ 0)
    rw [pow_succ (P : ℝ) 3]
    linarith only [h, large hp, mul_le_mul_of_nonneg_left (large hp) (by positivity : 0 ≤
      (P : ℝ) ^ 3)]
  apply le_trans _ (spare hp (r := 4) (k := 700) (j := 16) (by decide))
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_right h₄ (positive hp 700).le]

lemma final_commutator (hp : 100 ≤ P) (hl : l ≤ P) :
    3 * ((1 + 8 * (l : ℝ)) * tau P 1600) ≤ tau P 1202 := by
  have hl' : (l : ℝ) ≤ (P : ℝ) := by exact_mod_cast hl
  have he : 3 * (1 + 8 * (l : ℝ)) ≤ (P : ℝ) ^ 2 := by nlinarith only [large hp, hl']
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (positive hp _).le).trans (spare hp (by decide))

end
end HexRotation.Scale

end

-- HexRotationOrigin.lean
section

/-! # A product of affine contractions

The image of zero and the linear part suffice to control the entire
product. Move one more factor past each successive letter, charging
the commutation error on a common ball containing all suffixes.
-/
namespace HexRotation
open Module
noncomputable section
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The origin data in the hex rotation construction. -/
def origin (F : I → End ℝ E) (b : I → E) : List I → E
  | [] => 0
  | i::L => b i + F i (origin F b L)

variable {F : I → End ℝ E} {b : I → E} {δ η M N : ℝ}

lemma origin_norm (hf : ∀ i, Shrinks (F i)) (hb : ∀ i, ‖b i‖ ≤ M)
    (L : List I) : ‖origin F b L‖ ≤ L.length * M := by
  induction L with
  | nil => simp [origin]
  | cons i L ih =>
    rw [origin, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm ((L.length : ℝ) * M)]
    exact (norm_add_le _ _).trans (add_le_add (hb i) ((hf i _).trans ih))

theorem affine_fixes (hf : ∀ i, Shrinks (F i)) (L : List I) (x : E)
    (hx : ∀ i ∈ L, ‖b i + F i x - x‖ ≤ η) :
    ‖origin F b L + chain F L x - x‖ ≤ L.length * η := by
  induction L with
  | nil => simp [origin, chain]
  | cons i L ih =>
    have hb := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    change ‖b i + F i (origin F b L) + F i (chain F L x) - x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b i + F i x) _).trans
      (add_le_add ?_ (hx i List.mem_cons_self))
    rw [add_assoc, add_sub_add_left_eq_sub,← map_add,← map_sub]
    exact (hf i _).trans hb

lemma affine_swap (i j : I) (h : Swaps (F i) (F j) δ)
    (hs : ‖b i + F i (b j) - (b j + F j (b i))‖ ≤ η) (x : E) :
    ‖b i + F i (b j + F j x) - (b j + F j (b i + F i x))‖ ≤ η + δ* ‖x‖ := by
  rw [map_add, map_add,← add_assoc,← add_assoc (b j), add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hs (h x))

theorem origin_swap (hf : ∀ i, Shrinks (F i)) (hb : ∀ i, ‖b i‖ ≤ M)
    (hm : 0 ≤ M) (hd : 0 ≤ δ) (i : I)
    (hc : ∀ j, Swaps (F i) (F j) δ)
    (hs : ∀ j, ‖b i + F i (b j) - (b j + F j (b i))‖ ≤ η)
    (L : List I) (hl : (L.length : ℝ) * M ≤ N) :
    ‖b i + F i (origin F b L) - (origin F b L + chain F L (b i))‖ ≤
      L.length * (η + δ * N) := by
  induction L with
  | nil => simp [origin, chain]
  | cons j L ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul] at hl ⊢
    have hu : (L.length : ℝ) * M ≤ N := by linarith only [hl, hm]
    have hx := (origin_norm hf hb L).trans hu
    rw [add_comm ((L.length : ℝ) * _)]
    change ‖b i + F i (b j + F j (origin F b L)) -
      (b j + F j (origin F b L) + F j (chain F L (b i)))‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (b j + F j (b i + F i (origin F b L))) _).trans (add_le_add ?_ ?_)
    · exact (affine_swap i j (hc j) (hs j) _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hd))
    rw [add_assoc (b j) (F j (origin F b L)), add_sub_add_left_eq_sub,← map_add,← map_sub]
    exact (hf j _).trans (ih hu)

end
end HexRotation

end

-- HexRotationSource.lean
section

/-! # Conjugate averages at one period

Each conjugate is a genuine word, so the power test applies to its
whole period. The selected period need only work for the rotations.
-/
namespace HexRotation
open RotationWord Module Scale
noncomputable section

/-- The index given by `{s : List J // s.length ≤ P}`. -/
abbrev Index (J : Type*) (P : ℕ) := {s : List J // s.length ≤ P}

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The source data used by `HexRotation`, carrying `large`, `degree`, `size`, `jump`, `powers`. -/
structure Source (A : Action J E) (w : List J) (n P m : ℕ) : Prop where
  large : 100 ≤ P
  degree : 2 ≤ n
  size : n ≤ P
  jump : ∀ a, ‖A.step a‖ ≤ (P : ℝ)
  powers : A.PowerBound ((P ^ 4) ^ 10) n (error (P ^ 4))
  commute : ∀ u v : List J, u.length ≤ 4 * P → v.length ≤ 4 * P →
    gap (A.rot u) 1 ≤ 1 / 10 → gap (A.rot v) 1 ≤ 1 / 10 →
    gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ tau P 1700
  short : w.length ≤ 2 * P
  low : cutoff n ≤ gap (A.rot w) 1
  high : gap (A.rot w) 1 ≤ 1 / 10
  pos : 1 ≤ m
  period : m ≤ n ^ 2
  rotation : gap (A.rot w ^ m) 1 ≤ tau P 1700

variable (A : Action J E) (w : List J) {n P m : ℕ}

/-- The spun given by `conjugated A w i.val`. -/
def spun (i : Index J P) := conjugated A w i.val
/-- The rotor given by `A.rot (spun A w i)`. -/
def rotor (i : Index J P) := A.rot (spun A w i)
/-- The average given by `cycle (rotor A w i) m`. -/
def average (m : ℕ) (i : Index J P) := cycle (rotor A w i) m
/-- The translate given by `center A (spun A w i) m`. -/
def translate (m : ℕ) (i : Index J P) := center A (spun A w i) m

namespace Source
variable {A w} (s : Source A w n P m)
include s

lemma len (i : Index J P) : (spun A w i).length ≤ 4 * P := by
  rw [spun, conjugated_length]
  have hi := i.property
  have hw := s.short
  omega

lemma valid (i : Index J P) :
    2 * ((spun A w i).length * m + 1) ≤ (P ^ 4) ^ 10 ∧
    (spun A w i).length ≤ 2 * (P ^ 4) ^ 3 ∧
    ((spun A w i).length : ℝ) * m * P ≤ (P : ℝ) ^ 5 :=
  permitted s.large s.size (s.len i) s.period

lemma near (i : Index J P) : gap (rotor A w i) 1 ≤ 1 / 10 := by
  have h := conjugated_gap A w i.val 1
  rw [pow_one, pow_one] at h
  exact h.trans_le s.high

lemma near_power (i : Index J P) : gap ((rotor A w i) ^ m) 1 ≤ tau P 1650 :=
  (conjugated_gap A w i.val m).trans_le (s.rotation.trans (mono s.large (by decide)))

lemma swap_power (i j : Index J P) {a b : ℕ} (ha : a < m) (hb : b < m) :
    gap ((rotor A w i) ^ a * (rotor A w j) ^ b)
      ((rotor A w j) ^ b * (rotor A w i) ^ a) ≤ tau P 1650 := by
  refine (commute_powers _ _ a b).trans ?_
  have h := s.commute _ _ (s.len i) (s.len j) (s.near i) (s.near j)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (a : ℝ) * b)).trans
    (Scale.commute s.large s.size (ha.le.trans s.period) (hb.le.trans s.period))

lemma contracts (i : Index J P) : Shrinks (average A w m i) := cycle_shrinks _ s.pos

lemma stable (i : Index J P) : Stable (average A w m i) (tau P 1600) :=
  cycle_stable _ s.pos ((s.near_power i).trans (mono s.large (by decide)))

lemma swaps (i j : Index J P) : Swaps (average A w m i) (average A w m j) (tau P 1600) :=
  cycle_swaps _ _ s.pos s.pos (fun _ ha _ hb =>
    (s.swap_power i j ha hb).trans (mono s.large (by decide)))

lemma centers (i : Index J P) : ‖translate A w m i‖ ≤ (P : ℝ) ^ 5 :=
  (center_bound A _ s.pos (Nat.cast_nonneg _) s.jump).trans (s.valid i).2.2

lemma averaged_translation (i : Index J P) :
    ‖average A w m i (translate A w m i)‖ ≤ tau P 700 := by
  have hl : (repeatWord (spun A w i) m).length ≤ (P ^ 4) ^ 10 := by
    rw [repeat_length]
    have ha := (s.valid i).1
    omega
  have hx : gap (A.rot (repeatWord (spun A w i) m)) 1 < cutoff n := by
    rw [show A.rot (repeatWord (spun A w i) m) = (rotor A w i) ^ m from
      repeat_eval A.letter _ _]
    have he := positive s.large 1600
    linarith only [s.near_power i, separation s.large s.degree s.size, he]
  have h := (A.equation_twenty_eight s.powers hl hx).2
  apply center_small A (spun A w i) s.pos
  linarith only [h, drift s.large, error_nonneg (P ^ 4)]

lemma centers_swap (i j : Index J P) :
    ‖translate A w m i + average A w m i (translate A w m j) -
      (translate A w m j + average A w m j (translate A w m i))‖ ≤ tau P 700 := by
  have hP := s.size.trans (le_self_pow₀ ((by decide : 1 ≤ 100).trans s.large) (by decide : 4 ≠ 0))
  exact (centers_swaps A s.degree hP s.powers _ _ (s.valid i).2.1 (s.valid j).2.1
    (s.near i) (s.near j) s.pos s.period s.pos s.period).trans (drift s.large)

end Source
end
end HexRotation

end

-- HexSparseAbsorb.lean
section

/-! # Absorbing the error of the model on inadmissible columns -/
namespace Hexagon.Sparse

theorem absorb {n r a b E M D B C : ℝ} (hn : 100 ≤ n) (_hr : 0 ≤ r)
    (hu : r + 3 ≤ n / 10 ^ 60) (hm : 0 ≤ M) (hd : 0 ≤ D) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ha : n ^ 2 * (a ^ 2 + b ^ 2) + n * (2 * a * b) ≤ 2 * M + 2 * E)
    (he : E ≤ 61 * D + 30 / n * C + 60 * (r + 3) / n * M + 2 * B + 20 * (r + 3) * n * (a ^ 2 + b ^
      2)) :
    E ≤ 200 * D + 100 / n * C + M / 10 ^ 55 + 4 * B := by
  have hn' : 0 < n := by linarith only [hn]
  have hs : 0 ≤ n * (a ^ 2 + b ^ 2) := by positivity
  have hl : n ^ 2 * (a ^ 2 + b ^ 2) ≤ 4 * (M + E) := by
    linarith only [ha, mul_nonneg hn'.le (sq_nonneg (a + b)),
      mul_le_mul_of_nonneg_right hn hs, hs]
  have hq : (r + 3) * n * (a ^ 2 + b ^ 2) ≤ 4 * (M + E) / 10 ^ 60 := by
    linarith only [hl, mul_le_mul_of_nonneg_right hu hs]
  have hx : 60 * (r + 3) / n ≤ 60 / 10 ^ 60 := by
    rw [div_le_iff₀ hn']
    linarith only [hu]
  have ht : 0 ≤ C / n := div_nonneg hc hn'.le
  rw [div_mul_eq_mul_div, mul_div_assoc] at he
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [he, hq, mul_le_mul_of_nonneg_right hx hm, ht, hm, hd, hb]

end Hexagon.Sparse

end

-- HexSparseBad.lean
section

/-! # The model on inadmissible columns

A column has at most two nonzero entries. Charge an inadmissible
column to its repeated coordinate or to an occurrence of a prefix
label in either coordinate. -/
namespace Hexagon.Sparse
open Finset Equiv Law LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

lemma column (x z : V) (a b : ℝ) :
    ∑ i, ∑ j, model a b i j x z ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have he (i j : V) : model a b i j x z = model a b x z i j := by
    simp only [model, eq_comm (a:=i), eq_comm (a:=j), and_comm]
  have hx := act_model a b (model a b x z) x z
  simp only [he, sq]
  rw [← act, hx]
  by_cases h : x = z
  · subst z
    simp [model]
    linarith only [sq_nonneg (a-b)]
  simp [model, h]
  linarith only [sq_nonneg a, sq_nonneg b]

lemma bad_model {r : ℕ} (X : Tuple V r) (a b : ℝ) :
    (∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0 : ℝ)
      else ∑ i, ∑ j, Observe.model a b i j x z ^ 2) ≤
      10 * ((r : ℝ) + 3) * Fintype.card V * (a ^ 2 + b ^ 2) := by
  let C := 2 * (a ^ 2 + b ^ 2)
  have hp : 0 ≤ C := by unfold C; positivity
  let f (x : V) := if x ∈ univ.map X then C else 0
  have hf (x) : 0 ≤ f x := by unfold f; split <;> first | exact hp | exact le_rfl
  have ht : ∑ x, f x = r * C := by
    unfold f
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, card_map, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hx (x) (h : x ∈ Set.range X) : f x = C := by
    obtain ⟨i, rfl⟩ := h
    exact ite_eq_left (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  refine le_trans (b := ∑ x, ∑ z, (f x + f z + if z = x then C else 0)) ?_ ?_
  · refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
    split
    · split <;> linarith only [hp, hf x, hf z]
    rename_i hh
    refine (column x z a b).trans ?_
    change C ≤ _
    by_cases hz : z = x
    · rw [ite_eq_left hz]
      linarith only [hf x, hf z]
    rw [ite_eq_right hz, add_zero]
    by_cases hy : x ∈ Set.range X
    · rw [hx x hy]
      exact le_add_of_nonneg_right (hf z)
    have hy' : z ∈ Set.range X := by
      by_contra hn
      exact hh ⟨Ne.symm hz, hy, hn⟩
    rw [hx z hy']
    exact le_add_of_nonneg_left (hf x)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ,↓reduceIte,
    sum_const, card_univ, nsmul_eq_mul,← mul_sum, ht]
  unfold C
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
      (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (add_nonneg (sq_nonneg a) (sq_nonneg b)))]

end
end Hexagon.Sparse

end

-- HexStartPrice.lean
section

/-! # The total cost of successive spectral steps

A step with k old entries costs a constant times (1 + L/k)^80.
The product is bounded using a single binomial coefficient to
the power 80, even with the integer roundings. -/
namespace Hexagon.Start
open Real
noncomputable section

/-- The rounds given by `⌈32000 * q ^ 2⌉₊`. -/
def rounds (q : ℝ) := ⌈32000 * q ^ 2⌉₊

lemma rounds_pos {q : ℝ} (hq : 1 ≤ q) : 1 ≤ rounds q :=
  Nat.ceil_pos.mpr (by
    have : 0 < q := by linarith
    positivity)

lemma rounds_rate {q : ℝ} (hq : 1 ≤ q) :
    let c := 1-(1 / (4 * q)) ^ 2 / 100
    0 ≤ c ∧ c ^ (rounds q) ≤ 1 / 16 := by
  intro c
  have hq0 : 0 < q := by linarith
  have he : c = 1 - 1 / (1600 * q ^ 2) := by unfold c; ring
  rw [he]
  have hd : 1 ≤ 1600 * q ^ 2 := by nlinarith
  have h : 0 ≤ 1-1 / (1600 * q ^ 2) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd)
  refine ⟨h,?_⟩
  calc
    _ ≤ exp (-(1 / (1600 * q ^ 2))) ^ rounds q := by
      apply pow_le_pow_left₀ h
      linarith only [Real.add_one_le_exp (-(1 / (1600 * q ^ 2)))]
    _ ≤ exp (-20) := by
      rw [← exp_natCast_mul, exp_le_exp, mul_neg, mul_one_div, neg_le_neg_iff,
        le_div_iff₀ (by positivity)]
      exact le_trans (by ring_nf; exact le_rfl) (Nat.le_ceil (32000 * q ^ 2))
    _ ≤ _ := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 20])

/-- The scale given by `1 + L / k`. -/
def scale (L : ℝ) (k : ℕ) : ℝ := 1 + L / k
/-- The price given by `C * (scale L k) ^ 40`. -/
def price (C L : ℝ) (k : ℕ) : ℝ := C * (scale L k) ^ 40
/-- The bin given by `Nat.choose (2 * D + k) k`. -/
def bin (D k : ℕ) : ℝ := Nat.choose (2 * D + k) k
/-- The tariff given by `k * log (64000 * C ^ 2) + 80 * log (bin D k)`. -/
def tariff (C : ℝ) (D k : ℕ) : ℝ := k * log (64000 * C ^ 2) + 80 * log (bin D k)

lemma price_ge {C L : ℝ} (hc : 1 ≤ C) (hl : 0 ≤ L) (k : ℕ) : 1 ≤ price C L k := by
  have hm : 1 ≤ scale L k := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hm)

lemma bin_ge (D k : ℕ) : 1 ≤ bin D k := by
  unfold bin
  exact_mod_cast Nat.choose_pos (show k ≤ 2 * D + k by omega)

lemma tariff_nonneg {C : ℝ} (hc : 1 ≤ C) (D k : ℕ) : 0 ≤ tariff C D k :=
  add_nonneg (mul_nonneg (by positivity) (log_nonneg (by nlinarith)))
    (mul_nonneg (by norm_num) (log_nonneg (bin_ge D k)))

lemma tariff_step {C L : ℝ} {D k : ℕ} (hc : 1 ≤ C) (hl : 0 ≤ L)
    (hd : L ≤ D) (hk : 1 ≤ k) :
    tariff C D k + log (rounds (price C L k)) ≤ tariff C D (k + 1) := by
  let q := price C L k
  have hq : 1 ≤ q := price_ge hc hl _
  have hcp : 0 < C := by linarith
  have hb : 0 < bin D k := zero_lt_one.trans_le (bin_ge _ _)
  have hm : 0 < scale L k := by unfold scale; positivity
  have ht : 0 < (rounds q : ℝ) := Nat.cast_pos.mpr (rounds_pos hq)
  have h₁ : log (rounds q) ≤ log (64000 * C ^ 2) + 80 * log (scale L k) := by
    have hr : (rounds q : ℝ) ≤ 64000 * C ^ 2 * (scale L k) ^ 80 := by
      refine le_trans (Nat.ceil_lt_add_one (show 0 ≤ 32000 * q ^ 2 by positivity)).le ?_
      rw [show 64000 * C ^ 2 * (scale L k) ^ 80 = 64000 * q ^ 2 by unfold q price; ring]
      nlinarith
    have hh := log_le_log ht hr
    rw [log_mul (by positivity) (by positivity), log_pow] at hh
    norm_num at hh
    exact hh
  have h₂ : log (scale L k) + log (bin D k) ≤ log (bin D (k + 1)) := by
    rw [← log_mul hm.ne' hb.ne']
    apply log_le_log (by positivity)
    have he : ((2 : ℝ) * D + k + 1) * bin D k = bin D (k + 1) * (k + 1 : ℝ) := by
      unfold bin
      rw [← Nat.add_assoc]
      exact_mod_cast Nat.add_one_mul_choose_eq (2 * D + k) k
    have hkp : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (k : ℝ) + 1)).mp
    rw [← he, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hb.le
    unfold scale
    have hk0 : 0 < (k : ℝ) := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd hk0.le, mul_le_mul_of_nonneg_left hkp hl]
  unfold tariff
  push_cast
  change (k : ℝ) * _ + _ + log (rounds q) ≤ _
  linarith only [h₁, h₂]

lemma tariff_end (C : ℝ) (D : ℕ) :
    tariff C D D ≤ (log (64000 * C ^ 2) + 240) * D := by
  have hl : log (bin D D) ≤ log ((2 : ℝ) ^ (2 * D + D)) :=
    log_le_log (zero_lt_one.trans_le (bin_ge _ _))
      (by unfold bin; exact_mod_cast Nat.choose_le_two_pow (2 * D + D) D)
  rw [log_pow] at hl
  push_cast at hl
  have hb : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold tariff
  linarith only [hl, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) D)]

end
end Hexagon.Start

end

-- HexStartWalk.lean
section

/-! # A fixed expansion constant on ordered tuples

We keep a lower bound for the boundary of each small set. Iteration
of the lazy walk restores this constant after each increase in degree.
The walk may be asymmetric. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
  {W R k : ℕ} {p : Prob V}

/--
The uniform condition `∀ E : Finset (Tuple V k), 2 * E.card ≤ Fintype.card (Tuple V k) → 1 /
4 * E.card ≤ boundary p E`.
-/
def Expands (p : Prob V) (k : ℕ) : Prop :=
  ∀ E : Finset (Tuple V k), 2 * E.card ≤ Fintype.card (Tuple V k) →
    1 / 4 * E.card ≤ boundary p E

/-- The numerical pause used in the start estimate. -/
def pause (p : Prob V) : Prob V where
  w g := (p.w g + (StepBridge.ident V).w g) / 2
  nonneg g := div_nonneg (add_nonneg (p.nonneg g) ((StepBridge.ident V).nonneg g))
    (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, p.total, (StepBridge.ident V).total]; norm_num

lemma pause_support (hp : p.Supported S R) : (pause p).Supported S R := by
  intro g hg
  by_cases he : g = 1
  · rw [he]
    exact WordBall.one_mem S R
  apply hp g
  intro hw
  exact hg (by simp [pause, StepBridge.ident, he, hw])

lemma pause_mean (p : Prob V) (f : Equiv.Perm V → ℝ) :
    (pause p).E f = (f 1 + p.E f) / 2 := by
  simp only [Prob.E, pause, div_mul_eq_mul_div,← sum_div, add_mul, sum_add_distrib]
  simp [StepBridge.ident, ite_mul, add_comm]

/-- The move given by `p.E (fun g => f (onTuple k g x))`. -/
def move (p : Prob V) (f : Tuple V k → ℝ) (x : Tuple V k) :=
  p.E (fun g => f (onTuple k g x))

lemma move_sum (p : Prob V) (f : Tuple V k → ℝ) :
    ∑ x, move p f x = ∑ x, f x := by
  unfold move Prob.E
  rw [sum_comm]
  calc
    _ = ∑ g, p.w g * ∑ x, f x := by
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum, Equiv.sum_comp (onTuple k g) f]
    _ = _ := by rw [← sum_mul, p.total, one_mul]

theorem iterate_walk (p : Prob V) (hp : p.Supported S R)
    (c : ℝ) (hc : 0 ≤ c)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x))) / 2) ^ 2) ≤ c * ∑ x, (f x) ^ 2)
    (t : ℕ) : ∃ u : Prob V, u.Supported S (t * R) ∧
      ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
        (∑ x, (move u f x) ^ 2) ≤ c ^ t * ∑ x, (f x) ^ 2 := by
  induction t with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have he : g = 1 := by by_contra h; simp [StepBridge.ident, h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    · intro f _
      simp [move, Prob.E, StepBridge.ident, ite_mul, onTuple_one]
  | succ t ih =>
    obtain ⟨u, hu, he⟩ := ih
    rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨(pause p).thenP u, (pause_support hp).thenP hu,?_⟩
    intro f hf
    have he' (x : Tuple V k) : move ((pause p).thenP u) f x =
        (move u f x + p.E (fun g => move u f (onTuple k g x))) / 2 := by
      simp only [move, Prob.E_thenP, pause_mean, onTuple_mul, onTuple_one]
    simp only [he']
    rw [pow_succ', mul_assoc]
    exact (hgap (move u f) ((move_sum u f).trans hf)).trans
      (mul_le_mul_of_nonneg_left (he f hf) hc)

lemma exit_lower (p : Prob V) (E : Finset (Tuple V k)) :
    (∑ x ∈ E, (1 - move p (bit E) x)) ≤ boundary p E := by
  have he (x : Tuple V k) : 1 - move p (bit E) x =
      ∑ g, p.w g * (1 - bit E (onTuple k g x)) := by
    simp only [move, Prob.E, mul_sub, mul_one, sum_sub_distrib, p.total]
  simp only [he]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg g)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (f:=fun x => |bit E x - bit E (onTuple k g x)|) fun _ _ _ => abs_nonneg _)
  exact sum_le_sum fun x hx => by rw [show bit E x = 1 by simp [bit, hx]]; exact le_abs_self _

lemma seed_expands (p : Prob V)
    (hm : ∀ x y : Tuple V k, 1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y) :
    Expands p k := by
  intro E hd
  refine le_trans ?_ (exit_lower p E)
  rw [show (1 : ℝ) / 4 * E.card = ∑ _x ∈ E, (1 : ℝ) / 4 by simp [mul_comm]]
  refine sum_le_sum fun x _ => ?_
  let K : ℝ := Fintype.card (Tuple V k)
  have hk : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hd' : 2 * (E.card : ℝ) ≤ K := by unfold K; exact_mod_cast hd
  let f (y : Tuple V k) := 1 - bit E y
  have hf : ∑ y, f y = K - E.card := by
    simp [f, K, bit, sum_sub_distrib]
  have hl := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_right
    (hm x y) (show 0 ≤ f y by unfold f bit; split <;> norm_num)
  rw [← mul_sum, hf,← p.E_image x f] at hl
  unfold f at hl
  rw [p.E_sub, p.E_const] at hl
  refine le_trans ?_ hl
  change 1 / 4 ≤ 1 / (2 * K) * (K-E.card)
  field_simp
  linarith only [hd']

theorem expands_of_contract (p : Prob V)
    (he : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, (move p f x) ^ 2) ≤ 1 / 16 * ∑ x, (f x) ^ 2) :
    Expands p k := by
  intro E hd
  by_cases h : E.Nonempty
  · let K : ℝ := Fintype.card (Tuple V k)
    have hK : 0 < K := Nat.cast_pos.mpr (lt_of_lt_of_le (card_pos.mpr h) (card_le_univ E))
    have hd' : 2 * (E.card : ℝ) ≤ K := by unfold K; exact_mod_cast hd
    let a := E.card / K
    have ha : K * a = E.card := by unfold a; field_simp
    have ha' : a ≤ 1 / 2 := by unfold a; field_simp; linarith only [hd']
    have ha₀ : 0 ≤ a := by unfold a; positivity
    let f (x : Tuple V k) := bit E x - a
    have hb : ∑ x, bit E x = (E.card : ℝ) := by simp [bit]
    have hb' : ∑ x, bit E x ^ 2 = (E.card : ℝ) := by simp [bit, ite_pow]
    have hf : ∑ x, f x = 0 := by
      simp only [f, sum_sub_distrib, hb, sum_const, card_univ, nsmul_eq_mul]
      exact sub_eq_zero.mpr ha.symm
    have hs : (∑ x, f x ^ 2) ≤ (E.card : ℝ) := by
      simp only [f, sub_sq, sum_add_distrib, sum_sub_distrib, hb',← sum_mul,← mul_sum, hb,
        sum_const, card_univ, nsmul_eq_mul]
      change E.card - 2 * (E.card : ℝ) * a + K * a ^ 2 ≤ (E.card : ℝ)
      linarith only [congrArg (· * a) ha, mul_nonneg (Nat.cast_nonneg (α:=ℝ) E.card) ha₀]
    have hl : (∑ x ∈ E, (move p f x) ^ 2) ≤ 1 / 16 * E.card :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)).trans
        ((he f hf).trans (by gcongr))
    have hu := sum_le_sum (s:=E) fun x _ =>
      (show 3 / 8 - 2 * (move p f x) ^ 2 ≤ 1 - move p (bit E) x by
        have eq : move p f x = move p (bit E) x - a := by
          unfold f move; rw [Prob.E_sub, Prob.E_const]
        linarith only [eq, ha', sq_nonneg (4 * move p f x-1)])
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul,← mul_sum] at hu
    exact le_trans (by linarith only [hl, hu]) (exit_lower p E)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simpa using boundary_nonneg p (∅ : Finset (Tuple V k))

end
end Hexagon.Start

end

-- HexVarianceOrbit.lean
section

/-! # Expansion bounds the variance on every orbit involving k labels

Pull a function on the orbit back once to the k-tuple space. Repeated
indices and shorter tuples then need no separate cases. -/
namespace Hexagon.Variance
open Law LowDegree Finset Five Start Four.Scale Block Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {σ : Prob V}

lemma poincare (h : Expands σ k) (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, f x ^ 2 ≤ 800 * σ.E (fun g => ∑ x, (f x-f (onTuple k g x)) ^ 2) := by
  have ht := Five.gap σ (1 / 4) (by norm_num) h f hf
  have hs := sum_le_sum (s:=univ) fun x _ =>
    (show f x * Start.move σ f x ≤ ((f x + Start.move σ f x) / 2) ^ 2 by
      linarith only [sq_nonneg (f x-Start.move σ f x)])
  have hx := hs.trans ht
  have he (g : Perm V) :
      (∑ x, (f x-f (onTuple k g x)) ^ 2) =
      (2*∑ x, f x ^ 2) - 2*∑ x, f x * f (onTuple k g x) := by
    have hu := Equiv.sum_comp (onTuple k g) (fun x => f x ^ 2)
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, hu, mul_assoc,← mul_sum]
    ring
  have hh : ∑ x, f x * Start.move σ f x = σ.E (fun g => ∑ x, f x * f (onTuple k g x)) :=
    mean_E f σ (fun x g => f (onTuple k g x))
  simp_rw [he]
  rw [Prob.E_sub, Prob.E_const, Prob.E_mul,← hh]
  linarith only [hx]

lemma centered (h : Expands σ k) (f : Tuple V k → ℝ) (hk : Nonempty (Tuple V k)) :
    avg (fun x => (f x-avg f) ^ 2) ≤
      800 * avg (fun x => σ.E (fun g => (f x-f (onTuple k g x)) ^ 2)) := by
  have hf : (∑ x, (f x - avg f)) = 0 := by
    have hp : (Fintype.card (Tuple V k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr
      hk).ne'
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, avg,← mul_assoc, mul_inv_cancel₀ hp,
      one_mul, sub_self]
  have hp := poincare h _ hf
  simp only [sub_sub_sub_cancel_right] at hp
  conv_lhs => rw [avg]
  conv_rhs => rw [avg]
  rw [mul_left_comm (800 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := mean_E (fun _ : Tuple V k => 1) σ
    (fun x g => (f x-f (onTuple k g x)) ^ 2)
  simp only [one_mul] at he
  rwa [he]

lemma lift (h : Expands σ k) (x : Tuple V k) (F : Perm V → ℝ)
    (hf : ∀ g u, onTuple k g x = onTuple k u x → F g = F u) :
    (Prob.unif V).E (fun g => (F g-(Prob.unif V).E F) ^ 2) ≤
      800 * (Prob.unif V).E (fun g => σ.E fun u => (F g - F (u * g)) ^ 2) := by
  let f := Function.extend (fun g => onTuple k g x) F (fun _ => 0)
  have ht : Function.FactorsThrough F (fun g => onTuple k g x) := fun _ _ he => hf _ _ he
  have he (g : Perm V) : f (onTuple k g x) = F g := ht.extend_apply _ _
  have hm (v : Tuple V k → ℝ) : avg v = (Prob.unif V).E (fun g => v (onTuple k g x)) := by
    rw [Prob.E_unif, avg, mul_sum]
  have hc := centered h f ⟨x⟩
  rw [hm, hm f, hm] at hc
  simp only [← onTuple_mul, he] at hc
  exact hc

lemma uniform_change (g : Perm V) (F : Perm V → ℝ) :
    (Prob.unif V).E (fun u => F (u * g)) = (Prob.unif V).E F := by
  exact Equiv.sum_comp (Equiv.mulRight g) (fun u => (Prob.unif V).w u * F u)

variable {X : Type} [Fintype X]

lemma orbit (h : Expands σ k) (act : Perm V → Perm X)
    (hm : ∀ g u x, act (g * u) x = act g (act u x))
    (hs : ∀ x, ∃ y : Tuple V k, ∀ g u, onTuple k g y = onTuple k u y → act g x = act u x)
    (f : X → ℝ) :
    let m := fun x => (Prob.unif V).E (fun g => f (act g x))
    ∑ x, (f x-m x) ^ 2 ≤ 800 * σ.E (fun g => ∑ x, (f x - f (act g x)) ^ 2) := by
  intro m
  have he (x : X) (g : Perm V) : m (act g x) = m x := by
    have hh := uniform_change g (fun u => f (act u x))
    simp only [hm] at hh
    exact hh
  have hu (x : X) :
      (Prob.unif V).E (fun g => (f (act g x)-m (act g x)) ^ 2) ≤
        800 * (Prob.unif V).E (fun g => σ.E fun u => (f (act g x)-f (act u (act g x))) ^ 2) := by
    obtain ⟨y, hy⟩ := hs x
    have hh := lift h y (fun g => f (act g x)) (fun g u hgu => congrArg f (hy g u hgu))
    simp only [hm] at hh
    simp only [he]
    exact hh
  have aux (p : Prob V) (G : X → Perm V → ℝ) :
      (∑ x, p.E (G x)) = p.E fun g => ∑ x, G x g := by
    simpa only [one_mul] using mean_E (fun _ : X => 1) p G
  have hi := sum_le_sum (s:=univ) fun x _ => hu x
  rw [← mul_sum, aux (Prob.unif V) (fun x g => (f (act g x)-m (act g x)) ^ 2),
    aux (Prob.unif V) (fun x g => σ.E (fun u => (f (act g x)-f (act u (act g x))) ^ 2))] at hi
  have h₁ (g : Perm V) := Equiv.sum_comp (act g) (fun x => (f x-m x) ^ 2)
  have h₂ (g : Perm V) := Equiv.sum_comp (act g) (fun x => σ.E fun u => (f x-f (act u x)) ^ 2)
  simp only [h₁, h₂, Prob.E_const] at hi
  rw [← aux σ (fun x g => (f x-f (act g x)) ^ 2)]
  exact hi

end
end Hexagon.Variance

end

-- HexVarianceOutside.lean
section

/-! # Summing the one-variable estimate over the three fixed labels -/
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

/-- The sum over `i` of `∑ j, ∑ x, ∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2`. -/
def fresh (X : Tuple V r) (H : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2

/-- The flip given by `fun i j x z => H i j z x`. -/
def flip (H : PairOp V) : PairOp V := fun i j x z => H i j z x

/-- The sum over `i` of `∑ j, ∑ x, (∑ z, H i j x z) ^ 2`. -/
def sums (H : PairOp V) := ∑ i, ∑ j, ∑ x, (∑ z, H i j x z) ^ 2

omit [Fintype V] in
lemma fringe_card (X : Tuple V r) (i j x : V) : (fringe X i j x).card ≤ r + 3 := by
  unfold fringe
  have h₁ := card_insert_le x (insert i (insert j (univ.map X)))
  have h₂ := card_insert_le i (insert j (univ.map X))
  have h₃ := card_insert_le j (univ.map X)
  have h₄ : (univ.map X).card = r := by simp
  omega

lemma fresh_le (X : Tuple V r) (H F : PairOp V)
    (hf : ∀ i j x, ∃ c, ∀ z ∉ fringe X i j x, F i j x z = c)
    (hu : 2 * (r + 3) ≤ Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    fresh X H ≤ 30 * dist H F + 30 / n * sums H + 30 * ((r : ℝ) + 3) / n * pairMass H := by
  intro n
  have he (i j x : V) :
      (∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2) ≤
        30 * (∑ z, (H i j x z - F i j x z) ^ 2) + 30 / n * (∑ z, H i j x z) ^ 2 +
          30 * ((r : ℝ) + 3) / n * (∑ z, H i j x z ^ 2) := by
    have ha := fringe_card X i j x
    refine (Sparse.outside _ _ _ (hf i j x) (by omega) (by omega)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by norm_num)) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun x _ => he i j x
  simp only [sum_add_distrib,← mul_sum] at h
  exact h

omit [DecidableEq V] in
lemma flip_back (H F : PairOp V) : dist (flip H) (flip F) = dist H F ∧
    pairMass (flip H) = pairMass H := by
  constructor <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

lemma fresh_flip (X : Tuple V r) (H : PairOp V) :
    fresh X (flip H) = ∑ i, ∑ j, ∑ x, ∑ z, if x ∈ fringe X i j z then 0 else H i j x z ^ 2 :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

end
end Hexagon.Variance

end

-- HexBlockSchedule.lean
section

/-! # Choosing how many graphs to use at each step

The target is multiplied by qD. If no admissible step reaches the
desired scale, then every q up to 2^ℓ is admissible. Thus full-size
steps alone would overshoot the ceiling. -/
namespace Hexagon.Block
open Real Start
noncomputable section

lemma possible {D n t : ℝ} {Q : ℕ} (hd : 1 ≤ D) (hq : 2 ≤ Q)
    (ht : 1 ≤ t) (hs : t * D < n / 10 ^ 10) :
    (t * (Q * D) ≤ n / 10 ^ 9) ∨
      ∃ q : ℕ, 2 ≤ q ∧ q ≤ Q ∧ t * (q * D) ≤ n / 10 ^ 9 ∧ n / 10 ^ 10 ≤ t * (q * D) * D := by
  by_cases he : ∃ q : ℕ, 2 ≤ q ∧ q ≤ Q ∧ t * (q * D) ≤ n / 10 ^ 9 ∧ n / 10 ^ 10 ≤ t * (q * D) * D
  · exact Or.inr he
  left
  have hp : 0 ≤ t * D := by nlinarith
  have h (q : ℕ) (h₂ : 2 ≤ q) (hu : q ≤ Q) : t * (q * D) ≤ n / 10 ^ 9 := by
    induction q, h₂ using Nat.le_induction with
    | base =>
      push_cast
      linarith only [hs, hp]
    | succ q hq ih =>
      have hf := lt_of_not_ge fun h => he ⟨q, hq, by omega, ih (by omega), h⟩
      have hp' : 0 ≤ t * ((q : ℝ) * D) := by
        have ht₀ : 0 < t := by linarith
        have hd₀ : 0 < D := by linarith
        positivity
      have hle := le_mul_of_one_le_right hp' hd
      push_cast
      linarith only [hs, hp, hf, hle]
  exact h Q hq le_rfl

lemma run_length (n : ℕ) (hn : 10 ^ 16 ≤ n) (ℓ : ℕ) (hl : 1 ≤ ℓ) :
    ∃ N : ℕ, (N : ℝ) ≤ 5 * scale (log n) (ℓ + 1) ∧ (n : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) ^ N := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hl' : 1 ≤ (ℓ : ℝ) := by exact_mod_cast hl
  have hl₀ : 0 < (ℓ : ℝ) := zero_lt_one.trans_le hl'
  have h₂ : (1 : ℝ) / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith only [h]
  let N := ⌈2 * log n / ℓ⌉₊
  refine ⟨N,?_,?_⟩
  · have hq : 2 * log n / (ℓ : ℝ) ≤ 4 * log n / (ℓ + 1 : ℝ) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hl' hL]
    unfold scale
    push_cast
    refine le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * log n / ℓ)).le ?_
    rw [mul_div_assoc 4] at hq
    linarith only [hq, div_nonneg hL (show 0 ≤ (ℓ : ℝ) + 1 by positivity)]
  · have hN : 2 * log n ≤ (N : ℝ) * ℓ := (div_le_iff₀ hl₀).mp (Nat.le_ceil _)
    push_cast
    apply (log_le_log_iff hp (by positivity)).mp
    rw [log_pow, log_pow]
    linarith only [hN, mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ N * ℓ by positivity)]

theorem schedule {n ℓ : ℕ} {D : ℝ} (hn : 10 ^ 16 ≤ n) (hl : 1 ≤ ℓ) (hd : 1 ≤ D)
    (P : ℕ → ℝ → Prop) (h₀ : P 0 1)
    (step : ∀ (i : ℕ) (t : ℝ), (i : ℝ) + 1 ≤ 5 * scale (log n) (ℓ + 1) → 1 ≤ t → P i t →
      ∀ q : ℕ, 2 ≤ q → q ≤ 2 ^ ℓ → t * (q * D) ≤ (n : ℝ) / 10 ^ 9 → P (i + 1) (t * (q * D))) :
    ∃ (i : ℕ) (t : ℝ), (i : ℝ) ≤ 5 * scale (log n) (ℓ + 1) ∧ 1 ≤ t ∧ t ≤ (n : ℝ) / 10 ^ 9 ∧
      (n : ℝ) / 10 ^ 10 ≤ t * D ∧ P i t := by
  obtain ⟨N, hN, hu⟩ := run_length n hn ℓ hl
  let Q : ℕ := 2 ^ ℓ
  have hQ : 2 ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 2 by decide) hl
  have hQ' : 2 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hn' : (10 : ℝ) ^ 16 ≤ n := by exact_mod_cast hn
  by_contra he
  have aux (i : ℕ) (hi : i ≤ N) :
      ∃ t : ℝ, (Q : ℝ) ^ i ≤ t ∧ t ≤ (n : ℝ) / 10 ^ 9 ∧ P i t := by
    induction i with
    | zero => exact ⟨1, by simp, by linarith only [hn'], h₀⟩
    | succ i ih =>
      obtain ⟨t, h₁, h₂, h₃⟩ := ih (by omega)
      have ht : 1 ≤ t := (one_le_pow₀ (by linarith only [hQ'] : 1 ≤ (Q : ℝ))).trans h₁
      have hb := (Nat.cast_le (α:=ℝ) |>.mpr hi).trans hN
      have hb' : (i : ℝ) + 1 ≤ 5 * scale (log n) (ℓ + 1) := by simpa using hb
      have hs : t * D < (n : ℝ) / 10 ^ 10 :=
        lt_of_not_ge fun hh => he ⟨i, t, by linarith only [hb'], ht, h₂, hh, h₃⟩
      rcases possible hd hQ ht hs with hfull|⟨q, hq, hq', hcost, hend⟩
      · refine ⟨_,?_, hfull, step i t hb' ht h₃ Q hQ le_rfl hfull⟩
        rw [pow_succ]
        exact mul_le_mul h₁ (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)
          (Nat.cast_nonneg _) (by linarith)
      · have hq₂ : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        exact (he ⟨i + 1, _, hb, one_le_mul_of_one_le_of_one_le ht
          (one_le_mul_of_one_le_of_one_le hq₂ hd), hcost, hend,
          step i t hb' ht h₃ q hq hq' hcost⟩).elim
  obtain ⟨t, ht, ht', _⟩ := aux N le_rfl
  have hf : (n : ℝ) ≤ t := hu.trans ht
  linarith only [hf, ht', hn']

end
end Hexagon.Block

end

end BabaiDiameter

namespace BabaiDiameter

-- HexCodeWords.lean
section

/-! # Many lists from a linear number of labels

Using 16 letters per position gives 2^k words of length k at
distance greater than k/2. We prove this by weighting each
coincidence by 16. Summing over words then factors by position,
so no estimate of a binomial tail is needed. -/
namespace Hexagon.Code
open Finset

/-- The letter type represented by `Fin 16`. -/
abbrev Letter := Fin 16
/-- The word type represented by `Fin k → Letter`. -/
abbrev Word (k : ℕ) := Fin k → Letter

variable {k q : ℕ}

/-- The filtered set `univ.filter fun i => x i ≠ y i` used by `Code`. -/
def diff (x y : Word k) : Finset (Fin k) := univ.filter fun i => x i ≠ y i

lemma diff_comm (x y : Word k) : diff x y = diff y x := by
  ext
  simp [diff, ne_comm]

/-- The product over `i` of `if x i = y i then 16 else 1`. -/
def weight (x y : Word k) : ℕ := ∏ i, if x i = y i then 16 else 1

lemma total (x : Word k) : ∑ y, weight x y = 31 ^ k := by
  have hc (a : Letter) : (∑ b : Letter, if a = b then (16 : ℕ) else 1) = 31 := by
    have hh (b : Letter) : (if a = b then 16 else 1 : ℕ) = 1 + (if a = b then 15 else 0) := by
      split <;> decide
    simp [hh, sum_add_distrib, Letter]
  unfold weight
  rw [← Fintype.prod_sum (κ:= fun _ : Fin k => Letter) (fun i b => if x i = b then (16 : ℕ) else 1)]
  simp [hc]

lemma near (x y : Word k) (h : 2 * (diff x y).card ≤ k) : 4 ^ k ≤ weight x y := by
  let A := univ.filter fun i => x i = y i
  have ha : A.card + (diff x y).card = k := by
    simpa only [card_univ, Fintype.card_fin, A, diff, ne_eq] using
      card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
  have he : weight x y = 4 ^ (2 * A.card) := by
    unfold weight
    rw [← prod_filter, prod_const, pow_mul]
    exact congrArg (fun a : ℕ => a ^ A.card) (by decide : 16 = 4 ^ 2)
  rw [he]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma fresh (hq : q < 2 ^ k) (f : Fin q → Word k) :
    ∃ y : Word k, ∀ a, k < 2 * (diff (f a) y).card := by
  by_contra! h
  have he (y : Word k) : 4 ^ k ≤ ∑ a, weight (f a) y := by
    obtain ⟨a, ha⟩ := h y
    exact (near _ _ ha).trans (single_le_sum (f:=fun i => weight (f i) y)
      (fun _ _ => Nat.zero_le _) (mem_univ a))
  have hu := sum_le_sum (s:=univ) fun y _ => he y
  rw [sum_comm] at hu
  simp only [total, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    Word, Letter] at hu
  have hh : q * 31 ^ k < 16 ^ k * 4 ^ k := calc
    _ < 2 ^ k * 31 ^ k := Nat.mul_lt_mul_of_pos_right hq (by positivity)
    _ ≤ _ := by rw [← mul_pow,← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  exact hh.not_ge hu

/-- The uniform condition `∀ a b, a ≠ b → k < 2 * (diff (f a) (f b)).card`. -/
def Far (f : Fin q → Word k) : Prop := ∀ a b, a ≠ b → k < 2 * (diff (f a) (f b)).card

theorem family (hq : q ≤ 2 ^ k) : ∃ f : Fin q → Word k, Far f := by
  induction q with
  | zero => exact ⟨Fin.elim0, fun a => a.elim0⟩
  | succ q ih =>
    obtain ⟨f, hf⟩ := ih (by omega)
    obtain ⟨y, hy⟩ := fresh (show q < 2 ^ k from hq) f
    refine ⟨Fin.cons y f,?_⟩
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (hab rfl).elim
    · rename_i b
      simpa only [Fin.cons_zero, Fin.cons_succ, diff_comm y] using hy b
    · rename_i a
      simpa only [Fin.cons_zero, Fin.cons_succ] using hy a
    · rename_i a b
      simpa only [Fin.cons_succ] using hf a b (fun h => hab (congrArg Fin.succ h))

end Hexagon.Code

end

-- HexCutLevels.lean
section

/-! # An absolute deviation estimate for the expansion invariant

The finite level-set and median arguments below specialize the proofs
from Gap to counting measure. We need first powers here, so no
Cauchy–Schwarz loss is necessary. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

lemma median_exists {X : Type*} [Fintype X] (f : X → ℝ) :
    ∃ m : ℝ, 2 * (univ.filter (fun x => m < f x)).card ≤ Fintype.card X ∧
      2 * (univ.filter (fun x => f x < m)).card ≤ Fintype.card X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let U (z : X) := univ.filter fun x => f z < f x
    let A := univ.filter fun z => 2 * (U z).card ≤ Fintype.card X
    have hA : A.Nonempty := by
      obtain ⟨w, hw, hmax⟩ := univ.exists_max_image f univ_nonempty
      have he : U w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_filter.mp hx).2.not_ge (hmax x (mem_univ _))
      exact ⟨w, mem_filter.mpr ⟨hw, by simp [he]⟩⟩
    obtain ⟨v, hv, hmin⟩ := A.exists_min_image f hA
    refine ⟨f v, (mem_filter.mp hv).2,?_⟩
    let B := univ.filter fun x => f x < f v
    change 2 * B.card ≤ _
    by_cases hb : B.Nonempty
    · obtain ⟨y, hy, hymax⟩ := B.exists_max_image f hb
      have hlt : Fintype.card X < 2 * (U y).card :=
        lt_of_not_ge fun hle => (mem_filter.mp hy).2.not_ge
          (hmin y (mem_filter.mpr ⟨mem_univ _, hle⟩))
      have hd : Disjoint B (U y) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp hx').2.not_ge (hymax x hx)
      have hu := card_le_univ (B ∪ U y)
      rw [card_union_of_disjoint hd] at hu
      omega
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The variation given by `p.E fun g => ∑ x, |f x - f (onTuple k g x)|`. -/
def variation (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, |f x - f (onTuple k g x)|

lemma peel (a b t u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (a = 0 ∧ u = 0) ∨ (t ≤ a ∧ u = 1))
    (hv : (b = 0 ∧ v = 0) ∨ (t ≤ b ∧ v = 1)) :
    |a-b| = |(a-t * u)-(b-t * v)| + t*|u-v| := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨ha', rfl⟩ <;> rcases hv with ⟨rfl, rfl⟩ | ⟨hb', rfl⟩
  · simp
  · simp [abs_of_nonneg hb, abs_of_nonpos (sub_nonpos.mpr hb')]
  · simp [abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr ha')]
  · rw [show (a-t * 1)-(b-t * 1) = a-b by ring]
    simp

theorem coarea (p : Prob V) (φ : ℝ)
    (hb : ∀ E : Finset (Tuple V k), 2 * E.card ≤ Fintype.card (Tuple V k) →
      φ * E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2 * (univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ * (∑ x, f x) ≤ variation p f := by
  let E := univ.filter fun x => 0 < f x
  by_cases hE : E.Nonempty
  · obtain ⟨w, hw, hmin⟩ := E.exists_min_image f hE
    have hw' : 0 < f w := (mem_filter.mp hw).2
    let r (x : Tuple V k) := f x - f w * bit E x
    have hspl (x : Tuple V k) : (f x = 0 ∧ bit E x = 0) ∨
        (f w ≤ f x ∧ bit E x = 1) := by
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hmin x hx, by simp [bit, hx]⟩
      · exact Or.inl ⟨le_antisymm (le_of_not_gt fun h =>
          hx (mem_filter.mpr ⟨mem_univ _, h⟩)) (hf x), by simp [bit, hx]⟩
    have hr (x : Tuple V k) : 0 ≤ r x := by
      unfold r
      rcases hspl x with ⟨he, hb'⟩ | ⟨hle, hb'⟩
      · simp [he, hb']
      · simpa [hb'] using sub_nonneg.mpr hle
    have hlt : (univ.filter (fun x => 0 < r x)).card < E.card := by
      apply card_lt_card
      constructor
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
        exact sub_le_self _ (mul_nonneg hw'.le (by unfold bit; split <;> norm_num))
      · intro hh
        have h := (mem_filter.mp (hh hw)).2
        simp [r, bit, hw] at h
    have hrec := coarea p φ hb r hr ((Nat.mul_le_mul_left 2 hlt.le).trans hs)
    have he : variation p f = variation p r + f w * boundary p E := by
      unfold variation boundary changeSum Prob.E
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_left_comm (f w),← mul_add]
      congr 1
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => peel _ _ _ _ _ (hf x) (hf _) (hspl x) (hspl _)
    have hbit : ∑ x, bit E x = (E.card : ℝ) := by
      simp only [bit,← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        mul_one]
    have hr' : ∑ x, r x = ∑ x, f x - f w * E.card := by
      unfold r
      rw [sum_sub_distrib,← mul_sum, hbit]
    rw [hr'] at hrec
    rw [he]
    linarith only [hrec, mul_le_mul_of_nonneg_left (hb E hs) hw'.le]
  · have hzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm (le_of_not_gt fun hx => hE ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩) (hf x)
    simp [hzero, variation, Prob.E]
termination_by (univ.filter (fun x => 0 < f x)).card
decreasing_by exact hlt

lemma split_abs (a b m : ℝ) :
    |max (a-m) 0-max (b-m) 0|+|max (m-a) 0-max (m-b) 0| = |a-b| := by
  rcases le_total a m with ha|ha <;> rcases le_total b m with hb|hb
  · rw [max_eq_right (by linarith : a-m ≤ 0), max_eq_right (by linarith : b-m ≤ 0),
      max_eq_left (by linarith : 0 ≤ m-a), max_eq_left (by linarith : 0 ≤ m-b),
      show (m-a)-(m-b) = b-a by ring, abs_sub_comm b]
    simp
  · rw [max_eq_right (by linarith : a-m ≤ 0), max_eq_left (by linarith : 0 ≤ b-m),
      max_eq_left (by linarith : 0 ≤ m-a), max_eq_right (by linarith : m-b ≤ 0),
      abs_of_nonpos (by linarith : 0-(b-m) ≤ 0), abs_of_nonneg (by linarith : 0 ≤ m-a-0),
      abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m), max_eq_right (by linarith : b-m ≤ 0),
      max_eq_right (by linarith : m-a ≤ 0), max_eq_left (by linarith : 0 ≤ m-b),
      abs_of_nonneg (by linarith : 0 ≤ a-m-0), abs_of_nonpos (by linarith : 0-(m-b) ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m), max_eq_left (by linarith : 0 ≤ b-m),
      max_eq_right (by linarith : m-a ≤ 0), max_eq_right (by linarith : m-b ≤ 0),
      show (a-m)-(b-m) = a-b by ring]
    simp

lemma median_bound {p : Prob V} (h : Expands p k) (f : Tuple V k → ℝ) :
    ∃ m : ℝ, (∑ x, |f x-m|) ≤ 4 * variation p f := by
  obtain ⟨m, ha, hb⟩ := median_exists f
  let u (x : Tuple V k) := max (f x-m) 0
  let v (x : Tuple V k) := max (m-f x) 0
  have hu := coarea p (1 / 4) h u (fun _ => le_max_right _ _)
    (by simpa [u, sub_pos] using ha)
  have hv := coarea p (1 / 4) h v (fun _ => le_max_right _ _)
    (by simpa [v, sub_pos] using hb)
  have he : variation p u + variation p v = variation p f := by
    unfold variation Prob.E
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_add,← sum_add_distrib]
    exact congrArg (p.w g * ·) (sum_congr rfl fun x _ => split_abs _ _ _)
  have hsum : ∑ x, |f x-m| = ∑ x, u x + ∑ x, v x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases le_total (f x) m with h₁|h₁
    · simp [u, v, max_eq_left (sub_nonneg.mpr h₁), max_eq_right (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr h₁)]
    · simp [u, v, max_eq_left (sub_nonneg.mpr h₁), max_eq_right (sub_nonpos.mpr h₁),
        abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact ⟨m, by linarith only [hu, hv, he, hsum]⟩

lemma deviation {p : Prob V} (h : Expands p k) (f : Tuple V k → ℝ) (d : ℝ)
    (hd : ∑ x, f x = (Fintype.card (Tuple V k) : ℝ) * d) :
    (∑ x, |f x-d|) ≤ 8 * variation p f := by
  obtain ⟨m, hm⟩ := median_bound h f
  have hu := abs_sum_le_sum_abs (s:=univ) (f:=fun x => f x-m)
  rw [sum_sub_distrib, hd, sum_const, card_univ, nsmul_eq_mul,← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm d m] at hu
  have hl := sum_le_sum (s:=univ) fun x _ => abs_sub_le (f x) m d
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hl
  linarith only [hu, hm, hl]

end
end Hexagon.Start

end

-- HexCutMarginal.lean
section

/-! # Counting completions on any prescribed positions

Sum the errors over each fibre before taking absolute values. This costs
no factor depending on the length of the tuple or the size of a fibre. -/
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}

variable {r : ℕ}

/-- The filtered set `(E.filter fun z => i.trans z = x).card` used by `Start`. -/
def completions (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k) : ℝ :=
  (E.filter fun z => i.trans z = x).card

lemma completion_sum (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) :
    ∑ x, completions E i x = E.card := by
  unfold completions
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter E univ (fun z => i.trans z)]
  simp

lemma completion_fiber (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k) :
    completions E i x = ∑ z, if i.trans z = x then bit E z else 0 := by
  unfold completions
  rw [← sum_filter]
  simp only [bit,← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext z
  simp [and_comm]

lemma completion_move (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k)
    (g : Equiv.Perm V) :
    completions E i (onTuple k g x) =
      ∑ z, if i.trans z = x then bit E (onTuple r g z) else 0 := by
  rw [completion_fiber,← Equiv.sum_comp (onTuple r g)]
  refine sum_congr rfl fun z _ => ?_
  have h : i.trans (onTuple r g z) = onTuple k g (i.trans z) :=
    Function.Embedding.ext fun _ => rfl
  simp only [h, Equiv.apply_eq_iff_eq]

lemma completion_variation (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) :
    variation σ (completions E i) ≤ boundary σ E := by
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (σ.nonneg g)
  have hh (P : Prop) [Decidable P] (a b : ℝ) :
      |(if P then a else 0)-(if P then b else 0)| = if P then |a-b| else 0 := by
    split <;> simp
  simp only [completion_move]
  simp only [completion_fiber,← sum_sub_distrib]
  refine (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  simp [hh, changeSum]

/-- The mean degree given by `E.card / (Fintype.card (Tuple V k) : ℝ)`. -/
def meanDegree (E : Finset (Tuple V r)) (k : ℕ) : ℝ :=
  E.card / (Fintype.card (Tuple V k) : ℝ)

theorem marginal (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (h : Expands σ k) :
    (∑ x, |completions E i x - meanDegree E k|) ≤ 8 * boundary σ E := by
  refine le_trans (deviation h _ _ ?_) (mul_le_mul_of_nonneg_left
    (completion_variation E i) (by norm_num))
  rw [completion_sum]
  by_cases hp : E.Nonempty
  · obtain ⟨x, _⟩ := hp
    have hk : 0 < (Fintype.card (Tuple V k) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i.trans x⟩)
    unfold meanDegree
    field_simp
  · simp [meanDegree, not_nonempty_iff_eq_empty.mp hp]

theorem omitted_bound (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r)
    (h : Expands σ k) {a : ℝ} (ha : 0 ≤ a) :
    a * (discard E a i).card ≤ (1 + a) * (8 * boundary σ E) := by
  let H := heavy E a i
  have hdis : (discard E a i).card = ∑ x ∈ H, (E.filter fun z => i.trans z = x).card := by
    rw [sum_card_fiberwise_eq_card_filter E H (fun z => i.trans z)]
    rfl
  rw [hdis, Nat.cast_sum, mul_sum]
  have hb := (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (f:=fun x => |completions E i x - meanDegree E k|) (fun _ _ _ => abs_nonneg _)).trans
    (marginal E i h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hc := (mem_filter.mp hx).2
  rw [mul_div_assoc] at hc
  change (1 + a) * meanDegree E k < completions E i x at hc
  change a * completions E i x ≤ _
  linarith only [hc, mul_le_mul_of_nonneg_left (le_abs_self (completions E i x - meanDegree E k))
    (show 0 ≤ 1 + a by linarith)]

end
end Hexagon.Start

end

-- HexLastApprox.lean
section

/-! # Reaching an accurate law once the fixed-point maximum drops

The same tuple law used to reach all images also gives full accuracy
at negligible extra cost in the first range. -/
open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten WordBall Sixteen
namespace Hexagon.Early
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W U D : ℕ} {σ : Prob V}

theorem amplified {k q : ℕ} {L : ℝ} (hL : 100000000 ≤ L)
    (hk : (k : ℝ) ≤ 5 * L ^ 4) (hq : q = ⌈100 * L⌉₊) (W : ℕ) :
    2 * (20 * k + 1) * (k * (q * (W + rad W L 10))) ≤ rad W L 100 := by
  have h : 0 ≤ L := by linarith only [hL]
  have hc : (q : ℝ) ≤ 101 * L := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100 * L by positivity)).le.trans (by linarith only [hL])
  have hk' : 20 * (k : ℝ) + 1 ≤ 101 * L ^ 4 := by
    linarith only [hk, one_le_pow₀ (by linarith only [hL] : 1 ≤ L) (n := 4)]
  have hw : (W : ℝ) ≤ rad W L 10 := Nat.cast_le.mpr (rad_base W _ hL)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  calc
    _ ≤ 2 * (101 * L ^ 4) * (5 * L ^ 4 * (101 * L * ((rad W L 10 : ℝ) + rad W L 10))) := by gcongr
    _ = 204020 * ((rad W L 10 : ℝ) * L ^ 9) := by ring
    _ ≤ 204020 * (rad W L (10 + 9) : ℝ) :=
      mul_le_mul_of_nonneg_left (rad_real W 10 9 hL) (by norm_num)
    _ ≤ _ := by
      exact_mod_cast rad_factor W hL (by decide : 204020 ≤ 100000000) (by decide : 10 + 9 < 100)

theorem approximate (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 100000 * Real.log (Fintype.card V) ≤ exponent S W)
    (hT' : exponent S W ≤ 5 * Real.log (Fintype.card V) ^ 4)
    (hD : D = ⌊(1 - eta) * exponent S W⌋₊)
    {F : ℝ} (hF : Real.log (Fintype.card V) ^ 20 ≤ F)
    (hF' : F ≤ (Fintype.card V : ℝ) ^ ((999 : ℝ) / 1000))
    (hfix : ∀ g ∈ ball S (2 * W), g ≠ 1 → ((fixed g).card : ℝ) ≤ F)
    (hσ : σ.Supported S (rad W (Real.log (Fintype.card V)) 10)) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈10000 * Real.log F⌉₊
    Sixteen.Ready S (rad W (Real.log (Fintype.card V)) 100) k := by
  intro m k
  have hn := Sixteen.two_le _ hL
  have ht : 2 ≤ exponent S W := by linarith only [hL, hT]
  obtain ⟨hm, hhalf, hmt, htn⟩ := sizes hs h hn ht m rfl
  have hcap : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hg he => Nat.le_floor (hfix g hg he)
  have hmF := le_fixed_cap hs hcap hn hm hmt
  have hd : 2 ≤ D := by
    rw [hD]
    apply Nat.le_floor
    norm_num [eta]
    linarith only [hT, hL]
  have hd' : D ≤ Fintype.card V := by
    rw [hD]
    refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
    · norm_num [eta]
      linarith only [ht]
    · unfold eta
      linarith only [htn, ht]
  have hkm : k ≤ m := Nat.sub_le _ _
  let q := ⌈100 * Real.log (Fintype.card V)⌉₊
  have hg : Good (chunk S W σ q) k (1 / 16) := by
    refine Ten.budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact small_nums hn hL hT hT' hF hF' rfl hD rfl rfl hd hhalf hmF hi
  obtain ⟨p, hp, herr⟩ := hg.every (hkm.trans hm) (by norm_num) (length_bound hσ W q)
  have he : p.Err k (1 / 8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  obtain ⟨u, he', hu, hi⟩ := Law.Prob.amplify hs he (by norm_num) hp (20 * k + 1) (by omega)
  have hk : (k : ℝ) ≤ 5 * Real.log (Fintype.card V) ^ 4 :=
    (Nat.cast_le.mpr hkm).trans (hmt.le.trans hT')
  refine ⟨u, fun g hg => ball_mono (amplified (q:=q) hL hk rfl W) (hu g hg), hi,
    (accurate_iff u k).mpr ?_⟩
  have hpow : (1 / 8 : ℝ) ^ (20 * k + 1) ≤ 2 * Real.exp (-10 * k) := calc
    _ ≤ Real.exp (-1 / 2) ^ (20 * k + 1) := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp (-1 / 2))) _
    _ ≤ Real.exp (-10 * k) := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      push_cast
      linarith only
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
  intro x f hf
  exact (he' x f hf).trans hpow

end
end Hexagon.Early

end

-- HexLastConcentration.lean
section

/-! # Simultaneous control of all movement classes

The sum of the squared discrepancies over all matrices dominates
every entry discrepancy at the same prefix. This avoids a separate
exceptional set for each pattern of prescribed images.
-/
namespace Hexagon.Anchor
open Equiv Real LowDegree Finset Law WordBall MatrixTransfer
open LayerNorm SupersetMap PrefixMixing
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i s D : ℕ}

omit [DecidableEq V] in
theorem rows_bound (hm : m ≤ Fintype.card V)
    (M : Rows (Entry V m s)) (hb : ∀ e, |M e| ≤ 1) :
    meanSq M ≤ ((Fintype.card V : ℝ) ^ s) ^ 2 := by
  unfold meanSq
  rw [div_le_iff₀ (count_pos hm),← real_inner_self_eq_norm_sq,
    PiLp.inner_apply]
  calc
    _ ≤ ∑ _e : Entry V m s, (1 : ℝ) := by
      refine sum_le_sum fun e _ => ?_
      simpa only [Real.inner_apply] using
        (show M e * M e ≤ 1 by nlinarith only [sq_abs (M e), hb e, abs_nonneg (M e)])
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_prod,
        Nat.cast_mul, Nat.cast_mul, card_layer, mul_comm (count V m),← pow_two]
      have hh : (Fintype.card (Tuple V s) : ℝ) ≤ (Fintype.card V : ℝ) ^ s := by
        rw [label_card]
        exact_mod_cast Nat.descFactorial_le_pow _ _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
        (count_nonneg V m)

theorem frob_entry (E : Rows (Entry V i s)) (x : Tuple V i) (z t : Tuple V s) :
    E (index x, z, t) ^ 2 ≤ frobSq (block E (index x)) := by
  have h : block E (index x) z t = E (index x, z, t) := by
    simp [block, z.injective, t.injective]
  rw [← h]
  unfold frobSq
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (mem_univ (z : Fin s → V)))
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (t : Fin s → V))

theorem concentration (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 * s ≤ D)
    (hd : D ≤ Fintype.card V) (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w)
    (A : ℕ → Rows (Entry V m s)) (hA : ∀ d e, |A d e| ≤ 1)
    (p δ : ℝ) (hδ : 0 < δ)
    (hnum : (Fintype.card V + 1 : ℝ) *
        ((max (2 * exp (-10 * D)) (beta m i (D - 2 * s))) ^ 2 * ((Fintype.card V : ℝ) ^ s) ^ 2) ≤
          p * δ ^ 2) :
    ∃ G : Finset (Tuple V i), ((univ \ G).card : ℝ) ≤ p * Fintype.card (Tuple V i) ∧
      ∀ x ∈ G, ∀ d ≤ Fintype.card V, ∀ z t : Tuple V s,
        |relabel i σ.w (A d) (index x, z, t) -
          relabel i (uniformWeight _) (A d) (index x, z, t)| ≤ δ := by
  let n := Fintype.card V
  let K := (max (2 * exp (-10 * D)) (beta m i (D-2 * s))) ^ 2 * ((Fintype.card V : ℝ) ^ s) ^ 2
  let c := (Fintype.card (Tuple V i) : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hp : 0 < Fintype.card (Tuple V i) := by
    rw [label_card, Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, c) = 1 := by
    unfold c
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  let E (d : ℕ) := relabel i (centeredWeight σ.w) (A d)
  let Z (x : Tuple V i) := ∑ d ∈ range (n + 1), frobSq (block (E d) (index x))
  have hz (x : Tuple V i) (d : ℕ) : 0 ≤ frobSq (block (E d) (index x)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hZ (x : Tuple V i) : 0 ≤ Z x := sum_nonneg fun d _ => hz x d
  have hsum : c * ∑ x, Z x ≤ p * δ ^ 2 := by
    unfold Z
    rw [sum_comm, mul_sum]
    refine le_trans ?_ hnum
    calc
      _ ≤ ∑ _d ∈ range (n + 1), K := by
        refine sum_le_sum fun d _ => ?_
        rw [mean_block (E d) c hc1]
        exact (lemma_six hi hm hs hd σ.w σ.nonneg σ.total hinv (by positivity : 0 ≤
          2 * exp (-10 * D))
          (Accuracy.spectral σ.w hinv hmix) (A d)).trans
            (mul_le_mul_of_nonneg_left (rows_bound hm _ (hA d)) (sq_nonneg _))
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  let G := univ.filter fun x => Z x ≤ δ ^ 2
  refine ⟨G,?_,?_⟩
  · have he := exceptional hc hδ Z hZ hsum
    have heq : univ \ G = univ.filter (fun x => δ ^ 2 < Z x) := by ext; simp [G]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,← heq] at he
    unfold c at he
    rw [mul_comm,← div_eq_mul_inv, div_le_iff₀ (by positivity)] at he
    exact he
  intro x hx d hd' z t
  rw [← centered_entry]
  have h := (frob_entry (E d) x z t).trans ((single_le_sum
    (fun j _ => hz x j) (mem_range.mpr (Nat.lt_succ_of_le hd'))).trans (mem_filter.mp hx).2)
  change |E d (index x, z, t)| ≤ δ
  nlinarith only [h, sq_abs (E d (index x, z, t)), hδ, abs_nonneg (E d (index x, z, t))]

end
end Hexagon.Anchor

end

-- HexLastCover.lean
section

/-! # Covering the vertices on which a path distribution spreads

A vertex whose orbit is too small must cost at least one half in
the combined first and second moment test. One representative per
remaining orbit gives a short list.
-/
namespace Hexagon.Route
open Finset Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The score given by `(∑ y, p y) ^ 2 + b * (∑ y, (p y) ^ 2) - 2 * (∑ y, p y) + 1`. -/
def score (b : ℝ) (p : V → ℝ) : ℝ :=
  (∑ y, p y) ^ 2 + b * (∑ y, (p y) ^ 2) - 2 * (∑ y, p y) + 1

omit [DecidableEq V] in
theorem score_nn (b : ℝ) (hb : 0 < b) (p : V → ℝ) : 0 ≤ score b p := by
  unfold score
  linarith only [sq_nonneg ((∑ y, p y)-1),
    mul_nonneg hb.le (sum_nonneg (s:=univ) (fun y _ => sq_nonneg (p y)))]

omit [DecidableEq V] in
theorem large_support (b : ℝ) (_hb : 0 < b) (p : V → ℝ) (T : Finset V)
    (h : score b p < 1 / 2) (hp : ∀ y, p y ≠ 0 → y ∈ T) : b ≤ 4 * (T.card : ℝ) := by
  by_contra! hh
  have hs : (∑ y, p y) ^ 2 ≤ T.card * ∑ y, (p y) ^ 2 := by
    have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) p
    have ht : ∑ y ∈ T, p y = ∑ y, p y :=
      sum_subset (subset_univ _) fun y _ hn => Classical.byContradiction fun he => hn (hp y he)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ht] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have ht := mul_le_mul_of_nonneg_right hh.le
    (sum_nonneg (s:=univ) (fun y _ => sq_nonneg (p y)))
  unfold score at h
  linarith only [h, hs, ht, sq_nonneg ((∑ y, p y)-1 / 2), sq_nonneg (∑ y, p y)]

theorem representatives (X Y : Finset V) (E : Setoid V) (b D : ℝ) (hb : 0 < b)
    (hsize : 4 * (X.card : ℝ) ≤ D * b) (h : ∀ x ∈ Y, b ≤ 4 * ((X ∩ cls E x).card : ℝ)) :
    ∃ k : ℕ, (k : ℝ) ≤ D ∧ ∃ r : Fin k → V, ∀ y ∈ Y, ∃ j, E.r (r j) y := by
  classical
  let T (x : V) := X ∩ cls E x
  let U := Y.image T
  have hd : (U : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb' hne
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb'
    have hx := (mem_cls _ _ _).mp (mem_inter.mp hz).2
    have hy := (mem_cls _ _ _).mp (mem_inter.mp hz').2
    have he := E.trans hx (E.symm hy)
    apply hne
    have heq : cls E x = cls E y := by
      ext a
      rw [mem_cls, mem_cls]
      exact ⟨E.trans (E.symm he), E.trans he⟩
    unfold T
    rw [heq]
  have hu : (U.biUnion id).card ≤ X.card := by
    apply card_le_card
    intro z hz
    obtain ⟨A, hA, hz⟩ := mem_biUnion.mp hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    exact (mem_inter.mp hz).1
  rw [card_biUnion hd] at hu
  have hcost : (U.card : ℝ) ≤ D := by
    apply (mul_le_mul_iff_left₀ hb).mp
    have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
    rw [Nat.cast_sum] at hu'
    simp only [id_eq] at hu'
    have he : ∑ _A ∈ U, b ≤ ∑ A ∈ U, 4 * (A.card : ℝ) := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
      exact h x hx
    rw [sum_const, nsmul_eq_mul,← mul_sum] at he
    linarith only [he, hu', hsize]
  have hex (A : ↥U) : ∃ y, T y = A.val := by
    obtain ⟨y, _, hy⟩ := mem_image.mp A.property
    exact ⟨y, hy⟩
  choose g hg using hex
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  refine ⟨U.card, hcost, g ∘ e, fun y hy => ?_⟩
  let A : ↥U := ⟨T y, mem_image_of_mem T hy⟩
  obtain ⟨j, hj⟩ := e.surjective A
  have hh : T (g A) = T y := hg A
  have hy' : b ≤ 4 * ((T y).card : ℝ) := h y hy
  have ht : 0 < (T y).card := Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [hy', hb])
  obtain ⟨z, hz⟩ := card_pos.mp ht
  have hz' : z ∈ T (g A) := hh.symm ▸ hz
  refine ⟨j,?_⟩
  rw [Function.comp_apply, hj]
  exact E.trans ((mem_cls _ _ _).mp (mem_inter.mp hz').2)
    (E.symm ((mem_cls _ _ _).mp (mem_inter.mp hz).2))

omit [DecidableEq V] in
theorem extract (X : Finset V) (E : Setoid V) (b D : ℝ) (hb : 0 < b)
    (hsize : 4 * (X.card : ℝ) ≤ D * b) (p : V → V → ℝ)
    (hp : ∀ x ∈ X, ∀ y, p x y ≠ 0 → y ∈ X ∧ E.r x y)
    (hs : ∑ x ∈ X, score b (p x) ≤ (X.card : ℝ) / 200) :
    ∃ k : ℕ, (k : ℝ) ≤ D ∧ ∃ (r : Fin k → V) (Y : Finset V),
      99 * X.card ≤ 100 * Y.card ∧ ∀ y ∈ Y, ∃ j, E.r (r j) y := by
  classical
  let Y := X.filter fun x => score b (p x) < 1 / 2
  have h (x) (hx : x ∈ Y) : b ≤ 4 * ((X ∩ cls E x).card : ℝ) := by
    obtain ⟨hx, hl⟩ := mem_filter.mp hx
    exact large_support b hb _ _ hl fun y hy =>
      mem_inter.mpr ⟨(hp x hx y hy).1, (mem_cls _ _ _).mpr (hp x hx y hy).2⟩
  obtain ⟨k, hk, r, hr⟩ := representatives X Y E b D hb hsize h
  refine ⟨k, hk, r, Y,?_, hr⟩
  have hY : Y ⊆ X := filter_subset _ _
  have hy (x) (hx : x ∈ X \ Y) : 1 / 2 ≤ score b (p x) :=
    le_of_not_gt fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, he⟩)
  have hc := ((sum_le_sum hy).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun x _ _ => score_nn b hb (p x)))).trans hs
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hY, Nat.cast_sub (card_le_card hY)] at hc
  exact_mod_cast (show 99 * (X.card : ℝ) ≤ 100 * (Y.card : ℝ) by linarith only [hc])

end
end Hexagon.Route

end

-- HexLastEarly.lean
section

/-! # Paying for the first range

Charge each step against the two logarithms, allowing the charge on a
constant-radius step to be smaller by a factor of log log n.
-/
namespace Hexagon.Early
open Real Finset

theorem log_gap {L T U a : ℝ} (hl : 0 < L) (hp : 0 < T)
    (ha : 0 ≤ a) (hu : a ≤ L) (hg : T * L + (1 / 10 ^ 10) * T * a ≤ U * L) :
    (1 / 10 ^ 22) * a ≤ (log U - log T) * L := by
  let z := (1 / 10 ^ 10) * a / L
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := (div_le_one hl).mpr (by linarith only [ha, hu])
  have hlog : z / 2 ≤ log (1 + z) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hz)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hz, hz']
  have he : T * (1 + z) ≤ U := by
    rw [← mul_le_mul_iff_left₀ hl]
    unfold z
    field_simp
    linarith only [hg]
  have hm := log_le_log (by positivity) he
  rw [log_mul hp.ne' (by positivity)] at hm
  have ht := mul_le_mul_of_nonneg_right (show z / 2 ≤ log U - log T by linarith only [hlog,
    hm]) hl.le
  unfold z at ht
  rw [div_right_comm, div_mul_cancel₀ _ hl.ne'] at ht
  linarith only [ht, ha]

theorem poly_log {L T : ℝ} (hL : 100000000 ≤ L) (ht : 0 < T) (hu : T ≤ 5 * L ^ 4) :
    log T ≤ 5 * log L := by
  have h1 : 0 < L := by linarith only [hL]
  have h := log_le_log ht (hu.trans (show 5 * L ^ 4 ≤ L ^ 5 by
    rw [pow_succ L 4, mul_comm (L ^ 4) L]
    exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)))
  simpa only [log_pow, Nat.cast_ofNat] using h

theorem loop {L : ℝ} {W D : ℕ} (T : ℕ → ℝ) (Good : ℕ → ℕ → Prop) (Done : ℕ → Prop)
    (hL : 100000000 ≤ L) (hW : 1 ≤ W) (hinit : Good W D)
    (bounds : ∀ R d, W ≤ R → Good R d → ¬ Done R →
      1 ≤ T R ∧ 1 ≤ d ∧ log (T R) + log d ≤ 10 * log L)
    (next : ∀ R d, W ≤ R → Good R d → ¬ Done R →
      (∃ U : ℕ, R ≤ U ∧ log U ≤ log R + 200 * log L ∧ Done U) ∨
      ∃ (U e : ℕ) (b : ℝ), R < U ∧ b ≤ log L ∧ log U ≤ log R + 200 * b ∧ Good U e ∧
        (1 / 10 ^ 22) * (b * log L) ≤ (log (T U) + log e - (log (T R) + log d)) * L) :
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10 ^ 27 * L ∧ Done R := by
  classical
  have hl : 0 < L := by linarith only [hL]
  have ha : 0 < log L := log_pos (by linarith only [hL])
  let B := log W + 10 ^ 27 * L
  let fee (R d : ℕ) := 10 ^ 25 * (log (T R) + log d) * L
  let P (R : ℕ) := W ≤ R ∧ ∃ d, Good R d ∧ log R * log L ≤ log W * log L + fee R d
  by_contra! he
  have base : P W := by
    obtain ⟨ht, hd, _⟩ := bounds W D le_rfl hinit (he W le_rfl (by linarith only [hL]))
    have ht' := log_nonneg ht
    have hd' := log_nonneg (by exact_mod_cast hd : (1 : ℝ) ≤ D)
    exact ⟨le_rfl, D, hinit, le_add_of_nonneg_right (by unfold fee; positivity)⟩
  let F := (range (⌊exp B⌋₊ + 1)).filter P
  have mem (R : ℕ) (h : P R) (hb : log R ≤ B) : R ∈ F := by
    have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (hW.trans h.1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((log_le_iff_le_exp hp).mp hb))), h⟩
  obtain ⟨R, hR, hmax⟩ := F.exists_max_image id
    ⟨W, mem W base (by unfold B; linarith only [hL])⟩
  obtain ⟨hr, d, hd, hcost⟩ := (mem_filter.mp hR).2
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr (hW.trans hr)
  have hb : log R ≤ B := by
    have hm : R ≤ ⌊exp B⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hR).1)
    exact (log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (exp_pos _).le))
  have hnd := he R hr hb
  obtain ⟨_, _, hdu⟩ := bounds R d hr hd hnd
  have hroom : log R + 200 * log L ≤ B := by
    have hx := mul_le_mul_of_nonneg_right hdu hl.le
    have hy := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hl) ha.le
    unfold fee at hcost
    unfold B
    apply (mul_le_mul_iff_left₀ ha).mp
    linarith only [hx, hy, hcost, ha, mul_pos hl ha]
  rcases next R d hr hd hnd with ⟨U, hu, hlog, hs⟩ | ⟨U, e, b, hu, hb', hlog, hg, hinc⟩
  · exact he U (hr.trans hu) (hlog.trans hroom) hs
  have hpaid : log U * log L ≤ log W * log L + fee U e := by
    have h := mul_le_mul_of_nonneg_right hlog ha.le
    have hh : 0 ≤ b := by
      have hm := log_le_log hp (Nat.cast_le.mpr hu.le)
      linarith only [hlog, hm]
    unfold fee at hcost ⊢
    linarith only [h, hinc, hcost, mul_nonneg hh ha.le]
  have hub : log U ≤ B := by linarith only [hroom, hlog, hb']
  exact hu.not_ge (hmax U (mem U ⟨hr.trans hu.le, e, hg, hpaid⟩ hub))

end Hexagon.Early

end

-- HexLastField.lean
section

/-! # The two-step conditional estimate on a single point

The restriction-class contraction controls the second factor, except
on a small set of prefixes. The first factor is handled by the trace
at the initial prefix, uniformly over all initial prefixes.
-/

open Finset LowDegree LayerNorm SupersetMap PrefixMixing MatrixTransfer
open Law Law.Prob WordBall BoundaryDecay StepBridge

open Ten TupleSplit
namespace Hexagon.Pairing
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i m D : ℕ}
    {G C : Type} [Fintype G] [Fintype C]

theorem field_bound (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m 1))
    (W : Walk G (Tuple V i) (Fin 1 → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin 1) (w g) z)
    (hmat : ∀ x (z t : Tuple V 1), J.matrix (fun g => postperm (Fin 1) (w g)) x z t =
        relabel i σ M (index x, z, t))
    (p δ lam r l B : ℝ) (hδ : 0 < δ) (hl : 0 < l)
    (hrate : lam + δ ≤ r ^ 2)
    (hnum : (max ξ (beta m i (D-2))) ^ 2 * meanSq M ≤ p * δ ^ 2)
    (hZ : ∀ x : Tuple V i, ∀ v : (Fin 1 → V) → ℝ, harmonic prefixRow x v →
      form (block (relabel i (uniformWeight _) M) (index x)) v ≤ lam * PrefixMixing.sq v)
    (htr : ∀ Q : Layer V m, (∑ z : V, M (Q, WordBall.single z, WordBall.single z)) ≤ B)
    (hi' : i < Fintype.card V) :
    ∃ a : Tuple V i → (Fin 1 → V) → ℝ,
      av (fun y : Tuple V (i + 1) => a (left y) (right y)) ≤
        p + (l * B / ((Fintype.card V-i : ℕ) : ℝ) + (r * Real.sqrt (Fintype.card V)) ^ 2 / l) ∧
      ∀ f : Tuple V i → (Fin 1 → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
        (∀ x z, |f x z| ≤ 1) → ∀ x z, |(W.step ^[2] f) x z| ≤ a x z := by
  let c := (Fintype.card (Tuple V i) : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 : (∑ _x : Tuple V i, c) = 1 := by
    have hp : 0 < Fintype.card (Tuple V i) := by
      rw [label_card, Nat.descFactorial_pos]
      exact hi'.le
    unfold c
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  let R₁ := J.matrix (fun g => postperm (Fin 1) (w g))
  let E := relabel i (centeredWeight σ) M
  let Z := fun x : Tuple V i => R₁ x - block E (index x)
  have hE : c * ∑ x, frobSq (R₁ x - Z x) ≤ p * δ ^ 2 := by
    change c * ∑ x, frobSq (R₁ x - (R₁ x - block E (index x))) ≤ _
    simp only [sub_sub_cancel]
    rw [mean_block E c hc1]
    exact (lemma_six hi hm (by omega : 2 * 1 ≤ D) hn σ hσ hone hinv hξ hmix M).trans hnum
  have hz : ∀ x v, harmonic prefixRow x v → form (Z x) v ≤ lam * PrefixMixing.sq v := by
    intro x v hv
    apply le_trans _ (hZ x v hv)
    apply le_of_eq
    apply form_congr x v hv
    intro z t
    simp only [Z, R₁, Pi.sub_apply, hmat, block, z.injective, t.injective,↓reduceDIte,
      E, centered_entry]
    exact sub_sub_cancel (relabel i σ M (index x, z, t)) (relabel i (uniformWeight _) M (index x,
      z, t))
  let u := fun g => postperm (Fin 1) (w g)
  let E := fun x => frobSq (J.matrix u x - Z x)
  let bad := fun x => δ ^ 2 < E x
  let _ : DecidablePred bad := fun x => inferInstanceAs (Decidable (δ ^ 2 < E x))
  have h0 (x : Tuple V i) : 0 ≤ E x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsmall (x : Tuple V i) (hx : ¬ bad x) (v : (Fin 1 → V) → ℝ) (hv : harmonic prefixRow x v) :
      ∑ t, J.wt x t * PrefixMixing.sq (J.action u x v t) ≤ r ^ 2 * PrefixMixing.sq v := by
    change J.energy u x v ≤ _
    rw [J.energy_eq_form]
    have hb := form_bound (J.matrix u x - Z x) v δ hδ.le (le_of_not_gt hx)
    rw [form_sub] at hb
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ PrefixMixing.sq v from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hb, h, hz x v hv]
  have hstep := harmonic_step W prefixRow w hpref hsuf
  have hcontract (F : Tuple V i → (Fin 1 → V) → ℝ) (A : ℝ)
      (hF : Walk.GoodTest (harmonic prefixRow) F)
      (hA : ∀ y, PrefixMixing.sq (F y) ≤ A ^ 2) (x : Tuple V i) (hx : ¬ bad x) :
      PrefixMixing.sq (W.step F x) ≤ (r * A) ^ 2 := by
    apply row_bound (J.wt x) (J.action u x (W.step F x)) (fun t => F (J.Y x t))
      _ r A (J.wt_nonneg x) (J.wt_one x)
    · simpa only [PrefixMixing.sq, pow_two] using J.pairing u hsuf x F (W.step F x)
    · exact hsmall x hx _ (hstep F hF x)
    · exact fun _ => hA _
  let d (x : Tuple V i) (z : Fin 1 → V) := J.matrix u x z z
  let b (x : Tuple V i) : ℝ := if bad x then 1 else 0
  let R := (r * Real.sqrt (Fintype.card V)) ^ 2
  refine ⟨fun x z => W.avg b x + (l * d x z + R / l),?_,?_⟩
  · have htrace (x : Tuple V i) : (∑ z : V, d x (fun _ => z)) ≤ B := by
      refine le_trans ?_ (relabel_trace hi hm ⟨σ, hσ, hone⟩ M htr x)
      exact le_of_eq (sum_congr rfl fun z _ => hmat x (WordBall.single z) (WordBall.single z))
    rw [av_add, av_left hi']
    refine add_le_add ?_ (average hi' d hl.le (fun x z => diag_nonneg J u x z) htrace)
    rw [av, W.sum_avg]
    exact exceptional hc hδ E h0 hE
  · intro f hf hf1 x z
    refine two J u hsuf hl hf1 bad (sq_nonneg _) ?_ x z
    refine hcontract f (Real.sqrt (Fintype.card V)) hf ?_
    intro y
    rw [Real.sq_sqrt (by positivity)]
    simpa only [pow_one] using ConditionalMixing.bounded_sq (hf1 y)

variable {S : Finset (Equiv.Perm V)} {W F : ℕ}

theorem one_point (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2 * W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (p δ r : ℝ) (hδ : 0 < δ)
    (hrate : singleRate S W m i F + δ ≤ r ^ 2)
    (hnum : (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D - 2))) ^ 2 *
        ((F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W)) ≤ p * δ ^ 2)
    (l : ℝ) (hl : 0 < l) :
    let n := Fintype.card V
    let B := (F : ℝ) + (n : ℝ) ^ ((1 : ℝ) + m-exponent S W)
    meanTV (chunk S W σ 2) (i + 1) ≤ meanTV (chunk S W σ 2) i +
      (p + (l * B / ((n-i : ℕ) : ℝ) + (r * Real.sqrt n) ^ 2 / l)) := by
  intro n B
  let u := BallMixing.weights (images S W m) (uniformWeight _)
  have hu (P : Layer V m) (l : Tuple V m) (b : ↥(ball S W)) : 0 ≤ u P l b := by
    unfold u BallMixing.weights uniformWeight
    split <;> positivity
  have h1 (P : Layer V m) (b : ↥(ball S W)) :
      ∑ l, u P l b = uniformWeight _ b := by simp [u, BallMixing.weights]
  have hag (P : Layer V m) (l : Tuple V m) (b c : ↥(ball S W))
      (hb : u P l b ≠ 0) (hc : u P l c ≠ 0) :
      ∀ v ∈ P.val, element S W b v = element S W c v := by
    have he (d : ↥(ball S W)) (hd' : u P l d ≠ 0) : images S W m P d = l := by
      by_contra hh
      simp [u, BallMixing.weights, hh] at hd'
    exact agree S W m P b c ((he b hb).trans (he c hc).symm)
  let J := ClassWalk.cells i m 1 hi hm (element S W) σ.w (uniformWeight _) σ.nonneg σ.total
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum u hu h1 hag
  have he := (mul_le_mul_of_nonneg_left (single_bound hs (by omega) hm hF)
      (sq_nonneg _)).trans hnum
  have hi' : i < Fintype.card V := by omega
  obtain ⟨a, hav, hpoint⟩ := field_bound hi hm hd hD σ.w σ.nonneg σ.total hinv
    (by positivity : 0 ≤ 2 * Real.exp (-10 * D)) (Accuracy.spectral σ.w hinv hmix)
    (M S W m 1) _ J (ClassWalk.move (element S W)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq (element S W) σ.w u J rfl) p δ _ r l B
    hδ hl hrate he (single_form hs hF hi hm hn) (fun Q => trace_le Q hs (by omega) hF) hi'
  have ha : Strong (chunk S W σ 2) i a := by
    intro f hf hf1 x z
    rw [chunk_E]
    exact hpoint f hf hf1 x z
  exact (ha.mean hi').trans (add_le_add le_rfl hav)

end
end Hexagon.Pairing

end

-- HexLastFresh.lean
section

/-! # A finite exposure of arrows

An exposure remembers its endpoints. Its likelihood is unchanged
under every relabelling fixing the endpoints. Intersecting two
exposures just multiplies their indicators.
-/
namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree _root_.BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

/-- The trace data used by `Route`, carrying `seen`, `test`, `nn`, `le`, `loc`. -/
structure Trace (V : Type) [Fintype V] [DecidableEq V] where
  /-- The seen component of `Trace`, of type `Finset V`. -/
  seen : Finset V
  /-- The test component of `Trace`, of type `Perm V → ℝ`. -/
  test : Perm V → ℝ
  nn : ∀ g, 0 ≤ test g
  le : ∀ g, test g ≤ 1
  loc : localOn seen test
  inv : ∀ t : Perm V, (∀ x ∈ seen, t x = x) → ∀ g, test (t * g * t⁻¹) = test g

namespace Trace

/--
The nil given by `∅ test _ := 1 nn _ := zero_le_one le _ := le_rfl loc _ _ _ := rfl inv _ _ _
:= rfl`.
-/
def nil (V : Type) [Fintype V] [DecidableEq V] : Trace V where
  seen := ∅
  test _ := 1
  nn _ := zero_le_one
  le _ := le_rfl
  loc _ _ _ := rfl
  inv _ _ _ := rfl

/-- The numerical both used in the trace estimate. -/
def both (A B : Trace V) : Trace V where
  seen := A.seen ∪ B.seen
  test g := A.test g * B.test g
  nn g := mul_nonneg (A.nn g) (B.nn g)
  le g := (mul_le_of_le_one_right (A.nn g) (B.le g)).trans (A.le g)
  loc g h he := by
    dsimp only
    rw [A.loc g h (fun x hx => he x (mem_union_left _ hx)),
      B.loc g h (fun x hx => he x (mem_union_right _ hx))]
  inv t ht g := by
    rw [A.inv t (fun x hx => ht x (mem_union_left _ hx)),
      B.inv t (fun x hx => ht x (mem_union_right _ hx))]

/-- The push data in the trace construction. -/
def push (A : Trace V) (x y : V) : Trace V where
  seen := insert x (insert y A.seen)
  test g := if g x = y then A.test g else 0
  nn g := by
    split
    · exact A.nn g
    · exact le_rfl
  le g := by
    split
    · exact A.le g
    · exact zero_le_one
  loc g h he := by
    dsimp only
    rw [he _ (mem_insert_self _ _), A.loc g h
      (fun z hz => he z (mem_insert_of_mem (mem_insert_of_mem hz)))]
  inv t ht g := by
    have hx : t⁻¹ x = x := by
      have h := ht _ (mem_insert_self _ _)
      exact (show t⁻¹ x = t⁻¹ (t x) by rw [h]).trans (t.symm_apply_apply x)
    have hy := ht _ (mem_insert_of_mem (mem_insert_self y _))
    have he : (t * g * t⁻¹) x = y ↔ g x = y := by
      rw [Perm.mul_apply, Perm.mul_apply, hx]
      exact (show t (g x) = y ↔ t (g x) = t y by rw [hy]).trans t.injective.eq_iff
    rw [A.inv t (fun z hz => ht z (mem_insert_of_mem (mem_insert_of_mem hz)))]
    exact if_congr he rfl rfl

/-- The value given by `p.E A.test`. -/
def val (A : Trace V) (p : Prob V) := p.E A.test

theorem pos (A : Trace V) (p : Prob V) : 0 ≤ A.val p :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (A.nn g)

theorem bound (A : Trace V) (p : Prob V) : A.val p ≤ 1 :=
  le_trans (sum_le_sum (fun g _ => mul_le_of_le_one_right (p.nonneg g) (A.le g))) p.total.le

theorem close (A : Trace V) (w : Witness S R P) (hs : A.seen.card ≤ width (Fintype.card V)) :
    |A.val w.κ - A.val w.ρ| ≤ error (Fintype.card V) :=
  w.approx A.seen hs A.test A.loc (fun g => by rw [abs_of_nonneg (A.nn g)]; exact A.le _)

theorem sum_out (A : Trace V) (p : Prob V) (x : V) :
    ∑ y, (A.push x y).val p = A.val p := by
  unfold val Prob.E
  rw [sum_comm]
  exact sum_congr rfl fun g _ => by simp [push]

theorem sum_in (A : Trace V) (p : Prob V) (y : V) :
    ∑ x, (A.push x y).val p = A.val p := by
  unfold val Prob.E
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  change (∑ x, p.w g * (if g x = y then A.test g else 0)) = _
  rw [Equiv.sum_comp g (fun x => p.w g * (if x = y then A.test g else 0))]
  simp

theorem transport (A : Trace V) (w : Witness S R P) (t : Perm V)
    (ht : fixes P t) (ha : ∀ v ∈ A.seen, t v = v) (x y : V) :
    (A.push (t x) (t y)).val w.ρ = (A.push x y).val w.ρ := by
  unfold val Prob.E
  rw [← (MulAut.conj t).toEquiv.sum_comp
    (fun g => w.ρ.w g * (A.push (t x) (t y)).test g)]
  refine sum_congr rfl fun g _ => ?_
  change w.ρ.w (t * g * t⁻¹) * (if (t * g * t⁻¹) (t x) = t y then A.test (t * g * t⁻¹) else 0) =
    w.ρ.w g * (if g x = y then A.test g else 0)
  rw [w.symm t ht g, A.inv t ha g]
  simp

theorem outside_sum (A : Trace V) (p : Prob V) (hp : ∀ g, p.w g ≠ 0 → fixes P g)
    {x : V} (hx : x ∈ outside P) : ∑ y ∈ outside P, (A.push x y).val p = A.val p := by
  refine (sum_subset (subset_univ _) ?_).trans (A.sum_out p x)
  intro y _ hy
  refine sum_eq_zero fun g _ => ?_
  by_cases hg : p.w g = 0
  · simp [hg]
  have he : g x ≠ y := by
    rintro rfl
    apply hy
    rw [mem_outside] at hx ⊢
    intro j
    rw [← hp g hg j]
    exact fun h => hx j (g.injective h)
  simp [push, he]

theorem swap_fixed {x y : V} (hx : x ∈ outside P) (hy : y ∈ outside P) :
    fixes P (swap x y) := by
  intro j
  exact swap_apply_of_ne_of_ne (fun h => mem_outside.mp hx j h.symm)
    (fun h => mem_outside.mp hy j h.symm)

theorem diag_eq (A : Trace V) (w : Witness S R P) {x y : V}
    (hx : x ∈ outside P) (hy : y ∈ outside P) (hx' : x ∉ A.seen) (hy' : y ∉ A.seen) :
    (A.push y y).val w.ρ = (A.push x x).val w.ρ := by
  have h := A.transport w _ (swap_fixed hx hy)
    (fun z hz => swap_apply_of_ne_of_ne (fun he => hx' (he ▸ hz)) (fun he => hy' (he ▸ hz))) x x
  simpa only [swap_apply_left] using h

theorem edge (A : Trace V) (w : Witness S R P) {x y : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hne : x ≠ y) :
    ((outside P).card-(A.seen.card : ℝ)-1) * (A.push x y).val w.ρ ≤ A.val w.ρ := by
  let T := outside P \ insert y A.seen
  have hcard : (outside P).card ≤ T.card + (A.seen.card + 1) := by
    have hc := card_le_card (show outside P ⊆ T ∪ insert y A.seen by
      intro v hv
      by_cases h : v ∈ insert y A.seen
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv, h⟩))
    exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
  have he (z) (hz : z ∈ T) : (A.push z y).val w.ρ = (A.push x y).val w.ρ := by
    obtain ⟨hz, hz'⟩ := mem_sdiff.mp hz
    have hne' : y ≠ z := fun he => hz' (he ▸ mem_insert_self _ _)
    have h := A.transport w _ (swap_fixed hx hz)
      (fun u hu => swap_apply_of_ne_of_ne (fun hu' => hx' (hu' ▸ hu))
        (fun hu' => hz' (mem_insert_of_mem (hu' ▸ hu)))) x y
    rwa [swap_apply_left, swap_apply_of_ne_of_ne hne.symm hne'] at h
  have hh := sum_congr rfl he
  rw [sum_const, nsmul_eq_mul] at hh
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => (A.push _ y).pos w.ρ)).trans_eq (A.sum_in w.ρ y))
  rw [hh]
  apply mul_le_mul_of_nonneg_right _ ((A.push x y).pos w.ρ)
  have hc : ((outside P).card : ℝ) ≤ (T.card : ℝ) + (A.seen.card + 1) := by exact_mod_cast hcard
  linarith only [hc]

end Trace
end
end Hexagon.Route

end

-- HexLastGeneral.lean
section

/-! # Last-range counting for the induced nine-transitive actions

No assumption on the group closure or the size of the alphabet
is made here. -/
namespace Hexagon.Induct
open Equiv Real WordBall Diameter LowDegree Eleven Twelve Last
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

theorem counts_of_input (h : Frame S) (hd : 1 / log (log (Fintype.card V)) ≤ δ)
    (hp : PrefixInput S W δ c₀) : Counts S W δ c₀ := by
  intro R hw ht hs T η k hf
  let n := Fintype.card V
  obtain ⟨P, hm, b, hb, H, hlen, hh, r, Y, hy, hcov⟩ := hp R hw ht hs hf
  have hn : 100 ≤ n := le_trans (by decide) h.degree
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  have hT : exp (log n / log (log n)) ≤ T := by
    apply le_trans _ ht
    rw [rpow_def_of_pos hn', exp_le_exp,← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd hl.le
  have hu : T ≤ exp (log n) := by
    rw [exp_log hn']
    exact Sixteen.exp_upper S R (by omega)
  have hkt : (k : ℝ) ≤ T :=
    (prefix_bounds hL hT hu (div_mul_cancel₀ _ hl.ne') rfl).2.2.1
  have hk : k ≤ (49 * n + 99) / 100 := Nat.cast_le.mp
    (hkt.trans (cap h.symm (by omega) hs))
  have hc : OrbitCover S R P 100000 b := by
    refine ⟨H, hlen, hh, r, Y,?_, hcov⟩
    change 99 * (n-k) ≤ 100 * Y.card at hy
    change 49 * n ≤ 100 * Y.card
    omega
  refine ⟨_, b, hb, hm,?_⟩
  simpa only [Nat.cast_ofNat] using lemma_eleven h.symm hs (by omega) (by decide) hc

theorem gain_from_counts (h : Frame S) (hd : 1 / log (log (Fintype.card V)) ≤ δ)
    (hcnt : Counts S W δ c₀) : GainExp S W δ (coefficient c₀) := by
  intro R hw ht
  by_cases hs : Small S (12 * R)
  · exact Or.inl hs
  right
  let n := Fintype.card V
  let T := exponent S R
  let x := log T / log n
  have hn : 9 ≤ n := le_trans (by decide) h.degree
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  have hT : exp (log n / log (log n)) ≤ T := by
    apply le_trans _ ht
    rw [rpow_def_of_pos hp, exp_le_exp,← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd hl.le
  have htp := (exp_pos _).trans_le hT
  have hlog := (threshold hL hT).1
  have hx : 0 < x := div_pos (by linarith only [hlog]) hl
  have hco (r : ℝ) (hr : coefficient c₀ ≤ r) :
      T * (1 + coefficient c₀ * x) ≤ T * (1 + r * x) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hr hx.le) _) htp.le
  by_cases hf : ((ball S R).card : ℝ) ^ (1 + c₀ * (x / 100000000)) ≤ (ball S (9 * R)).card
  · refine (hco _ (min_le_left _ _)).trans ?_
    apply le_trans _ (Sixteen.exp_mono S h.large (show 9 * R ≤ 19 * R by omega))
    have hb : (0 : ℝ) < (ball S R).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem S R⟩)
    have hg := log_le_log (rpow_pos_of_pos hb _) hf
    rw [log_rpow hb] at hg
    rw [show c₀ / 100000000 * x = c₀ * (x / 100000000) by ring]
    conv_lhs => rw [mul_comm, show T = exponent S R from rfl, exponent,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hg hl.le
  · obtain ⟨M, b, hb, hm, hg⟩ := hcnt R hw ht hs (lt_of_not_ge hf)
    refine (hco _ (min_le_right _ _)).trans ?_
    rw [one_div, inv_mul_eq_div]
    exact centralizer_gain (by omega : 0 < n) hL hT (Sixteen.exp_upper S R hn)
      (show x * log n = log T from div_mul_cancel₀ _ hl.ne') rfl hb hm hg

end Hexagon.Induct

end

-- HexLastKernel.lean
section

/-! # Two independent representatives of a restriction class

The quotient law below is taken before any relabelling. Its identity
mass is exactly the diagonal term in the collision calculation.
-/
namespace Hexagon.Anchor
open Equiv Real LowDegree Finset Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
  {S : Finset (Perm V)} {R : ℕ}

/-- The sum defining the probability in the anchor calculation. -/
def prob {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) : Prob V where
  w g := ∑ i, if f i = g then w i else 0
  nonneg _ := sum_nonneg fun i _ => by
    split
    · exact hn i
    · exact le_rfl
  total := by
    rw [sum_comm]
    simpa using ht

theorem prob_mem {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (g : Perm V) (hg : (prob w f hn ht).w g ≠ 0) :
    ∃ i, w i ≠ 0 ∧ f i = g := by
  by_contra! h
  apply hg
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · simp [h i hi]

/-- The draw given by `Tuple V m × ↥(ball S R) × ↥(ball S R)`. -/
abbrev Draw (S : Finset (Perm V)) (R m : ℕ) := Tuple V m × ↥(ball S R) × ↥(ball S R)

/--
The qmass given by `let u := RestrictionCount.weight S R Q u x.1 x.2.1 * u x.1 x.2.2 / (∑ k,
u x.1 k)`.
-/
def qmass (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) (x : Draw S R m) : ℝ :=
  let u := RestrictionCount.weight S R Q
  u x.1 x.2.1 * u x.1 x.2.2 / (∑ k, u x.1 k)

/-- The quotient given by `x.2.2.val⁻¹ * x.2.1.val`. -/
def quotient (x : Draw S R m) : Perm V := x.2.2.val⁻¹ * x.2.1.val

theorem qmass_nn (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) (x : Draw S R m) :
    0 ≤ qmass S R Q x := by
  have h (b) : 0 ≤ RestrictionCount.weight S R Q x.1 b := by
    rw [RestrictionCount.weight_eq]
    split <;> positivity
  exact div_nonneg (mul_nonneg (h _) (h _)) (sum_nonneg fun _ _ => h _)

theorem qmass_total (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) :
    ∑ x, qmass S R Q x = 1 := by
  simp only [Fintype.sum_prod_type, qmass, ClassField.class_mass]
  rw [sum_comm]
  simp only [RestrictionCount.weight, BallMixing.weights, sum_ite_eq, mem_univ,↓reduceIte,
    uniformWeight_sum]

/-- The kernel given by `prob (qmass S R Q) quotient (qmass_nn S R Q) (qmass_total S R Q)`. -/
def kernel (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) : Prob V :=
  prob (qmass S R Q) quotient (qmass_nn S R Q) (qmass_total S R Q)

theorem kernel_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (Q : Layer V m) (g : Perm V)
    (hg : (kernel S R Q).w g ≠ 0) :
    g ∈ ball S (2 * R) ∧ ∀ v ∈ Q.val, g v = v := by
  obtain ⟨⟨l, b, c⟩, hp, rfl⟩ := prob_mem _ _ (qmass_nn S R Q) (qmass_total S R Q) g hg
  have hb : images S R m Q b = l := by
    by_contra h
    simp [qmass, RestrictionCount.weight, BallMixing.weights, h] at hp
  have hc : images S R m Q c = l := by
    by_contra h
    simp [qmass, RestrictionCount.weight, BallMixing.weights, h] at hp
  refine ⟨quotient_mem hs b.property c.property, fun v hv => ?_⟩
  have he : b.val v = c.val v := agree S R m Q b c (hb.trans hc.symm) v hv
  change c.val⁻¹ (b.val v) = v
  rw [he]
  exact c.val.symm_apply_apply v

theorem kernel_one (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) :
    (kernel S R Q).w 1 = RestrictionCount.diag S R Q := by
  change (∑ x : Draw S R m, if quotient x = 1 then qmass S R Q x else 0) = _
  simp only [Fintype.sum_prod_type, quotient, inv_mul_eq_one, Subtype.val_inj,
    sum_ite_eq', mem_univ,↓reduceIte]
  rfl

open MatrixTransfer
variable {i : ℕ}

/-- The sum defining the moved in the anchor calculation. -/
def moved (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) : Prob V where
  w g := ∑ h : Perm V, ∑ Q : Layer V m, ClassWalk.coeff i m σ.w P h Q * (μ Q).w (h * g * h⁻¹)
  nonneg g := sum_nonneg fun h _ => sum_nonneg fun Q _ =>
    mul_nonneg (ClassWalk.coeff_nonneg σ.w σ.nonneg P h Q) ((μ Q).nonneg _)
  total := by
    rw [sum_comm]
    refine Eq.trans ?_ σ.total
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm,← ClassWalk.coeff_sum hi hm σ.w P h]
    refine sum_congr rfl fun Q _ => ?_
    rw [← mul_sum]
    have ht : (∑ g, (μ Q).w (h * g * h⁻¹)) = 1 :=
      ((MulAut.conj h).toEquiv.sum_comp (μ Q).w).trans (μ Q).total
    rw [ht, mul_one]

theorem moved_E (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) (f : Perm V → ℝ) :
    (moved hi hm μ σ P).E f = ∑ h : Perm V, ∑ Q : Layer V m,
      ClassWalk.coeff i m σ.w P h Q * (μ Q).E (fun g => f (h⁻¹ * g * h)) := by
  unfold Prob.E moved
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← (MulAut.conj h).toEquiv.sum_comp (fun g => (μ Q).w g * f (h⁻¹ * g * h)), mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change _ = _ * ((μ Q).w (h * g * h⁻¹) * f (h⁻¹ * (h * g * h⁻¹) * h))
  simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

theorem moved_symm (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (P : Tuple V i) (t : Perm V) (ht : fixes P t) (g : Perm V) :
    (moved hi hm μ (Prob.unif V) P).w (t * g * t⁻¹) =
      (moved hi hm μ (Prob.unif V) P).w g := by
  let c := ClassWalk.coeff i m (Prob.unif V).w P
  have ht' (h : Perm V) : onLayer i (h * t) (index P) = onLayer i h (index P) := by
    apply Subtype.ext
    change (index P).val.map (h * t).toEmbedding = (index P).val.map h.toEmbedding
    rw [index_val]
    ext v
    simp only [mem_map, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, he⟩
      exact ⟨P j, ⟨j, rfl⟩, show h (P j) = v by rw [← ht j]; exact he⟩
    · rintro ⟨_, ⟨j, rfl⟩, he⟩
      exact ⟨P j, ⟨j, rfl⟩, show h (t (P j)) = v by rw [ht j]; exact he⟩
  change _ = ∑ h, ∑ Q, c h Q * (μ Q).w (h * g * h⁻¹)
  rw [← Equiv.sum_comp (Equiv.mulRight t) (fun h => ∑ Q, c h Q * (μ Q).w (h * g * h⁻¹))]
  refine sum_congr rfl fun h _ => sum_congr rfl fun Q _ => ?_
  change c h Q * (μ Q).w (h * (t * g * t⁻¹) * h⁻¹) = c (h * t) Q * (μ Q).w (h * t * g * (h * t)⁻¹)
  simp only [c, ClassWalk.coeff, ht', mul_inv_rev, mul_assoc, Prob.unif, uniformWeight]

theorem moved_mem (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (σ : Prob V) (P : Tuple V i)
    (g : Perm V) (hg : (moved hi hm (kernel S R) σ P).w g ≠ 0) :
    fixes P g ∧ (σ.Supported S R → g ∈ ball S (4 * R)) := by
  obtain ⟨h, _, hh⟩ := exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨Q, _, hq⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨hc, hg'⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨ha, hfix⟩ := kernel_mem hs Q _ hg'
  have hσ : σ.w h ≠ 0 := by
    intro he
    simp [ClassWalk.coeff, he] at hc
  have hsub : (onLayer i h (index P)).val ⊆ Q.val := by
    by_contra he
    simp [ClassWalk.coeff, he] at hc
  constructor
  · intro j
    have hj : P j ∈ (index P).val := by rw [index_val]; exact mem_image_of_mem P (mem_univ j)
    have hx : h (P j) ∈ Q.val := hsub (mem_map.mpr ⟨P j, hj, rfl⟩)
    have he := hfix _ hx
    simpa using he
  · intro hp
    have hmem := hp h hσ
    have hx := WordBall.mul_mem (inv_mem hs hmem) (WordBall.mul_mem ha hmem)
    rw [show 4 * R = R + (2 * R + R) by omega]
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using hx

theorem moved_one (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Prob V) (P : Tuple V i) (hn : 1 < Fintype.card V) :
    (moved hi hm (kernel S R) σ P).w 1 ≤ (Fintype.card V : ℝ) ^ ((m : ℝ)-exponent S R) := by
  let b := (Fintype.card V : ℝ) ^ ((m : ℝ)-exponent S R)
  refine le_trans ?_ (σ.E_const b).le
  refine sum_le_sum fun h _ => ?_
  rw [← ClassWalk.coeff_sum hi hm σ.w P h, sum_mul]
  refine sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_
    (ClassWalk.coeff_nonneg σ.w σ.nonneg P h Q)
  rw [mul_one, mul_inv_cancel, kernel_one]
  exact RestrictionCount.power_bound S R Q hn

end
end Hexagon.Anchor

end

-- HexLastMimicBound.lean
section

/-! # Choosing the auxiliary set for all prefix lengths

We can take m to be the integer part of T−1. Zero movement will
be removed by conditioning, so even a constant bound below one
on its mass would suffice. -/
namespace Hexagon.Anchor
open Real Induct LayerNorm
noncomputable section
variable {L T : ℝ} {i m s D n : ℕ}

theorem long_log (hl : 0 < L) (ha : 100000 ≤ log L) : 10 ^ 16 ≤ L := calc
  _ ≤ (1000 : ℝ) ^ 6 := by norm_num
  _ ≤ exp 10000 ^ 6 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
  _ ≤ _ := by
    rw [← exp_natCast_mul,← le_log_iff_exp_le hl, Nat.cast_ofNat]
    linarith only [ha]

theorem gap (hL : 10 ^ 16 ≤ L) (hT : L ^ 3 ≤ T) (ht : 6 ≤ log T)
    (hm : m = ⌊T - 1⌋₊) (hi : (i : ℝ) ≤ (1 - (log T / L) / 100000000 / 4) * T) :
    i ≤ m ∧ 0 < (m : ℝ) ∧ (m : ℝ) ≤ 10 ^ 9 * L * ((m-i : ℕ) : ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hb : 10 ^ 11 * L ≤ T := by
    have hh : 10 ^ 11 ≤ L ^ 2 := by nlinarith only [hL]
    linarith only [mul_le_mul_of_nonneg_right hh hl.le, hT]
  have hp : 0 < T := by linarith only [hb, hl]
  have h₁ : (m : ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hb, hL])
  have h₂ : T-1 < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have h₃ := mul_le_mul_of_nonneg_right hi hl.le
  have h₄ := mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').le hp.le
  have h₅ := mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').ge hp.le
  have he : (m : ℝ) ≤ 10 ^ 9 * L * ((m : ℝ)-i) := by
    linarith only [h₁, mul_le_mul_of_nonneg_right h₂.le hl.le, h₃, h₄, h₅,
      mul_le_mul_of_nonneg_right ht hp.le, hb, hl]
  have hm' : 0 < (m : ℝ) := by linarith only [h₂, hb, hL]
  have hi' : i ≤ m := Nat.cast_le.mp (sub_nonneg.mp
    (pos_of_mul_pos_right (hm'.trans_le he) (by positivity)).le)
  exact ⟨hi', hm', by rwa [Nat.cast_sub hi']⟩

theorem decay (hL : 10 ^ 16 ≤ L) (hs : (s : ℝ) ≤ 11 * L) (hD : L ^ 4 ≤ D)
    (hm : 0 < (m : ℝ)) (hi : (m : ℝ) ≤ 10 ^ 9 * L * ((m - i : ℕ) : ℝ)) :
    2 * s ≤ D ∧ (max (2 * exp (-10 * D)) (beta m i (D-2 * s))) ^ 2 ≤ exp (-10000 * L ^ 2) := by
  have hl : 0 < L := by linarith only [hL]
  have h1 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L) (by decide)
  have h2 : 10 ^ 16 * L ^ 3 ≤ D := by
    linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L ^ 3), hD]
  have h3 : L ≤ L ^ 2 := by nlinarith only [hL]
  have hd : 2 * s ≤ D := by
    exact_mod_cast (show 2 * (s : ℝ) ≤ D by linarith only [hs, h2, h1, h3, hl])
  refine ⟨hd,?_⟩
  rcases max_choice (2 * exp (-10 * D)) (beta m i (D-2 * s)) with he|he
  · rw [he]
    calc
      _ ≤ (exp 1 * exp (-10 * D)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (by positivity)) _
      _ ≤ _ := by
        rw [← exp_add,← exp_natCast_mul, exp_le_exp, Nat.cast_ofNat]
        linarith only [h2, h1, h3, hL]
  rw [he, beta_sq]
  let a := ((D-2 * s + 1 : ℕ) : ℝ)
  have ha : 10000 * 10 ^ 9 * L ^ 3 ≤ a := by
    unfold a
    rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [h2, h1, h3, hs, hl]
  have hstep : max (1-a / m) 0 ≤ exp (-(a / m)) :=
    max_le (by linarith only [add_one_le_exp (-(a / m))]) (exp_pos _).le
  refine (pow_le_pow_left₀ (le_max_right _ _) hstep _).trans ?_
  rw [← exp_natCast_mul, exp_le_exp, mul_neg, neg_mul, neg_le_neg_iff, ← mul_div_assoc,
    le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg L),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (m-i))]

theorem costs (hn : 0 < (n : ℝ)) (hL : 10 ^ 16 ≤ log n) (hs : (s : ℝ) ≤ 11 * log n)
    {a : ℝ} (hnn : 0 ≤ a) (ha : a ≤ exp (-10000 * (log n) ^ 2)) :
    ((n : ℝ) + 1) * (a * ((n : ℝ) ^ s) ^ 2) ≤ error n * (error n ^ 2) ^ 2 ∧
    4 * n * ((n : ℝ) ^ s * error n ^ 2) ≤ error n ∧ error n < 1 := by
  let L := log n
  change 10 ^ 16 ≤ L at hL
  change (s : ℝ) ≤ 11 * L at hs
  change a ≤ exp (-10000 * L ^ 2) at ha
  have hl : 0 < L := by linarith only [hL]
  have h₂ : L ≤ L ^ 2 := by nlinarith only [hL]
  have hb : (n : ℝ) = exp L := (exp_log hn).symm
  have hc : (n : ℝ) ^ s ≤ exp (11 * L ^ 2) := by
    rw [hb,← exp_natCast_mul, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs hl.le]
  have h4 : 4 * (n : ℝ) ≤ exp (2 * L) := by
    rw [two_mul, exp_add, hb]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp L, hL]) (exp_pos _).le
  have hplus : (n : ℝ) + 1 ≤ exp (2 * L) := by linarith only [h4, hb, add_one_le_exp L, hL]
  change ((n : ℝ) + 1) * (a * ((n : ℝ) ^ s) ^ 2) ≤ exp (-1000 * L ^ 2) * (exp (-1000 * L ^ 2) ^ 2)
    ^ 2 ∧
    4 * n * ((n : ℝ) ^ s * exp (-1000 * L ^ 2) ^ 2) ≤ exp (-1000 * L ^ 2) ∧ exp (-1000 * L ^ 2) < 1
  refine ⟨?_,?_, exp_lt_one_iff.mpr (by nlinarith only [hl])⟩
  · have hh := mul_le_mul ha (pow_le_pow_left₀ (by positivity) hc 2) (by positivity) (exp_pos _).le
    refine le_trans (mul_le_mul hplus hh (by positivity) (exp_pos _).le) ?_
    simp only [← exp_natCast_mul,← exp_add, exp_le_exp, Nat.cast_ofNat]
    linarith only [h₂, hl]
  · refine (mul_le_mul h4 (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (exp_pos _).le).trans ?_
    simp only [← exp_natCast_mul,← exp_add, exp_le_exp, Nat.cast_ofNat]
    linarith only [h₂, hl]

end
end Hexagon.Anchor

end

end BabaiDiameter

namespace BabaiDiameter

-- HexObserveCenter.lean
section

/-! # Reducing the sampling error to Frobenius errors -/
namespace Hexagon.Observe
open Finset Equiv Four.Dist Law LowDegree
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ : ℝ} {ν : Prob V}

omit [DecidableEq V] in
lemma frob_pull (G H : Kernel V) (g : Perm V) : frob (pull G g) (pull H g) = frob G H := by
  let e : Test V ≃ Test V := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  refine Fintype.sum_equiv e _ _ fun _ => ?_
  refine Fintype.sum_equiv g _ _ fun _ => ?_
  exact Fintype.sum_equiv g _ _ fun _ => rfl

omit [DecidableEq V] in
lemma frob_triangle (G H K : Kernel V) : frob G K ≤ 2 * frob G H + 2 * frob H K := by
  unfold frob
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  linarith only [sq_nonneg (G x b z + K x b z - 2 * H x b z)]

omit [DecidableEq V] in
lemma center_discrepancy (G H K : Kernel V) (g : Perm V) (hk : Centered K) :
    discrepancy (center G) K g ≤
      ((Fintype.card V : ℝ) ^ 3)⁻¹ * (2 * frob G (pull H g) + 2 * frob H K) := by
  unfold discrepancy
  simp_rw [uniform_cube]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h (b : Test V) (x : V) : ∑ z, K (g x) (g ∘ b) (g z) = 0 :=
    (Equiv.sum_comp g (K (g x) (g ∘ b))).trans (hk _ _)
  refine (sum_le_sum fun b _ => sum_le_sum fun x _ =>
    center_contraction G x b _ (h b x)).trans ?_
  exact (frob_triangle G (pull H g) (pull K g)).trans_eq (by rw [frob_pull])

variable {r : ℕ} {a b : ℝ} {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}

theorem MatrixInput.mean_discrepancy (D : MatrixInput ν θ a b G K H)
    (hn : 0 < Fintype.card V) (hθ : 0 ≤ θ) :
    (∑ X : Tuple V r, prefixWeight X * ν.E
      (fun g => discrepancy (center (G X)) (K (g ∘ X)) g)) ≤
      (Fintype.card V : ℝ) ^ 2 * θ / 10 ^ 25 := by
  let n := (Fintype.card V : ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  let d (g : Perm V) (X : Tuple V r) := frob (G X) (pull (G (g ∘ X)) g)
  let e (Y : Fin r → V) := frob (G Y) (K Y)
  have hx (g : Perm V) : (∑ X : Tuple V r, prefixWeight X * e (g ∘ X)) =
      ∑ X : Tuple V r, prefixWeight X * e X :=
    Fintype.sum_equiv (onTuple r g) _ _ (fun _ => rfl)
  have h (g : Perm V) :
      (∑ X : Tuple V r, prefixWeight X * discrepancy (center (G X)) (K (g ∘ X)) g) ≤
      (n ^ 3)⁻¹ * (2 * (∑ X, prefixWeight X * d g X) +
        2 * (∑ X : Tuple V r, prefixWeight X * e X)) := by
    rw [← hx g]
    refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ => mul_le_mul_of_nonneg_left
      (center_discrepancy (G X) (G (g ∘ X)) (K (g ∘ X)) g (D.centered _))
      (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans_eq ?_
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    unfold d e n
    ring
  rw [← avg_weights ν prefixWeight (fun (X : Tuple V r) g =>
    discrepancy (center (G X)) (K (g ∘ X)) g)]
  refine (e_mono ν h).trans ?_
  rw [ν.E_mul, avg_add, ν.E_mul, ν.E_const, avg_weights ν prefixWeight (fun X g => d g X)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left D.moved (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left D.clip (by norm_num : (0 : ℝ) ≤ 2)))
    (by positivity : 0 ≤ (n ^ 3)⁻¹)).trans ?_
  change (n ^ 3)⁻¹ * (2 * (n ^ 5 * θ / 10 ^ 27) + 2 * (n ^ 5 * θ / 10 ^ 27)) ≤ n ^ 2 * θ / 10 ^ 25
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (pow_nonneg hn'.le 5) hθ]

end
end Hexagon.Observe

end

-- HexObserveCoefficients.lean
section

/-! # The coefficients of the two-term approximation

Comparison of Hilbert–Schmidt norms supplies both bounds on the
coefficients. No positivity of the coefficients is needed.
-/
namespace Hexagon.Observe
open Finset Equiv LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {a b θ : ℝ}

lemma coefficient_numbers {n M E : ℝ} (hn : 100 ≤ n) (hθ : 0 ≤ θ)
    (h₁ : 4 * M ≤ 5 * (n ^ 2 * (a ^ 2 + b ^ 2) + n * (2 * a * b)) + 20 * E)
    (h₂ : n ^ 2 * (a ^ 2 + b ^ 2) + n * (2 * a * b) ≤ 2 * M + 2 * E)
    (hl : 2 / 5 * n ^ 5 * θ ≤ M) (hu : M ≤ 2 * n ^ 5 * θ) (he : E ≤ n ^ 5 * θ / 10 ^ 27) :
    n ^ 3 * θ / 4 ≤ a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 ≤ 8 * n ^ 3 * θ := by
  have hn' : 0 < n := by linarith only [hn]
  have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ n * (a ^ 2 + b ^ 2))
  have hp := mul_nonneg (pow_nonneg hn'.le 5) hθ
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
    linarith only [h, h₁, hl, he, hp, mul_nonneg hn'.le (sq_nonneg (a-b))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  linarith only [h, h₂, hu, he, hp, mul_nonneg hn'.le (sq_nonneg (a + b))]

lemma average_bounds {J : Type} [Fintype J] (w f e : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (A : ℝ)
    (h : ∀ j, 4 * f j ≤ 5 * A + 20 * e j ∧ A ≤ 2 * f j + 2 * e j) :
    4 * (∑ j, w j * f j) ≤ 5 * A + 20 * (∑ j, w j * e j) ∧
    A ≤ 2 * (∑ j, w j * f j) + 2 * (∑ j, w j * e j) := by
  have h₁ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j).1 (hw j)
  have h₂ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j).2 (hw j)
  have mul (b : ℝ) (v : J → ℝ) : (∑ j, w j * (b * v j)) = b*∑ j, w j * v j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [mul_add, sum_add_distrib] at h₁ h₂
  rw [mul 4 f, mul 20 e,← sum_mul, ht, one_mul] at h₁
  rw [mul 2 f, mul 2 e,← sum_mul, ht, one_mul] at h₂
  exact ⟨h₁, h₂⟩

theorem coefficient_bound (G : (Fin r → V) → Kernel V) (H : Tuple V r → PairOp V)
    (hn : 100 ≤ Fintype.card V) (hr : r ≤ Fintype.card V) (hθ : 0 ≤ θ)
    (hrep : ∀ X : Tuple V r, Represents (G X) (H X))
    (hl : 2 / 5 * (Fintype.card V : ℝ) ^ 5 * θ ≤ ∑ X : Tuple V r, prefixWeight X * kernelMass (G X))
    (hu : (∑ X : Tuple V r, prefixWeight X * kernelMass (G X)) ≤ 2 * (Fintype.card V : ℝ) ^ 5 * θ)
    (he : (∑ X, prefixWeight X * defect (H X) a b) ≤ (Fintype.card V : ℝ) ^ 5 * θ / 10 ^ 27) :
    (Fintype.card V : ℝ) ^ 3 * θ / 4 ≤ a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 ≤ 8 * (Fintype.card V : ℝ) ^
      3 * θ := by
  have hh := average_bounds prefixWeight (fun X : Tuple V r => kernelMass (G X))
    (fun X => defect (H X) a b) (fun _ => by unfold prefixWeight; positivity)
    (prefix_total hr) _ (fun X => mass_compare _ _ a b (hrep X))
  rw [model_mass] at hh
  exact coefficient_numbers (by exact_mod_cast hn) hθ hh.1 hh.2 hl hu he

end
end Hexagon.Observe

end

-- HexObserveKernel.lean
section

/-! # Lemma 2 after the matrix estimates

The lists of the set scheme are sampled independently of the prefix
index. The clipped kernels need to have small average discrepancy and
a bounded operator norm. These assumptions now imply the prediction
estimate, with no predictor supplied.
-/
namespace Hexagon.Observe
open Finset Equiv Four Law Real
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ t : ℝ} {ξ ν : Prob V}

theorem kernel_atom (S : Scheme V) (w : J → ℝ) (X : J → R → V)
    (c : J → Kernel V) (K : (R → V) → Kernel V)
    (hn : 100 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hξ : Five.Strong ξ 6) (hν : Five.Separated ν)
    (hw : ∀ j, 0 ≤ w j) (htot : ∑ j, w j = 1)
    (ht : 1 ≤ t) (hθ : 0 ≤ θ) (hz : 1 / 10 ^ 12 ≤ t * θ)
    (hlen : (Fintype.card S.K : ℝ) + Fintype.card R ≤ 10 ^ 30 * log (Fintype.card V))
    (hc : ∀ j, Centered (c j))
    (hb : ∀ j x b z, |c j x b z| ≤ 2)
    (hsq : ∀ j x b, ∑ z, c j x b z ^ 2 ≤ 10 * (Fintype.card V : ℝ) * θ)
    (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card : ℝ)) ≤ 2 * t)
    (hmove : S.transport ξ + S.transport ν ≤ t / 10 ^ 25)
    (hmat : (∑ j, w j * ν.E (fun g => discrepancy (c j) (K (g ∘ X j)) g)) ≤
      (Fintype.card V : ℝ) ^ 2 * θ / 10 ^ 25)
    (hspread : ∃ H : Finset ((J × S.I) × Perm V),
      9 / 10 ≤ ∑ p ∈ H, pairWeight S w p.1 * ξ.w p.2 ∧
      ∀ p ∈ H, ((S.U p.1.2).card : ℝ) ≤ 2 * t ∧
        Spread (t * θ) (signal (S.U p.1.2) (c p.1.1) p.2)) :
    ∃ g, exp (-(10 : ℝ) ^ 66 * (log (Fintype.card V)) ^ 2) ≤ ν.w g := by
  have D : Input ξ ν t θ (pairWeight S w)
      (fun p => S.U p.2) (fun p => c p.1)
      (fun p => pack S (X p.1) p.2) (predict S K) := by
    refine ⟨by omega, hl, hξ, hν, fun p => mul_nonneg (hw p.1) (S.nn p.2),
      pair_total S w htot, ht, hz,?_, fun p => hc p.1, fun p => hb p.1,
      fun p => hsq p.1, hspread,?_⟩
    · simpa only [Slots, Fintype.card_sum, Nat.cast_add] using hlen
    · exact price_total S w X c K hn hξ (zero_le_one.trans ht) hθ hw htot
        hc hk hK hsize hmove hmat
  exact D.atom

end Hexagon.Observe

end

-- HexObserveSpread.lean
section

/-! # Simultaneous point separation on a set of large mass -/
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Four Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {t θ a b : ℝ} {ξ ν : Prob V}
    {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}

theorem spread_rows {G : Kernel V} {H : PairOp V} {U : Finset V} {g : Perm V}
    (hn : 0 < Fintype.card V) (ht : 1 ≤ t) (hθ : 0 < θ)
    (hl : t / 2 ≤ (U.card : ℝ)) (hu : (U.card : ℝ) ≤ t)
    (ht' : t ≤ (Fintype.card V : ℝ) / 10 ^ 9)
    (hG : Represents G H) (hab : (Fintype.card V : ℝ) ^ 3 * θ / 4 ≤ a ^ 2 + b ^ 2)
    (he : ∑ x, row H a b (vec U g) x ≤ (Fintype.card V : ℝ) ^ 4 * θ * t / 10 ^ 6) :
    Spread (t * θ) (signal U (center G) g) := by
  let n := (Fintype.card V : ℝ)
  let B := univ.filter fun x => n ^ 3 * (t * θ) / 1000 < row H a b (vec U g) x
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hb : 100 * B.card ≤ Fintype.card V := by
    have hs : B.card * (n ^ 3 * (t * θ) / 1000) ≤ n ^ 4 * θ * t / 10 ^ 6 := by
      rw [← nsmul_eq_mul,← sum_const]
      refine le_trans ?_ he
      exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => row_nn _ _ _ _ _)
    have h : 100 * (B.card : ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < n ^ 3 * (t * θ))
      linarith only [hs, mul_nonneg (Nat.cast_nonneg B.card)
        (by positivity : 0 ≤ n ^ 3 * (t * θ))]
    unfold n at h
    exact_mod_cast h
  have hu' : 100 * U.card ≤ Fintype.card V := by
    exact_mod_cast (show 100 * (U.card : ℝ) ≤ Fintype.card V by
      linarith only [hu, ht', Nat.cast_nonneg (α:=ℝ) (Fintype.card V)])
  let D := (B ∪ U.map g.toEmbedding)ᶜ
  have hd {x : V} (hx : x ∈ D) : x ∉ U.map g.toEmbedding ∧
      row H a b (vec U g) x ≤ n ^ 3 * (t * θ) / 1000 := by
    have h := mem_compl.mp hx
    exact ⟨fun h' => h (mem_union_right _ h'), le_of_not_gt fun h' =>
      h (mem_union_left _ (mem_filter.mpr ⟨mem_univ x, h'⟩))⟩
  refine ⟨D,?_,?_⟩
  · have h := card_union_le B (U.map g.toEmbedding)
    rw [card_map] at h
    unfold D
    rw [card_compl]
    omega
  exact fun _ hx _ hy hxy => separated_rows hn ht hθ.le hl hu ht' hG hab hxy
    (hd hx).1 (hd hy).1 (hd hx).2 (hd hy).2

/-- The sum over `x` of `row (H p.1.1) a b (vec (S.U p.1.2) p.2) x`. -/
def rowCost (S : Scheme V) (H : Tuple V r → PairOp V) (a b : ℝ) (p : Trial S r) :=
  ∑ x, row (H p.1.1) a b (vec (S.U p.1.2) p.2) x

theorem MatrixInput.mean_cost (D : MatrixInput ν θ a b G K H)
    (S : Scheme V) (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (ht : 1 ≤ t) (hθ : 0 < θ) (hu : ∀ i, ((S.U i).card : ℝ) ≤ t) :
    (∑ p, weight S ξ p * rowCost S H a b p) ≤ (Fintype.card V : ℝ) ^ 4 * θ * t / 10 ^ 20 := by
  let n := (Fintype.card V : ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr (by omega)
  have h (X : Tuple V r) : (∑ i, S.w i * ξ.E (fun h => rowCost S H a b ((X, i), h))) ≤
      2 * t / n * defect (H X) a b := by
    have h₀ : 0 ≤ defect (H X) a b := by
      unfold defect
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h₁ (i : S.I) := (row_mean hn hξ (S.U i) (H X) a b).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu i) (by norm_num : (0 : ℝ) ≤ 2)) hn'.le) h₀)
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (S.nn i)).trans_eq
      (by rw [← sum_mul, S.total, one_mul])
  rw [by_prefix]
  refine (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X)
    (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans ?_
  have he : (∑ X, prefixWeight X * (2 * t / n * defect (H X) a b)) =
      2 * t / n * ∑ X, prefixWeight X * defect (H X) a b := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left D.approximation (by positivity : 0 ≤ 2 * t / n)).trans ?_
  change 2 * t / n * (n ^ 5 * θ / 10 ^ 27) ≤ n ^ 4 * θ * t / 10 ^ 20
  rw [div_mul_eq_mul_div, div_le_iff₀ hn']
  linarith only [mul_nonneg (mul_nonneg (pow_nonneg hn'.le 5) hθ.le) (zero_le_one.trans ht)]

theorem MatrixInput.spread (D : MatrixInput ν θ a b G K H)
    (S : Scheme V) (hn : 100 ≤ Fintype.card V) (hr : r ≤ Fintype.card V)
    (hξ : Five.Strong ξ 6) (ht : 1 ≤ t) (hθ : 0 < θ)
    (ht' : t ≤ (Fintype.card V : ℝ) / 10 ^ 9)
    (hu : ∀ i, ((S.U i).card : ℝ) ≤ t)
    (hmean : t - (∑ i, S.w i * ((S.U i).card : ℝ)) ≤ t / 10 ^ 6) :
    ∃ A : Finset (Trial S r), 9 / 10 ≤ ∑ p ∈ A, weight S ξ p ∧
      ∀ p ∈ A, ((S.U p.1.2).card : ℝ) ≤ 2 * t ∧
        Spread (t * θ) (signal (S.U p.1.2) (center (G p.1.1)) p.2) := by
  have hn' : 0 < Fintype.card V := by omega
  have he := D.mean_cost S hn hξ ht hθ hu
  obtain ⟨A, hA, ha⟩ := accepted (weight S ξ) (fun p => ((S.U p.1.2).card : ℝ))
    (rowCost S H a b) (show 0 < (Fintype.card V : ℝ) ^ 4 * θ by positivity)
    (zero_lt_one.trans_le ht) (weight_nn S ξ) (weight_total S ξ hr)
    (fun p => hu p.1.2) (fun _ => sum_nonneg fun _ _ => row_nn _ _ _ _ _)
    (by rw [weight_size S ξ hr]; exact hmean) he
  refine ⟨A, hA,?_⟩
  intro p hp
  obtain ⟨hsize, hcost⟩ := ha p hp
  exact ⟨(hu p.1.2).trans (by linarith only [ht]), spread_rows hn' ht hθ hsize
    (hu p.1.2) ht' (D.represents _) D.lower hcost⟩

end
end Hexagon.Observe

end

-- HexOrderCombined.lean
section

/-! # The polynomial large-order theorem from a scalar cycle average

The estimate is needed only in the intermediate order range. All uses
of powers, orbit lengths, displacement, and tuple iteration are internal. -/
namespace HexOrder
open Hexagon Finset WordBall Seventeen Equiv Real

/-- The uniform condition on cycle input used in the hex order argument. -/
def CycleInput (C : ℝ) (E e n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → C + 1 ≤ log n → ∀ R : ℕ, 1 ≤ R →
      ∀ h ∈ ball S R, n ^ (E + 100) < orderOf h →
        (∀ r : ℕ, n ≤ r ^ e → orderOf h ≤ n ^ (6 * r)) → ¬ Small S (R * n ^ E) →
        ∃ Q : ℕ, 0 < Q ∧ Q ≤ n ^ E ∧ Averaged S (h ^ Q) ⌈C * log n⌉₊ e (R * n ^ E)

theorem large_order_of_cycles {C : ℝ} {E e n₀ : ℕ}
    (hc : 0 < C) (pick : CycleInput C E e n₀) :
    LargeOrder C (exponent C (E + 3) (e * 4)) (max n₀ ⌈exp (C + 1)⌉₊) := by
  intro X _ _ S n h₀ h R hr g hg ho
  have hn : 9 ≤ n := le_trans (by decide : 9 ≤ 10 ^ 16) h.degree
  have hn' : 0 < n := by omega
  have hl : 1 ≤ log n := le_trans (by norm_num : (1 : ℝ) ≤ 100000000) h.large
  have ht : C + 1 ≤ log n := (le_log_iff_exp_le (by positivity)).mpr
    (Nat.ceil_le.mp (le_trans (le_max_right _ _) h₀))
  have ha : R * n ^ (E + 100) ≤ R * n ^ (exponent C (E + 3) (e * 4)) :=
    Nat.mul_le_mul_left R (Nat.pow_le_pow_right hn' (by unfold exponent; omega))
  by_cases hu : orderOf g ≤ n ^ (E + 100)
  · have hcard : 2 ≤ Fintype.card X := by
      change 9 ≤ Fintype.card X at hn
      omega
    obtain ⟨m, hm, hm', hm''⟩ := small_support_power g 2 hcard ho
    exact Or.inl ⟨g ^ m, ball_mono ((Nat.mul_le_mul_left R (hm.trans hu)).trans ha)
      (word_power hg m), hm', by omega⟩
  by_cases hv : Small S (R * n ^ E)
  · obtain ⟨a, ha', ha₀, hc⟩ := hv
    exact Or.inl ⟨a, ball_mono ((Nat.mul_le_mul_left R
      (Nat.pow_le_pow_right hn' (by omega : E ≤ E + 100))).trans ha) ha', ha₀, hc⟩
  by_cases hx : ∀ r : ℕ, n ≤ r ^ e → orderOf g ≤ n ^ (6 * r)
  swap
  · push Not at hx
    obtain ⟨r, hr₀, hr₁⟩ := hx
    exact Or.inr ((extreme_order h.symm h.nine h.large hc ht hr hg hr₀ hr₁).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn' (by unfold exponent; omega))))
  obtain ⟨Q, hq, hq', hp⟩ :=
    pick S (le_trans (le_max_left _ _) h₀) h ht R hr g hg (lt_of_not_ge hu) hx hv
  have hm : g ^ Q ∈ ball S (R * n ^ E * n ^ 3) :=
    ball_mono (le_trans (Nat.mul_le_mul_left _ hq')
      (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hn'))) (word_power hg Q)
  have hk : 1 ≤ ⌈C * log n⌉₊ := Nat.ceil_pos.mpr (mul_pos hc (zero_lt_one.trans_le hl))
  have hu' : n ^ 100 < orderOf (g ^ Q) := order_after_power hq hq' (lt_of_not_ge hu)
  have hw : 1 ≤ R * n ^ E * n ^ 3 := Nat.mul_pos (Nat.mul_pos hr (pow_pos hn' _)) (pow_pos hn' _)
  have hk' : 2 * ⌈C * log n⌉₊ ≤ n :=
    (Nat.mul_le_mul_left 2 (show ⌈C * log n⌉₊ ≤ ⌈C * log n⌉₊ ^ 2 by nlinarith)).trans
      (tuple_room h.large hc ht)
  refine Or.inr ((routes h.symm h.nine hn hw hk hm hu'
    (hp.prepared (show 2 ≤ n by omega) hk')).mono ?_)
  change R * n ^ E * n ^ 3 * n ^ 100 * (4 + 2 * (e * 4)) ^ ⌈C * log n⌉₊ ≤ R * n ^ (exponent C (E +
    3) (e * 4))
  rw [exponent, pow_add, pow_add, pow_add,← Nat.mul_assoc R,← Nat.mul_assoc R,← Nat.mul_assoc R]
  exact Nat.mul_le_mul_left _ (polynomial hl hc (e * 4))

end HexOrder

end

-- HexOrderFinish.lean
section

/-! # The averaged avoidance law for every exceptional support -/
namespace HexOrder
open Finset Equiv WordBall
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W K k : ℕ} {T : ℝ} {a : Perm X}

lemma centered (Y V : Finset X) (hp : 0 < (Y.card : ℝ))
    (h : ((Y ∩ V).card : ℝ) / Y.card ≤ 1) :
    let p := ((Y ∩ V).card : ℝ) / Y.card
    let f := fun z => mark V z - p
    (∑ z ∈ Y, f z) = 0 ∧ energy Y f ≤ Fintype.card X := by
  intro p f
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp₁ : p ≤ 1 := h
  constructor
  · unfold f
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold p
    rw [mul_div_cancel₀ _ hp.ne']
    simp only [mark,← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one, sub_self]
  · calc
      _ ≤ ∑ _z ∈ Y, (1 : ℝ) := by
        refine sum_le_sum fun z _ => ?_
        unfold f mark
        split
        · nlinarith only [hp₀, hp₁]
        · nlinarith only [hp₀, hp₁]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_le.mpr (card_le_univ _)

theorem Frame.averaged (H : Frame a K k T) (s : Hexagon.Ready S) (ha : ShortTurns S W a)
    (hl : 210 ^ 2080 ≤ Fintype.card X) : Averaged S a K 2080 W := by
  intro m hm hsmall
  obtain ⟨x, hx⟩ : ∃ x, (a ^ m) x ≠ x := by
    by_contra! he
    exact hm (Equiv.ext he)
  let y := (a ^ m) x
  let V := (a ^ m).supportFinset
  let Y := rest x y
  let p := ((Y ∩ V).card : ℝ) / Y.card
  let f := fun z => mark V z - p
  have hn := H.degree
  have hy := rest_card hx.symm
  have hp : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (by unfold Y y; omega)
  have hp' : p ≤ 1 / 50 := by
    refine (div_le_iff₀ hp).mpr ?_
    have hcap : (Y ∩ V).card ≤ (a ^ m).supportFinset.card := card_le_card inter_subset_right
    have hnat : (Y ∩ V).card * 50 ≤ 1 * Y.card := by
      rw [show Y.card = Fintype.card X - 2 from hy]
      omega
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    exact_mod_cast hnat
  obtain ⟨hf, he⟩ := centered Y V hp (hp'.trans (by norm_num))
  have hsub : a.supportFinsetᶜ ⊆ rest x y := by
    intro z hz
    have hz' := pow_at (Perm.notMem_supportFinset_iff.mp (mem_compl.mp hz)) m
    rw [in_rest]
    exact ⟨fun e => hx (e ▸ hz'), fun e => hx ((a ^ m).injective (show (a ^ m) y = y from e ▸ hz'))⟩
  obtain ⟨C, hc, hK, F, hF, hb⟩ := H.run s ha hx.symm V p a.supportFinsetᶜ f hsub (Subset.refl _)
    hf (first_law _ _ _ _ _ _ _) (Or.inl ⟨rfl, he⟩)
  obtain ⟨b, hb', hcost⟩ := round_energy (by omega) hl (energy_nn _ _) hb
  obtain ⟨I, i, w, q, hw, ht, hq, heq⟩ := hF
  refine ⟨x, C, letters S W x y C, b, p, I, i, w, q, hx, hK,
    fun z hz => Perm.notMem_supportFinset_iff.mp (mem_compl.mp (hc hz)), letters_inv s.symm,
    fun _ h => mem_filter.mp h, hw, ht, hq, hp',?_, hcost⟩
  change energy Y (fun z => load w q V z - p) ≤ (b : ℝ) / 32
  rw [← funext heq]
  exact hb'

end HexOrder

end

end BabaiDiameter
