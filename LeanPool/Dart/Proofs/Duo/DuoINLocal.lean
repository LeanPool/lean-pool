/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Duo.DuoINHelpers
public import LeanPool.Dart.Proofs.FPF.DuoBezoutFPF

/-! # Local left duo right IN rings: the layer `J / J²`

Setting: `R` local, left duo (`P84.left`), right IN (`P106.right`), with a right Kasch element
`s₀ ≠ 0`, `s₀ J = 0`.  By `DuoIN.rightDual_of_kasch` and `DuoIN.rightDuo_of_rightDual`, `R` is then
right dual and duo on both sides.  This file sets up, elementwise:

* `DuoIN.M = l(J²) = {a | a j j' = 0}` and `DuoIN.J2 = r(M)`; `J2` is the right ideal spanned by
  the products `j j'` (`DuoIN.J2_le_span`), `l(J2) = M`, and `J2 M = 0` (the "twist" lemma
  `DuoIN.mul_eq_zero_of_mem_J2`: `j m = m y` with `y ∈ J` for `m ≠ 0`, by duo on both sides);
* `DuoIN.exists_mem_M_mul_ne_zero` (no nilpotence needed): for
  `x ∈ J ∖ J2` some `a ∈ M` has `a x ≠ 0`.
-/

@[expose] public section



universe u

namespace DartLean

namespace DuoIN

open MulOpposite

variable {R : Type u} [Ring R]

section Basic

variable [IsLocalRing R]

theorem nonunit_add {a b : R} (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) : ¬ IsUnit (a + b) :=
  IsLocalRing.nonunits_add ha hb

theorem nonunit_mul_left (a : R) {b : R} (hb : ¬ IsUnit b) : ¬ IsUnit (a * b) := fun h =>
  hb (IsLocalRing.isUnit_right_of_isUnit_mul h)

theorem nonunit_mul_right {a : R} (ha : ¬ IsUnit a) (b : R) : ¬ IsUnit (a * b) := fun h =>
  ha (IsLocalRing.isUnit_left_of_isUnit_mul h)

theorem eq_zero_of_eq_mul {j x : R} (hj : ¬ IsUnit j) (h : x = j * x) : x = 0 := by
  have hu : IsUnit (1 - j) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits j hj
  have : (1 - j) * x = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact hu.mul_right_eq_zero.mp this

theorem eq_zero_of_eq_mul' {j x : R} (hj : ¬ IsUnit j) (h : x = x * j) : x = 0 := by
  have hu : IsUnit (1 - j) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits j hj
  have : x * (1 - j) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  exact hu.mul_left_eq_zero.mp this

end Basic

theorem nonunit_neg {a : R} (ha : ¬ IsUnit a) : ¬ IsUnit (-a) := fun h => ha (IsUnit.neg_iff a
    |>.mp h)

/-- Left duo, elementwise: `x R ⊆ R x`. -/
theorem duoL (h84 : P84.left R) (x r : R) : ∃ r', x * r = r' * x := by
  have : (Ideal.span ({x} : Set R)).IsTwoSided := h84 _
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp
    (Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self x))
  exact ⟨r', hr'.symm⟩

variable (R) in
/-- `M = l(J²) = {a | a j j' = 0 for all nonunits j, j'}`. -/
def M : Set R := {a | ∀ j j' : R, ¬ IsUnit j → ¬ IsUnit j' → a * j * j' = 0}

variable (R) in
/-- `J2 = r(M)`; by right duality this is the right ideal spanned by the products `j j'`. -/
def J2 : Set R := {y | ∀ a ∈ M R, a * y = 0}

theorem zero_mem_M : (0 : R) ∈ M R := fun _ _ _ _ => by simp

theorem add_mem_M {a b : R} (ha : a ∈ M R) (hb : b ∈ M R) : a + b ∈ M R := fun j j' hj hj' => by
  rw [add_mul, add_mul, ha j j' hj hj', hb j j' hj hj', add_zero]

theorem neg_mem_M {a : R} (ha : a ∈ M R) : -a ∈ M R := fun j j' hj hj' => by
  rw [neg_mul, neg_mul, ha j j' hj hj', neg_zero]

theorem sub_mem_M {a b : R} (ha : a ∈ M R) (hb : b ∈ M R) : a - b ∈ M R := by
  rw [sub_eq_add_neg]; exact add_mem_M ha (neg_mem_M hb)

theorem mul_mem_M_left (r : R) {a : R} (ha : a ∈ M R) : r * a ∈ M R := fun j j' hj hj' => by
  rw [mul_assoc, mul_assoc, ← mul_assoc a, ha j j' hj hj', mul_zero]

theorem mul_mem_M_right [IsLocalRing R] {a : R} (ha : a ∈ M R) (r : R) : a * r ∈ M R :=
  fun j j' hj hj' => by
  rw [mul_assoc a, ha _ j' (nonunit_mul_left r hj) hj']

theorem zero_mem_J2 : (0 : R) ∈ J2 R := fun _ _ => mul_zero _

theorem add_mem_J2 {x y : R} (hx : x ∈ J2 R) (hy : y ∈ J2 R) : x + y ∈ J2 R := fun a ha => by
  rw [mul_add, hx a ha, hy a ha, add_zero]

theorem mul_mem_J2_right {y : R} (hy : y ∈ J2 R) (r : R) : y * r ∈ J2 R := fun a ha => by
  rw [← mul_assoc, hy a ha, zero_mul]

theorem mul_mem_J2_left [IsLocalRing R] (r : R) {y : R} (hy : y ∈ J2 R) : r * y ∈ J2 R :=
  fun a ha => by rw [← mul_assoc]; exact hy _ (mul_mem_M_right ha r)

theorem mul_mem_J2 {j j' : R} (hj : ¬ IsUnit j) (hj' : ¬ IsUnit j') : j * j' ∈ J2 R :=
  fun a ha => by rw [← mul_assoc]; exact ha j j' hj hj'

/-- `l(J2) = M`. -/
theorem mem_M_of_forall_J2 {a : R} (h : ∀ y ∈ J2 R, a * y = 0) : a ∈ M R := fun j j' hj hj' => by
  rw [mul_assoc]; exact h _ (mul_mem_J2 hj hj')

/-- `J2` as a right ideal (a left ideal of `Rᵐᵒᵖ`). -/
def J2op : Ideal Rᵐᵒᵖ where
  carrier := {z | z.unop ∈ J2 R}
  add_mem' ha hb := add_mem_J2 ha hb
  zero_mem' := zero_mem_J2
  smul_mem' c z hz := by
    change z.unop * c.unop ∈ J2 R
    exact mul_mem_J2_right hz _

theorem mem_J2op {z : Rᵐᵒᵖ} : z ∈ (J2op : Ideal Rᵐᵒᵖ) ↔ z.unop ∈ J2 R := Iff.rfl

section Kasch

theorem mem_M_of_kasch {s : R} (hsJ : ∀ j : R, ¬ IsUnit j → s * j = 0) : s ∈ M R :=
  fun j j' hj _ => by rw [hsJ j hj, zero_mul]

theorem nonunit_of_mem_J2 {s : R} (hs0 : s ≠ 0) (hsJ : ∀ j : R, ¬ IsUnit j → s * j
    = 0)
    {y : R} (hy : y ∈ J2 R) : ¬ IsUnit y := fun hu =>
  hs0 (hu.mul_left_eq_zero.mp (hy s (mem_M_of_kasch hsJ)))

/-- In a duo local ring, `j m = m y` for some nonunit `y` whenever `m ≠ 0` and `j` is a nonunit. -/
theorem exists_mul_eq_mul_nonunit [IsLocalRing R] (h84 : P84.left R) (h84r : P84.right R) {m j :
    R}
    (hm0 : m ≠ 0) (hj : ¬ IsUnit j) : ∃ y : R, ¬ IsUnit y ∧ j * m = m * y := by
  obtain ⟨y, hy⟩ := DartLean.DuoBezoutFPF.rightDuo_elem h84r m j
  refine ⟨y, fun ⟨u, hu⟩ => hm0 ?_, hy⟩
  subst hu
  obtain ⟨r, hr⟩ := duoL h84 m ↑u⁻¹
  refine eq_zero_of_eq_mul (nonunit_mul_right hj r) ?_
  calc m = m * ↑u * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = j * (m * ↑u⁻¹) := by rw [← hy, mul_assoc]
    _ = j * r * m := by rw [hr, mul_assoc]

/-- The twist lemma for generators: `j j' M = 0`. -/
theorem mul_mul_eq_zero_of_mem_M [IsLocalRing R] (h84 : P84.left R) (h84r : P84.right R) {m j j'
    : R}
    (hm : m ∈ M R) (hj : ¬ IsUnit j) (hj' : ¬ IsUnit j') : j * j' * m = 0 := by
  by_cases hm0 : m = 0
  · rw [hm0, mul_zero]
  obtain ⟨y', hy', h'⟩ := exists_mul_eq_mul_nonunit h84 h84r hm0 hj'
  obtain ⟨y, hy, h⟩ := exists_mul_eq_mul_nonunit h84 h84r hm0 hj
  rw [mul_assoc, h', ← mul_assoc, h]
  exact hm y y' hy hy'

/-- `J2` is spanned (as a right ideal) by the products `j j'`: right duality for that span. -/
theorem J2_le_span (h91 : P91.right R) {y : R} (hy : y ∈ J2 R) :
    op y ∈ Ideal.span {z : Rᵐᵒᵖ | ∃ j j' : R, ¬ IsUnit j ∧ ¬ IsUnit j' ∧ z = op (j * j')} := by
  set P := Ideal.span {z : Rᵐᵒᵖ | ∃ j j' : R, ¬ IsUnit j ∧ ¬ IsUnit j' ∧ z = op (j * j')}
  rw [← SetLike.mem_coe, ← h91 P]
  intro y' hy'
  have hM : y'.unop ∈ M R := fun j j' hj hj' => by
    have := congrArg unop (hy' (op (j * j')) (Ideal.subset_span ⟨j, j', hj, hj', rfl⟩))
    simpa [mul_assoc] using this
  apply unop_injective
  simpa using hy _ hM

/-- **Twist lemma**: `J2 · M = 0`, i.e. `l(J²) ⊆ r(J²)`. -/
theorem mul_eq_zero_of_mem_J2 [IsLocalRing R] (h84 : P84.left R) (h84r : P84.right R) (h91 :
    P91.right R)
    {y m : R} (hy : y ∈ J2 R) (hm : m ∈ M R) : y * m = 0 := by
  have key : ∀ z ∈ Ideal.span {z : Rᵐᵒᵖ | ∃ j j' : R, ¬ IsUnit j ∧ ¬ IsUnit j' ∧ z = op (j * j')},
      ∀ m ∈ M R, z.unop * m = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, j', hj, hj', rfl⟩ := hz
      exact fun m hm => mul_mul_eq_zero_of_mem_M h84 h84r hm hj hj'
    | zero => exact fun m _ => by simp
    | add a b _ _ ha hb => exact fun m hm => by rw [unop_add, add_mul, ha m hm, hb m hm, add_zero]
    | smul c z _ hz =>
      exact fun m hm => by
        rw [smul_eq_mul, unop_mul, mul_assoc]
        exact hz _ (mul_mem_M_left _ hm)
  simpa using key _ (J2_le_span h91 hy) m hm

/-- For a nonunit `x ∉ J2` some `a ∈ M` has `a x ≠ 0`.  If
`l(Jx) = l(x)` then right duality gives `x ∈ Jx`, so `x = 0`; so some `a` kills `Jx` but not `x`.
Right IN for `xR` and `J2` (whose meet lies in `Jx`) splits `a = a₁ + a₂` with `a₁ x = 0` and
`a₂ ∈ l(J2) = M`. -/
theorem exists_mem_M_mul_ne_zero [IsLocalRing R] (h84 : P84.left R) (h106 : P106.right R)
    (h91 : P91.right R) {x : R} (hxJ2 : x ∉ J2 R) :
    ∃ a ∈ M R, a * x ≠ 0 := by
  let T : Ideal Rᵐᵒᵖ :=
    { carrier := {z | ∃ j : R, ¬ IsUnit j ∧ z.unop = j * x}
      add_mem' := by
        rintro a b ⟨j, hj, ha⟩ ⟨j', hj', hb⟩
        exact ⟨j + j', nonunit_add hj hj', by rw [unop_add, ha, hb, add_mul]⟩
      zero_mem' := ⟨0, not_isUnit_zero, by simp⟩
      smul_mem' := by
        rintro c z ⟨j, hj, hz⟩
        obtain ⟨r', hr'⟩ := duoL h84 x c.unop
        exact ⟨j * r', nonunit_mul_right hj r', by
          rw [smul_eq_mul, unop_mul, hz, mul_assoc, hr', mul_assoc]⟩ }
  obtain ⟨a, haJ, hax⟩ : ∃ a : R, (∀ j : R, ¬ IsUnit j → a * (j * x) = 0) ∧ a * x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hxT : op x ∈ T := by
      rw [← SetLike.mem_coe, ← h91 T]
      intro y hy
      have : y.unop * x = 0 := hcon y.unop fun j hj => by
        have := congrArg unop (hy (op (j * x)) ⟨j, hj, rfl⟩)
        simpa using this
      apply unop_injective
      simpa using this
    obtain ⟨j, hj, hjx⟩ := hxT
    rw [unop_op] at hjx
    exact hxJ2 (by rw [eq_zero_of_eq_mul hj hjx]; exact zero_mem_J2)
  obtain ⟨b, c, hb, hc, rfl⟩ := rightIN h106 (Ideal.span {op x}) J2op a fun z hz => by
    obtain ⟨hzx, hzJ⟩ := Submodule.mem_inf.mp hz
    obtain ⟨r, hr⟩ := mem_span_op.mp hzx
    rw [hr]
    rw [mem_J2op, hr] at hzJ
    obtain ⟨r', hr'⟩ := duoL h84 x r
    rw [hr']
    refine haJ r' fun ⟨u, hu⟩ => hxJ2 ?_
    have : x = ↑u⁻¹ * (x * r) := by rw [hr', ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact mul_mem_J2_left _ hzJ
  have hbx : b * x = 0 := by simpa using hb (op x) (Ideal.mem_span_singleton_self _)
  have hcM : c ∈ M R := mem_M_of_forall_J2 fun y hy => by simpa using hc (op y) hy
  refine ⟨c, hcM, ?_⟩
  rwa [add_mul, hbx, zero_add] at hax

end Kasch

end DuoIN

end DartLean
