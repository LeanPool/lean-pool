/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Chart
public import LeanPool.EffectiveBGT.Quotient

/-! # First chart in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local
variable {G : Type} {L : Local G}

open Classical in
/-- Before any central quotient we have a stronger binary estimate. -/
structure Initial (L : Local G) where
  finite : Finite G
  cancel : L.Cancellative Set.univ
  /-- The index set of the initial chart coordinates. -/
  I : Type
  /-- The initial chart vector associated with a local element. -/
  v : G → I → ℝ
  /-- The regularized cost assigned to each local element. -/
  d : G → ℝ
  nn : ∀ x, 0 ≤ d x
  zero : ∀ x, d x = 0 ↔ x = L.e
  inv : ∀ x, d (L.inv x) = d x
  coord : ∀ x i, |v x i| ≤ d x
  sup : ∀ x c, 0 ≤ c → (∀ i, |v x i| ≤ c) → d x ≤ c
  binary : ∀ {x y}, d x + d y ≤ 5 → L.mul x y (L.total x y)
  error : ∀ {x y z}, L.mul x y z → ∀ i, |v z i - v x i - v y i| ≤ d x * d y / 1000000

namespace Initial
variable (C : Initial L)

open Classical in
theorem bound {x y z : G} (m : L.mul x y z) :
    C.d z ≤ C.d x + C.d y + C.d x * C.d y / 1000000 := by
  have a := C.nn x
  have b := C.nn y
  apply C.sup _ _ (by positivity)
  intro i
  obtain ⟨p, q⟩ := abs_le.mp (C.error m i)
  obtain ⟨e, f⟩ := abs_le.mp (C.coord x i)
  obtain ⟨u, v⟩ := abs_le.mp (C.coord y i)
  exact abs_le.mpr ⟨by linarith only [p, e, u], by linarith only [q, f, v]⟩

open Classical in
theorem word (w : List G) (le : weightSum C.d w ≤ 1) :
    C.d (L.val w) ≤ 2 * weightSum C.d w ∧
    ∀ i, |C.v (L.val w) i - weightSum (fun x => C.v x i) w| ≤ (weightSum C.d w) ^ 2 / 1000 := by
  induction w with
  | nil =>
    have e := (C.zero L.e).mpr rfl
    simp [val, e, fun i => abs_nonpos_iff.mp ((C.coord _ i).trans_eq e)]
  | cons x w ih =>
    rw [weightSum_cons] at le ⊢
    have nx := C.nn x
    have ny := weightSum_nn C.nn w
    obtain ⟨b, est⟩ := ih (by linarith)
    have m := C.binary (x := x) (y := L.val w) (by linarith)
    have bd := mul_le_mul_of_nonneg_left b nx
    constructor
    · change C.d (L.total x (L.val w)) ≤ _
      refine (C.bound m).trans ?_
      nlinarith
    intro i
    rw [weightSum_cons]
    change |C.v (L.total x (L.val w)) i - _| ≤ _
    obtain ⟨p, q⟩ := abs_le.mp (C.error m i)
    obtain ⟨u, v⟩ := abs_le.mp (est i)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg nx ny]

open Classical in
theorem bracket (x y : G) (le : C.d x + C.d y ≤ 1 / 10) :
    ∃ z, L.mul (L.total y x) z (L.total x y) ∧ C.d z ≤ C.d x * C.d y := by
  let a := L.total y x
  let b := L.total x y
  let z := L.total (L.inv a) b
  have nx := C.nn x
  have ny := C.nn y
  have p := C.binary (x := y) (y := x) (by linarith)
  have q := C.binary (x := x) (y := y) (by linarith)
  have na : C.d a ≤ 1 / 5 := (C.bound p).trans (by nlinarith)
  have nb : C.d b ≤ 1 / 5 := (C.bound q).trans (by nlinarith)
  have r : L.mul (L.inv a) b z := C.binary (by rw [C.inv]; linarith)
  have nz := C.nn z
  have s := C.bound r
  rw [C.inv] at s
  have t := C.binary (x := a) (y := z) (by nlinarith [C.nn a, C.nn b])
  rw [← L.assoc (L.rightInv a) r (L.left b) t] at t
  refine ⟨z, t,?_⟩
  have u : C.d z ≤ 2 * C.d x * C.d y / 1000000 + C.d a * C.d z / 1000000 := by
    have := C.nn a
    apply C.sup _ _ (by positivity)
    intro i
    obtain ⟨a1, a2⟩ := abs_le.mp (C.error p i)
    obtain ⟨b1, b2⟩ := abs_le.mp (C.error q i)
    obtain ⟨c1, c2⟩ := abs_le.mp (C.error t i)
    unfold a b at c1 c2
    unfold a
    rw [abs_le]
    constructor <;> linarith only [a1, a2, b1, b2, c1, c2]
  linarith only [u, mul_le_mul_of_nonneg_right na nz, nz]

open Classical in
/-- The chart built from the initial linear tests for the local quotient. -/
def chart : Chart L where
  finite := C.finite
  cancel := C.cancel
  I := C.I
  v := C.v
  d := C.d
  nn := C.nn
  zero := C.zero
  inv := C.inv
  coord := C.coord
  sup := C.sup
  binary := C.binary
  estimate := fun w le => (C.word w le).2
  bracket := C.bracket

end Initial

namespace Paths.Regular
variable {A : Finset G} {K : Budget} (h : L.Covered K A) (R : Regular L A K)

open Classical in
/-- Ten times the cost of the chosen representative of a regular class. -/
def size (x : R.Class) := 10 * R.t (R.rep x)

open Classical in
theorem size_pi {x : G} (hx : x ∈ R.inner 1) : R.size (R.pi h x) = 10 * R.t x := by
  rw [size, R.length_congr (R.near h (R.rep_mem _)) (R.near h hx)
    ((R.rep_vec _).trans (R.pi_val h hx))]

open Classical in
include h in
theorem size_nn (x : R.Class) : 0 ≤ R.size x :=
  mul_nonneg (by norm_num) (R.nn (R.near h (R.rep_mem x)))

open Classical in
theorem size_zero (x : R.Class) : R.size x = 0 ↔ x = (R.quotient h).e := by
  constructor
  · intro e
    unfold size at e
    have z := (mul_eq_zero.mp e).resolve_left (by norm_num)
    apply Subtype.ext
    change x.val = (R.pi h L.e).val
    rw [R.pi_val h (R.unit h zero_le_one), ← R.rep_vec x]
    funext i
    exact (abs_nonpos_iff.mp ((R.coord (R.near h (R.rep_mem x)) i).trans_eq z)).trans
      (R.zero_v h i).symm
  rintro rfl
  change R.size (R.pi h L.e) = _
  rw [R.size_pi h (R.unit h zero_le_one), R.zero_t h, mul_zero]

open Classical in
theorem size_binary {x y : R.Class} (le : R.size x + R.size y ≤ 5) :
    (R.quotient h).mul x y ((R.quotient h).total x y) := by
  have hx := R.rep_mem x
  have hy := R.rep_mem y
  have nx := R.nn (R.near h hx)
  have ny := R.nn (R.near h hy)
  unfold size at le
  have ax : R.rep x ∈ R.inner (1 / 2) := ⟨hx.1, by linarith⟩
  have ay : R.rep y ∈ R.inner (1 / 2) := ⟨hy.1, by linarith⟩
  have m := total_mul h hx.1.1 hy.1.1 (by decide)
  have b := R.combine h (c := 1) (show R.rep x ∈ R.inner (R.t (R.rep x)) from ⟨hx.1, le_rfl⟩)
    (show R.rep y ∈ R.inner (R.t (R.rep y)) from ⟨hy.1, le_rfl⟩) m
    (by nlinarith [ax.2, ay.2]) (by norm_num)
  have r := R.descend h hx hy b m
  rw [R.pi_rep, R.pi_rep] at r
  rw [(R.quotient h).total_eq r]
  exact r

open Classical in
/-- The initial chart data inherited from the regular quotient. -/
def initial : Initial (R.quotient h) where
  finite := R.class_finite h
  cancel := R.quotient_cancel h
  I := R.I
  v := fun x i => 10 * x.val i
  d := R.size
  nn := R.size_nn h
  zero := R.size_zero h
  inv := by
    intro x
    change R.size (R.pi h (L.inv (R.rep x))) = _
    rw [R.size_pi h (R.inverse h (R.rep_mem _)), R.sym (R.near h (R.rep_mem _))]
    rfl
  coord := by
    intro x i
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), ← R.rep_vec x]
    exact mul_le_mul_of_nonneg_left (R.coord (R.near h (R.rep_mem x)) i) (by norm_num)
  sup := by
    intro x c hc b
    change 10 * R.t (R.rep x) ≤ c
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    apply R.sup (by positivity)
    intro i
    rw [R.rep_vec, le_div_iff₀ (by norm_num : (0 : ℝ) < 10), mul_comm]
    simpa [abs_mul] using b i
  binary := R.size_binary h
  error := by
    intro x y z m i
    obtain ⟨a, ha, ea, p⟩ := R.lift_rep h m
    have e := R.error (R.four (R.rep_mem x)) (R.four (R.rep_mem y)) p i
    rw [← ea, R.pi_val h ha, ← R.rep_vec x, ← R.rep_vec y, ← mul_sub, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have nx := R.nn (R.near h (R.rep_mem x))
    have ny := R.nn (R.near h (R.rep_mem y))
    unfold size
    linarith only [e, mul_nonneg nx ny]

open Classical in
/-- The chart built from the initial linear tests for the local quotient. -/
def chart : Chart (R.quotient h) := (R.initial h).chart

end Paths.Regular
end BGT.Local
