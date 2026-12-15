/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchCoordinates

/-! From the constant-power project, CyclicLayer.lean. -/

@[expose] public noncomputable section
namespace BGT.Local.Paths.Regular
variable {G : Type} {L : Local G} {A : Finset G} {K : Local.Budget} {R : Regular L A K}
  {a b c t δ B : ℝ} {x y z : G} {P T : Set G} {i j : ℤ}

open Classical in
/-- The intersection of the inner ball at radius `a` and the carrier of the layer. -/
def part (R : Regular L A K) (P : Set G) (a : ℝ) := R.inner a ∩ P

open Classical in
theorem widen (le : a ≤ b) (hx : x ∈ R.part P a) : x ∈ R.part P b :=
  ⟨R.mono le hx.1, hx.2⟩

open Classical in
theorem twice (h : L.Covered K A) (hx : x ∈ R.inner a) (hy : y ∈ R.inner b)
    (cost : 2 * (a + b) ≤ c) (small : c ≤ 1) : L.total x y ∈ R.inner c := by
  have na := (R.nn (R.near h hx)).trans hx.2
  have nb := (R.nn (R.near h hy)).trans hy.2
  exact R.combine h hx hy (total_mul h hx.1.1 hy.1.1 (by decide)) (by nlinarith) (by linarith)

open Classical in
/-- Preservation of the identity and of local products that stay within the given set. -/
def Respects (L : Local G) (S : Set G) {H : Type} [Group H] (f : G → H) :=
  f L.e = 1 ∧ ∀ {x y}, x ∈ S → y ∈ S → L.total x y ∈ S → f (L.total x y) = f x * f y

open Classical in
/-- Injective local model with a determining set and a quantitative extension property. -/
structure Develops (R : Regular L A K) (P : Set G) (δ a b : ℝ)
    {H : Type} [Group H] (f : G → H) : Prop where
  inj : Set.InjOn f (R.part P a)
  hom : Respects L (R.part P a) f
  torsion : ∀ z : H, IsOfFinOrder z → ∃ x ∈ R.inner 0, x ∈ P ∧ f x = z
  unique : ∀ {J : Type} [Group J] (v w : H →* J),
    (∀ x ∈ R.part P δ, v (f x) = w (f x)) → v = w
  extend : ∀ {J : Type} [Group J] {t : ℝ}, b * δ ≤ t → t ≤ a →
    ∀ v : G → J, Respects L (R.part P t) v → ∃ w : H →* J,
      ∀ x ∈ R.part P (t / b), w (f x) = v x

open Classical in
/-- The existence of a group-valued model on the prescribed neighbourhood with controlled radii. -/
def ModelAt (R : Regular L A K) (P : Set G) (δ a b : ℝ) :=
  ∃ (H : Type) (_ : Group H) (f : G → H), R.Develops P δ a b f

open Classical in
/-- The data for splitting off a cyclic direction from a regular local model. -/
structure Layer (R : Regular L A K) (P T : Set G) (δ c B : ℝ) where
  h : L.Covered K A
  /-- The integer coordinate along the cyclic direction. -/
  χ : G → ℤ
  /-- The element whose powers give the cyclic direction. -/
  u : G
  /-- The cost of one copy of the cyclic generator. -/
  m : ℝ
  pos : 0 < m
  le : m ≤ δ
  room : 100 * δ ≤ c
  cap : c ≤ 1 / 100
  big : 1 ≤ B
  gen : u ∈ R.part P m
  cp : χ u = 1
  neg : L.inv u ∈ P
  unit : L.e ∈ P
  ker : ∀ {x}, x ∈ R.inner c → (x ∈ T ↔ x ∈ P ∧ χ x = 0)
  bound : ∀ {a x}, a ≤ c → x ∈ R.part P a → |(χ x : ℝ)| * m ≤ B * a
  add : ∀ {x y}, x ∈ R.part P c → y ∈ R.part P c → L.total x y ∈ R.inner c →
    L.total x y ∈ P ∧ χ (L.total x y) = χ x + χ y

namespace Layer
variable (D : R.Layer P T δ c B)
open Classical in
/-- The absolute exponent multiplied by the cost of the cyclic generator. -/
def cost (i : ℤ) := |(i : ℝ)| * D.m
open Classical in
/-- The local power of the cyclic generator at integer exponent `i`. -/
def p (i : ℤ) := L.zpower D.u i
open Classical in
/-- Local conjugation by the indicated power of the cyclic generator. -/
def act (i : ℤ) (x : G) := L.total (L.total (D.p i) x) (D.p (-i))
open Classical in
/-- The residual element after removing the cyclic coordinate. -/
def rest (x : G) := L.total x (D.p (-D.χ x))

include D
open Classical in
theorem positive : 0 < δ := D.pos.trans_le D.le
open Classical in
theorem cp0 : 0 ≤ c := by linarith [D.room, D.positive]
open Classical in
theorem mc : D.m ≤ c := by linarith [D.room, D.le, D.pos]
open Classical in
theorem nn (i) : 0 ≤ D.cost i := mul_nonneg (abs_nonneg _) D.pos.le
@[simp] theorem cost_neg (i) : D.cost (-i) = D.cost i := by simp [cost]
@[simp] theorem cost_one : D.cost 1 = D.m := by simp [cost]
@[simp] theorem cost_zero : D.cost 0 = 0 := by simp [cost]
@[simp] theorem p_zero : D.p 0 = L.e := rfl
@[simp] theorem p_one : D.p 1 = D.u := zpower_one _ _
@[simp] theorem p_neg_one : D.p (-1) = L.inv D.u :=
  L.total_eq (L.right _)

open Classical in
theorem e : L.e ∈ R.part P c := ⟨R.unit D.h D.cp0, D.unit⟩

open Classical in
theorem zero : D.χ L.e = 0 := by
  have v := L.total_eq (L.left L.e)
  have f := (D.add D.e D.e (v.symm ▸ D.e.1 : L.total L.e L.e ∈ R.inner c)).2
  rw [v] at f
  omega

open Classical in
theorem minus : D.χ (L.inv D.u) = -1 := by
  have v := L.total_eq (L.leftInv D.u)
  have f := (D.add ⟨R.inverse D.h (R.mono D.mc D.gen.1), D.neg⟩ (widen D.mc D.gen)
    (by rw [v]; exact D.e.1)).2
  rw [v, D.zero, D.cp] at f
  omega

open Classical in
theorem sum (i j) : D.cost (i + j) ≤ D.cost i + D.cost j := by
  simp only [cost, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le ..) D.pos.le

open Classical in
theorem induction {M : ℤ → Prop} (z : M 0)
    (step : ∀ s n : ℤ, (s = 1 ∨ s = -1) → D.cost (s + n) = D.m + D.cost n →
      D.p (s + n) = L.total (D.p s) (D.p n) → M n → M (s + n)) (i : ℤ) : M i := by
  induction i using Int.induction_on with
  | zero => exact z
  | succ n ih =>
    rw [add_comm]
    apply step 1 _ (.inl rfl) _ _ ih
    · simp [cost, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) + n), add_mul]
    rw [p_one, add_comm]
    exact zpower_nat_step _ _ _
  | pred n ih =>
    rw [show - (n : ℤ) - 1 = -1+ -(n : ℤ) by omega]
    apply step _ _ (.inr rfl) _ _ ih
    · rw [show - 1+ -(n : ℤ) = -(1 + (n : ℤ)) by omega, cost_neg, cost_neg]
      simp [cost, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) + n), add_mul]
    rw [p_neg_one, show - 1+ -(n : ℤ) = -(n : ℤ) - 1 by omega]
    exact zpower_neg_step _ _ _

open Classical in
theorem signed {s : ℤ} (hs : s = 1 ∨ s = -1) :
    D.p s ∈ R.part P D.m ∧ D.χ (D.p s) = s ∧ D.cost s = D.m := by
  rcases hs with rfl|rfl
  · rw [p_one, cost_one]; exact ⟨D.gen, D.cp, rfl⟩
  rw [p_neg_one, cost_neg, cost_one]
  exact ⟨⟨R.inverse D.h D.gen.1, D.neg⟩, D.minus, rfl⟩

open Classical in
theorem power_small (hi : 2 * D.cost i ≤ c) : D.p i ∈ R.inner (2 * D.cost i) := by
  have f : ∀ x ∈ L.block D.u i, x ∈ R.inner D.m := by
    intro x hx
    rw [block, List.mem_replicate] at hx
    rw [hx.2]
    split
    · exact D.gen.1
    exact R.inverse D.h D.gen.1
  have l : ((L.block D.u i).length : ℝ) * D.m = D.cost i := by
    simp [block, cost]
  exact (l ▸ R.fold D.h D.pos.le _ f (by rw [l]; linarith [D.cap]) :
    L.val (L.block D.u i) ∈ R.inner (2 * D.cost i))

open Classical in
theorem power_data (hi : 2 * D.cost i ≤ c) : D.p i ∈ R.part P c ∧ D.χ (D.p i) = i := by
  induction i using D.induction with
  | z => exact ⟨D.e, D.zero⟩
  | step s n sign eq p ih =>
    obtain ⟨a, b, _⟩ := D.signed sign
    obtain ⟨q, r⟩ := ih (by linarith [D.pos])
    have m := R.mono hi (D.power_small hi)
    rw [p] at m ⊢
    obtain ⟨l, w⟩ := D.add (widen D.mc a) q m
    exact ⟨⟨m, l⟩, by rw [w, b, r]⟩

end Layer
end BGT.Local.Paths.Regular
