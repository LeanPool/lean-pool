/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-!
# The number of coordinate positions in an affine plane

The statement uses agreement at three positions to describe an affine span of
dimension at most two. The bound counts positions with multiplicity.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.PairEnergy.Six
open Finset Module

noncomputable section

variable {C : Code}

/-- Update an integer pair using a character value. -/
private def step (s : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + s * p.2, p.2 - s * p.1)

open scoped Classical in
/-- Rotation of an integer pair by the indicated number of quarter turns. -/
private def rot (n : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if n % 4 = 0 then p else if n % 4 = 1 then (-p.2, p.1)
  else if n % 4 = 2 then (-p.1, -p.2) else (p.2, -p.1)

/-- The reference sequence obtained by passing the positive sign at each step. -/
private def std : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => step 1 (std n)

private theorem rotation (n : ℕ) (p : ℤ × ℤ) :
    step 1 (rot n p) = rot n (step 1 p) ∧
    step (-1) (rot n p) = rot (n + 1) (step 1 p) := by
  have a : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases a with h | h | h | h <;> constructor <;> apply Prod.ext <;>
    simp [rot, step, Nat.add_mod n 1 4, h] <;> ring

/-- The integer pair obtained by using the character values along a list. -/
private def val (b : Label C) : List C → ℤ × ℤ
  | [] => (1, 1)
  | x :: l => step (sign (b x)) (val b l)

open scoped Classical in
/-- Number of entries on which the functional is nonzero. -/
private def hits (b : Label C) : List C → ℕ
  | [] => 0
  | x :: l => if b x = 0 then hits b l else hits b l + 1

/-- Product of one plus the character value over the entries of the list. -/
private def major (b : Label C) : List C → ℤ
  | [] => 1
  | x :: l => major b l + sign (b x) * major b l

open scoped Classical in
private theorem compute (b : Label C) (l : List C) :
    val b l = rot (hits b l) (std l.length) ∧
    major b l = if hits b l = 0 then (2 : ℤ) ^ l.length else 0 := by
  induction l with
  | nil => simp [val, major, hits, rot, std]
  | cons x l ih =>
    simp only [val, major, hits, ih.1, ih.2, List.length_cons, std]
    by_cases h : b x = 0
    · simp only [sign, h, ite_true, (rotation _ _).1, pow_succ]
      split <;> norm_num
      ring
    · simp [sign, h, (rotation _ _).2]
      split <;> simp

variable [Fintype (Label C)]

open scoped Classical in
/-- Character coefficient of a function on the label group. -/
private def coeff (a : C) (f : Label C → ℤ) := ∑ b, sign (b a) * f b

private theorem plus (a x : C) (f g : Label C → ℤ) :
    coeff a (fun b => f b + sign (b x) * g b) = coeff a f + coeff (a + x) g := by
  unfold coeff
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [map_add, sign_add]
  ring

private theorem minus (a x : C) (f g : Label C → ℤ) :
    coeff a (fun b => f b - sign (b x) * g b) = coeff a f - coeff (a + x) g := by
  unfold coeff
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [map_add, sign_add]
  ring

open scoped Classical in
private theorem bounds (a : C) (l : List C) :
    let A := coeff a (fun b => (val b l).1)
    let B := coeff a (fun b => (val b l).2)
    let M := coeff a (fun b => major b l)
    2 * coeff a (fun _ => 1) - M ≤ A ∧ -M ≤ A ∧ A ≤ M ∧ -M ≤ B ∧ B ≤ M := by
  induction l generalizing a with
  | nil =>
    have h : 0 ≤ coeff a (fun _ => 1) := by
      let f : Label C →+ ZMod 2 := ⟨⟨fun b => b a, rfl⟩, fun _ _ => rfl⟩
      simp only [coeff, mul_one]
      change 0 ≤ ∑ b, sign (f b)
      rw [orthogonal]
      split <;> simp
    simp only [val, major]
    omega
  | cons x l ih =>
    have h := ih a
    have k := ih (a + x)
    simp only [val, step, major, plus, minus]
    omega

open scoped Classical in
private theorem forbidden (l : List C) (size : Fintype.card (Label C) = 64)
    (n : l.length = 13) (pos : ∀ b : Label C, b ≠ 0 → hits b l ≠ 0)
    (div : ∀ b : Label C, hits b l % 4 = 0) : False := by
  have e (b : Label C) : (val b l).1 = -128 := by
    rw [(compute b l).1, n]
    simp only [rot, div, ite_true]
    decide
  have m (b : Label C) : major b l = if b = 0 then 8192 else 0 := by
    rw [(compute b l).2, n]
    by_cases h : b = 0
    · subst b
      have z : hits (0 : Label C) l = 0 := by
        clear n pos div e
        induction l <;> simp_all [hits]
      rw [z]; norm_num
    · simp [h, pos b h]
  have h := (bounds (0 : C) l).1
  simp [coeff, e, m, sign, size] at h

omit [Fintype (Label C)] in
open scoped Classical in
private theorem realize (f : C → ℤ) (lo : ∀ x, 0 ≤ f x) (S : Finset C) :
    ∃ l : List C, (l.length : ℤ) = ∑ x ∈ S, f x ∧
      ∀ b : Label C, (l.length : ℤ) - 2 * hits b l = ∑ x ∈ S, sign (b x) * f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [hits]⟩
  | @insert a s ha ih =>
    obtain ⟨l, len, ev⟩ := ih
    have aux (n : ℕ) : ∃ t : List C, (t.length : ℤ) = n + ∑ x ∈ s, f x ∧
        ∀ b : Label C, (t.length : ℤ) - 2 * hits b t =
        sign (b a) * n + ∑ x ∈ s, sign (b x) * f x := by
      induction n with
      | zero => exact ⟨l, by simpa using len, by simpa using ev⟩
      | succ n i =>
        obtain ⟨u, d, e⟩ := i
        refine ⟨a :: u, by simp only [List.length_cons]; omega, ?_⟩
        intro b
        specialize e b
        by_cases h : b a = 0 <;> simp [hits, sign, h] at e ⊢ <;> omega
    simp only [sum_insert ha]
    simpa [Int.toNat_of_nonneg (lo a)] using aux (f a).toNat

open scoped Classical in
private theorem parse [Fintype C] (f : C → ℤ)
    (n : Fintype.card (Label C) = 64) (z : f 0 = 0)
    (lo : ∀ x, 0 ≤ f x) (hi : ∀ x, f x ≤ 2)
    (congr : ∀ b : Label C, ∃ m : ℤ, ∑ x, sign (b x) * f x = 5 - 8 * m) :
    7 < ∑ x, f x := by
  let F (b : Label C) := ∑ x, sign (b x) * f x
  have inv (a : C) : (∑ b, sign (b a) * F b) = 64 * f a := by
    simp only [F, mul_sum, ← mul_assoc, ← sign_add, ← map_add]
    rw [sum_comm]
    have inner (x : C) : (∑ b : Label C, sign (b (a + x)) * f x) =
        if x = a then 64 * f a else 0 := by
      let g : Label C →+ ZMod 2 := ⟨⟨fun b => b (a + x), rfl⟩, fun _ _ => rfl⟩
      have eq : (∀ b, g b = 0) ↔ x = a := by
        constructor
        · intro e
          apply Subtype.ext
          funext i
          exact (by decide : ∀ u v : ZMod 2, u + v = 0 → v = u) _ _ (e (col C i))
        · rintro rfl b
          change b (x + x) = 0
          rw [map_add]
          exact (by decide : ∀ u : ZMod 2, u + u = 0) _
      rw [← sum_mul]
      change (∑ b, sign (g b)) * _ = _
      simp only [orthogonal, eq, n]
      split <;> simp [*]
    simp_rw [inner]
    simp
  have mass : ∑ b, F b = 0 := by simpa [sign, z] using inv 0
  have square : ∑ b, F b ^ 2 = ∑ x, 64 * f x * f x := by
    have s (b : Label C) : F b ^ 2 = ∑ x, sign (b x) * F b * f x := by
      simp only [mul_right_comm (sign _) (F b), ← sum_mul]
      rw [sq]
    simp_rw [s]
    rw [sum_comm]
    simp_rw [← sum_mul, inv]
  have lb : ∑ b, (15 + 2 * F b) ≤ ∑ b, F b ^ 2 := by
    apply sum_le_sum
    intro b _
    obtain ⟨m, h⟩ := congr b
    change F b = _ at h
    have u : 0 ≤ m * (m - 1) := by
      rcases le_or_gt m 0 with l | l
      · exact mul_nonneg_of_nonpos_of_nonpos l (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith
  have ub : ∑ x, 64 * f x * f x ≤ ∑ x, 128 * f x := by
    apply sum_le_sum
    intro x _
    nlinarith [hi x, lo x]
  rw [sum_add_distrib, sum_const, card_univ, n, ← mul_sum, mass, square] at lb
  rw [← mul_sum] at ub
  norm_num at lb
  omega

end

end LeanPool.ColumnGeometry.PairEnergy.Six

namespace LeanPool.ColumnGeometry.PairEnergy.Six
open Finset Module

noncomputable section

variable (C : Code) [Fintype C] (a : Label C)

open scoped Classical in
/-- Multiplicity of a label among the coordinate positions. -/
private def freq (b : Label C) : ℤ :=
  ∑ i, if col C i = b then (1 : ℤ) else 0

open scoped Classical in
/-- Difference between the reference bound and the signed character sum. -/
private def loss (x : C) := 8 + (if x = 0 then (40 : ℤ) else 0) -
  sign (a x) * signedWeight x.val

open scoped Classical in
private theorem coef (size : Fintype.card C = 64) (b : Label C) :
    ∑ x : C, sign (b x) * loss C a x =
      (if b = 0 then 512 else 0) + 40 - 64 * freq C (a + b) := by
  have orth (l : Label C) : ∑ x, sign (l x) = if l = 0 then (64 : ℤ) else 0 := by
    have eq : (∀ x, l x = 0) ↔ l = 0 := ⟨fun h => AddMonoidHom.ext h, by rintro rfl; intro; rfl⟩
    simp only [orthogonal, eq, size]; norm_num
  have at0 : ∑ x : C, sign (b x) * (if x = 0 then (40 : ℤ) else 0) = 40 := by
    simp [mul_ite, sign]
  have sw : ∑ x : C, sign (b x) * (sign (a x) * signedWeight x.val) =
      64 * freq C (a + b) := by
    unfold signedWeight freq
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have l : col C i + (a + b) = 0 ↔ col C i = a + b := by
      constructor
      · intro h
        exact AddMonoidHom.ext fun x => (by decide : ∀ u v : ZMod 2, u + v = 0 → u = v)
          _ _ (DFunLike.congr_fun h x)
      · intro h
        rw [h]
        exact AddMonoidHom.ext fun x => (by decide : ∀ u : ZMod 2, u + u = 0) _
    rw [← show (if col C i = a + b then (1 : ℤ) else 0) * 64 =
        64 * (if col C i = a + b then (1 : ℤ) else 0) from mul_comm _ _]
    have q := orth (col C i + (a + b))
    rw [l] at q
    convert q using 1
    · apply sum_congr rfl
      intro x _
      change _ = sign (x.val i + (a x + b x))
      rw [sign_add, sign_add]; ring
    · split <;> norm_num
  unfold loss
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [at0, sw, ← sum_mul, orth]
  split <;> ring

open scoped Classical in
theorem sixfiber (size : Fintype.card C = 64) (hw : AllowedWeights C) :
    (univ.filter fun i => col C i = a).card ≤ 6 := by
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  let f (x : C) := loss C a x / 8
  have h (x : C) : 0 ≤ f x ∧ f x ≤ 2 ∧ loss C a x = 8 * f x := by
    unfold f loss
    rw [signed_eq]
    by_cases hx : x = 0
    · subst x; norm_num [weight, sign]
    rw [ite_eq_right hx]
    rcases hw x hx with j | j | j <;> rw [j] <;> unfold sign <;> split <;> norm_num
  have z : f 0 = 0 := by norm_num [f, loss, signed_eq, weight, sign]
  have bsz : Fintype.card (Label C) = 64 := by rw [PairEnergy.card, size]
  have trans (b : Label C) : (∑ x, sign (b x) * f x) =
      (if b = 0 then 64 else 0) + 5 - 8 * freq C (a + b) := by
    have q := coef C a size b
    simp_rw [fun x => (h x).2.2, mul_left_comm (sign _) (8 : ℤ), ← mul_sum] at q
    split_ifs at * <;> omega
  have lb := parse f bsz z (fun x => (h x).1) (fun x => (h x).2.1) (fun b => by
    rw [trans]; split
    · exact ⟨freq C (a + b) - 8, by ring⟩
    · exact ⟨freq C (a + b), by ring⟩)
  have eq : freq C a = (univ.filter fun i => col C i = a).card := by simp [freq]
  have total : ∑ x, f x = (64 : ℤ) + 5 - 8 * (univ.filter fun i => col C i = a).card := by
    simpa [sign, eq] using trans 0
  by_contra! high
  have mass : ∑ x, f x = 13 := by omega
  obtain ⟨l, len, ev⟩ := realize f (fun x => (h x).1) univ
  have hit (b : Label C) (hb : b ≠ 0) : (hits b l : ℤ) = 4 + 4 * freq C (a + b) := by
    have j := ev b
    rw [trans, ite_eq_right hb] at j
    omega
  apply forbidden l bsz (by omega)
  · intro b hb
    have r : 0 ≤ freq C (a + b) := sum_nonneg fun _ _ => by split <;> norm_num
    have := hit b hb
    omega
  · intro b
    by_cases hb : b = 0
    · subst b
      have j := ev 0
      simp [sign] at j
      omega
    have := hit b hb
    omega

end

end LeanPool.ColumnGeometry.PairEnergy.Six

namespace LeanPool.ColumnGeometry.PairEnergy.Six
open Finset Module

noncomputable section

variable (C : Code) (dim : finrank (ZMod 2) C = 8) (hw : AllowedWeights C)

include dim hw

open scoped Classical in
theorem spanTwo (a : Position) (f : Fin 2 → Position) (S : Finset Position)
    (h : ∀ x : C, (∀ i, x.val (f i) = x.val a) → ∀ j ∈ S, x.val j = x.val a) :
    S.card ≤ 6 := by
  let L : C →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun x i => x.val (f i) - x.val a
      map_add' := by intro x y; funext i; simp; abel
      map_smul' := by intro b x; funext i; simp [mul_sub] }
  have n : finrank (ZMod 2) (Fin 6 → ZMod 2) ≤ finrank (ZMod 2) (LinearMap.ker L) := by
    have e := L.finrank_range_add_finrank_ker
    have b := L.range.finrank_le
    simp at b ⊢
    omega
  let : Module.Free (ZMod 2) (LinearMap.ker L) :=
    Module.Free.of_divisionRing (ZMod 2) (LinearMap.ker L)
  obtain ⟨g, inj⟩ := finrank_le_iff_exists_linearMap.mp n
  let F := C.subtype.comp ((LinearMap.ker L).subtype.comp g)
  have inj' : Function.Injective F :=
    Subtype.val_injective.comp (Subtype.val_injective.comp inj)
  let D : Code := F.range
  let : Fintype D := Fintype.ofFinite D
  have sz : Fintype.card D = 64 := by
    have fd : finrank (ZMod 2) D = 6 := by
      change finrank (ZMod 2) F.range = 6
      rw [LinearMap.finrank_range_of_inj inj']
      simp
    rw [Module.card_eq_pow_finrank (K := ZMod 2), fd, ZMod.card]
    decide
  have pass (x : D) : ∃ y : C, x.val = y.val ∧ ∀ i, y.val (f i) = y.val a := by
    obtain ⟨w, e⟩ := x.property
    refine ⟨(g w).val, e.symm, fun i => sub_eq_zero.mp ?_⟩
    exact congrFun (show L (g w).val = 0 from (g w).property) i
  have hd : AllowedWeights D := by
    intro x ne
    obtain ⟨y, e, _⟩ := pass x
    rw [e]
    apply hw y
    rintro rfl
    exact ne (Subtype.ext e)
  apply le_trans _ (sixfiber D (col D a) sz hd)
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _, AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨y, e, l⟩ := pass x
  change x.val j = x.val a
  rw [e, h y l j hj]

open scoped Classical in
theorem planeSix (a b d : Position) (S : Finset Position)
    (cover : ∀ j ∈ S, col C j = col C a ∨ col C j = col C b ∨ col C j = col C d ∨
        col C j = col C a + col C b + col C d) : S.card ≤ 6 := by
  apply spanTwo C dim hw a ![b, d] S
  intro x hx j hj
  have y : x.val b = x.val a := hx 0
  have z : x.val d = x.val a := hx 1
  change col C j x = _
  rcases cover j hj with h | h | h | h <;> rw [h]
  · rfl
  · exact y
  · exact z
  · change x.val a + x.val b + x.val d = x.val a
    rw [y, z]
    exact (by decide : ∀ u : ZMod 2, u + u + u = u) _

end

end LeanPool.ColumnGeometry.PairEnergy.Six
