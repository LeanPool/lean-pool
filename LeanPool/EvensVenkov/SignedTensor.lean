/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! # Koszul signs and signed tensor powers -/

@[expose] public section

/- Koszul signs for permuting tensor factors -/

namespace OMA.EV

open Finset

section Signs

/-- The sign character of `ZMod 2`. -/
def sg (k : Type*) [CommRing k] (a : ZMod 2) : k := if a = 0 then 1 else -1

variable {k : Type*} [CommRing k]

@[simp] theorem sg_zero : sg k 0 = 1 := ite_eq_left rfl

theorem sg_one : sg k 1 = -1 := ite_eq_right (by decide)

theorem sg_add (a b : ZMod 2) : sg k (a + b) = sg k a * sg k b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sg, h2]

theorem sg_mul_self (a : ZMod 2) : sg k a * sg k a = 1 := by
  rw [← sg_add, CharTwo.add_self_eq_zero, sg_zero]

theorem sg_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sg k (∑ i ∈ s, f i) = ∏ i ∈ s, sg k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sg_add, ih]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Parity of the factors standing before position `j`. -/
def bef (j : ι) (o : ι → ZMod 2) : ZMod 2 := ∑ i, if i < j then o i else 0

/-- Parity of the number of inverted pairs of odd factors. -/
def kinv (σ : Equiv.Perm ι) (o : ι → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then o i * o j else 0

theorem kinv_one (o : ι → ZMod 2) : kinv 1 o = 0 := by
  unfold kinv
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [ite_eq_right]
  rintro ⟨h₁, h₂⟩
  exact lt_asymm h₁ h₂

theorem kinv_zero (σ : Equiv.Perm ι) : kinv σ (0 : ι → ZMod 2) = 0 := by
  unfold kinv
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  simp

/-- Only pairs of distinct odd factors contribute. -/
theorem kinv_eq_zero_of_subsingleton (σ : Equiv.Perm ι) (o : ι → ZMod 2)
    (h : ∀ i j, o i ≠ 0 → o j ≠ 0 → i = j) : kinv σ o = 0 := by
  unfold kinv
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · by_contra hne
    have hi : o i ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    have hj : o j ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    exact hij.1.ne (h i j hi hj)
  · rfl

theorem kinv_comp (σ τ : Equiv.Perm ι) (o : ι → ZMod 2) :
    kinv σ (o ∘ τ.symm) =
      ∑ i, ∑ j, if τ i < τ j ∧ σ (τ j) < σ (τ i) then o i * o j else 0 := by
  unfold kinv
  rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp τ]
  simp

/-- The cocycle identity for the Koszul sign. -/
theorem kinv_mul (σ τ : Equiv.Perm ι) (o : ι → ZMod 2) :
    kinv (σ * τ) o = kinv τ o + kinv σ (o ∘ τ.symm) := by
  have h3 : (∑ i, ∑ j, if τ i < τ j ∧ σ (τ j) < σ (τ i) then o i * o j else 0 : ZMod 2) =
      (∑ i, ∑ j, if i < j ∧ τ i < τ j ∧ σ (τ j) < σ (τ i) then o i * o j else 0) +
      (∑ i, ∑ j, if i < j ∧ τ j < τ i ∧ σ (τ i) < σ (τ j) then o i * o j else 0) := by
    rw [sum_comm (f := fun i j =>
      if i < j ∧ τ j < τ i ∧ σ (τ i) < σ (τ j) then o i * o j else 0), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h
      simp
    · simp [h, not_lt.mpr h.le, mul_comm]
  rw [kinv_comp, h3]
  unfold kinv
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have hτ : τ i ≠ τ j := fun h => hij.ne (τ.injective h)
    have hσ : σ (τ i) ≠ σ (τ j) := fun h => hτ (σ.injective h)
    rcases lt_or_gt_of_ne hτ with h1 | h1 <;> rcases lt_or_gt_of_ne hσ with h2 | h2 <;>
      simp [hij, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, Equiv.Perm.mul_apply,
        CharTwo.add_self_eq_zero]
  · simp [hij]

theorem bef_comp (σ : Equiv.Perm ι) (l : ι) (o : ι → ZMod 2) :
    bef (σ l) (o ∘ σ.symm) = ∑ i, if σ i < σ l then o i else 0 := by
  unfold bef
  rw [← Equiv.sum_comp σ]
  simp

/-- Changing the parity of one factor changes the sign by the factors it has to cross. -/
theorem kinv_update (σ : Equiv.Perm ι) (o : ι → ZMod 2) (l : ι) :
    kinv σ (Function.update o l (o l + 1)) = kinv σ o + bef l o + bef (σ l) (o ∘ σ.symm) := by
  have hu (i : ι) : Function.update o l (o l + 1) i = o i + if i = l then 1 else 0 := by
    by_cases h : i = l
    · subst h
      simp
    · simp [h]
  have key (i j : ι) : (if i < j ∧ σ j < σ i then
        (o i + if i = l then 1 else 0) * (o j + if j = l then 1 else 0) else 0 : ZMod 2) =
      (if i < j ∧ σ j < σ i then o i * o j else 0) +
        (if i = l then (if l < j ∧ σ j < σ l then o j else 0) else 0) +
        (if j = l then (if i < l ∧ σ l < σ i then o i else 0) else 0) := by
    by_cases hi : i = l <;> by_cases hj : j = l
    · subst hi
      subst hj
      simp
    · subst hi
      by_cases h : i < j ∧ σ j < σ i
      · simp [h, hj, add_mul]
      · simp [h, hj]
    · subst hj
      by_cases h : i < j ∧ σ j < σ i
      · simp [h, hi, mul_add]
      · simp [h, hi]
    · simp [hi, hj]
  unfold kinv
  simp_rw [hu, key, sum_add_distrib]
  have e1 : (∑ i, ∑ j, if i = l then (if l < j ∧ σ j < σ l then o j else 0) else 0 : ZMod 2) =
      ∑ j, if l < j ∧ σ j < σ l then o j else 0 := by
    rw [sum_eq_single l]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (mem_univ l) h
  have e2 : (∑ i, ∑ j, if j = l then (if i < l ∧ σ l < σ i then o i else 0) else 0 : ZMod 2) =
      ∑ i, if i < l ∧ σ l < σ i then o i else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single l]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (mem_univ l) h
  rw [e1, e2, bef_comp, add_assoc, add_assoc]
  congr 1
  unfold bef
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i l with h | h | h
  · have hσ : σ i ≠ σ l := fun e => h.ne (σ.injective e)
    rcases lt_or_gt_of_ne hσ with h2 | h2 <;>
      simp [h, h2, not_lt.mpr h.le, not_lt.mpr h2.le, CharTwo.add_self_eq_zero]
  · subst h
    simp
  · have hσ : σ i ≠ σ l := fun e => h.ne' (σ.injective e)
    rcases lt_or_gt_of_ne hσ with h2 | h2 <;>
      simp [h, h2, not_lt.mpr h.le, not_lt.mpr h2.le]

end Signs

end OMA.EV

/- Signed tensor powers of a contractible differential module -/

namespace OMA.EV

open Function Finset

theorem sum_zmod_two {A : Type*} [AddCommMonoid A] (f : ZMod 2 → A) : ∑ a, f a = f 0 + f 1 := by
  have h : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, sum_pair (by decide)]

/-- The tensor power of a module over an index type. -/
abbrev TP (k : Type*) [CommRing k] (ι : Type*) (M : Type*) [AddCommGroup M] [Module k M] :=
  PiTensorProduct k fun _ : ι => M

/-- A module with a group action, a differential and a contraction onto a line. The contraction
is not required to be equivariant. -/
structure CTarget (k : Type*) [CommRing k] (Γ : Type*) [Monoid Γ] (T : Type*) [AddCommGroup T]
    [Module k T] where
  /-- The action of the group on the target module. -/
  ρ : Γ →* Module.End k T
  /-- The differential of the target complex. -/
  D : Module.End k T
  /-- A linear contracting homotopy for the target differential. -/
  s : Module.End k T
  /-- The scalar-valued augmentation of the target complex. -/
  ε : T →ₗ[k] k
  /-- The chosen lift of one along the target augmentation. -/
  e : T
  D_ρ : ∀ g, D * ρ g = ρ g * D
  ε_ρ : ∀ g, ε ∘ₗ ρ g = ε
  htpy : D * s + s * D = 1 - LinearMap.smulRight ε e
  ε_e : ε e = 1
  ε_s : ε ∘ₗ s = 0
  D_e : D e = 0
  ε_D : ε ∘ₗ D = 0

/-- A `ZMod 2`-graded module with an odd differential, an augmentation and a contracting
homotopy. -/
structure ParCx (k : Type*) [CommRing k] (M : Type*) [AddCommGroup M] [Module k M] where
  /-- The projections onto the two parity components. -/
  P : ZMod 2 → Module.End k M
  /-- The differential, which exchanges parity. -/
  d : Module.End k M
  /-- The contracting homotopy, which also exchanges parity. -/
  s : Module.End k M
  /-- The augmentation onto the scalar ring. -/
  ε : M →ₗ[k] k
  /-- The even element lifting one along the augmentation. -/
  e : M
  P_add : P 0 + P 1 = 1
  P_P : ∀ a b, P a * P b = if a = b then P a else 0
  d_P : ∀ a, d * P a = P (a + 1) * d
  s_P : ∀ a, s * P a = P (a + 1) * s
  ε_P : ε ∘ₗ P 1 = 0
  P_e : P 0 e = e
  d_e : d e = 0
  ε_e : ε e = 1
  ε_d : ε ∘ₗ d = 0
  ε_s : ε ∘ₗ s = 0
  htpy : d * s + s * d = 1 - LinearMap.smulRight ε e

namespace ParCx

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] (C : ParCx k M)

/-- The sign involution. -/
def κ : Module.End k M := C.P 0 - C.P 1

/-- The projection onto the base point. -/
def ηε : Module.End k M := LinearMap.smulRight C.ε C.e

theorem ηε_apply (x : M) : C.ηε x = C.ε x • C.e := rfl

theorem ε_P0 : C.ε ∘ₗ C.P 0 = C.ε := by
  have h : C.ε ∘ₗ (C.P 0 + C.P 1) = C.ε := by
    rw [C.P_add]
    rfl
  rw [LinearMap.comp_add, C.ε_P, add_zero] at h
  exact h

theorem κ_P (a : ZMod 2) : C.κ * C.P a = sg k a • C.P a := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl
  · rw [κ, sub_mul, C.P_P, C.P_P, ite_eq_left rfl, ite_eq_right
    (by decide), sub_zero, sg_zero, one_smul]
  · rw [κ, sub_mul, C.P_P, C.P_P, ite_eq_right
    (by decide), ite_eq_left rfl, zero_sub, sg_one, neg_smul,
      one_smul]

theorem κ_apply {a : ZMod 2} {x : M} (h : C.P a x = x) : C.κ x = sg k a • x := by
  have := congrArg (fun f : Module.End k M => f x) (C.κ_P a)
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, h] at this
  exact this

theorem ε_κ : C.ε ∘ₗ C.κ = C.ε := by
  rw [κ, LinearMap.comp_sub, C.ε_P0, C.ε_P, sub_zero]

theorem P1_e : C.P 1 C.e = 0 := by
  rw [← C.P_e]
  change (C.P 1 * C.P 0) C.e = 0
  rw [C.P_P, ite_eq_right (by decide)]
  rfl

theorem κ_e : C.κ C.e = C.e := by
  rw [κ, LinearMap.sub_apply, C.P_e, C.P1_e, sub_zero]

theorem d_κ : C.d * C.κ = -(C.κ * C.d) := by
  have h0 := C.d_P 0
  have h1 := C.d_P 1
  rw [zero_add] at h0
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h1
  rw [κ, mul_sub, sub_mul, h0, h1, neg_sub]

theorem s_κ : C.s * C.κ = -(C.κ * C.s) := by
  have h0 := C.s_P 0
  have h1 := C.s_P 1
  rw [zero_add] at h0
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h1
  rw [κ, mul_sub, sub_mul, h0, h1, neg_sub]

theorem κ_ηε : C.κ * C.ηε = C.ηε := by
  ext x
  rw [mul_apply_eq_comp, ηε_apply, map_smul, C.κ_e]

theorem ηε_κ : C.ηε * C.κ = C.ηε := by
  ext x
  rw [mul_apply_eq_comp, ηε_apply, ηε_apply]
  congr 1
  exact congrArg (fun f : M →ₗ[k] k => f x) C.ε_κ

theorem d_ηε : C.d * C.ηε = 0 := by
  ext x
  rw [mul_apply_eq_comp, ηε_apply, map_smul, C.d_e, smul_zero]
  rfl

theorem ηε_d : C.ηε * C.d = 0 := by
  ext x
  rw [mul_apply_eq_comp, ηε_apply]
  have : C.ε (C.d x) = 0 := congrArg (fun f : M →ₗ[k] k => f x) C.ε_d
  rw [this, zero_smul]
  rfl

theorem ε_ηε : C.ε ∘ₗ C.ηε = C.ε := by
  ext x
  rw [LinearMap.comp_apply, ηε_apply, map_smul, C.ε_e, smul_eq_mul, mul_one]

theorem htpy' : C.d * C.s + C.s * C.d = 1 - C.ηε := C.htpy

section Tensor

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A family of homogeneous vectors with the given parities. -/
def IsHom (o : ι → ZMod 2) (x : ι → M) : Prop := ∀ i, C.P (o i) (x i) = x i

/-- The projection onto the tensors of a given parity pattern. -/
def proj (o : ι → ZMod 2) : Module.End k (TP k ι M) := PiTensorProduct.map fun i => C.P (o i)

omit [Fintype ι] [LinearOrder ι] in
theorem tmap_zero (F : ι → Module.End k M) (i : ι) (h : F i = 0) :
    PiTensorProduct.map F = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  exact (PiTensorProduct.tprod k).map_coord_zero i (by rw [h]; rfl)

theorem sum_proj : ∑ o : ι → ZMod 2, C.proj (ι := ι) o = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, proj,
    PiTensorProduct.map_tprod,
    one_apply_eq_self]
  rw [← MultilinearMap.map_sum (PiTensorProduct.tprod k) (fun (i : ι) (a : ZMod 2) => C.P a (x i))]
  congr 1
  funext i
  rw [sum_zmod_two, ← LinearMap.add_apply, C.P_add]
  rfl

omit [Fintype ι] in
theorem ext_hom [Finite ι] {N : Type*} [AddCommGroup N] [Module k N] (A B : (TP k ι M) →ₗ[k] N)
    (h : ∀ o x, C.IsHom o x → A (PiTensorProduct.tprod k x) = B
      (PiTensorProduct.tprod k x)) : A = B := by
  let _ := Fintype.ofFinite ι
  have key : ∀ o : ι → ZMod 2, A ∘ₗ C.proj o = B ∘ₗ C.proj o := by
    intro o
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, proj,
      PiTensorProduct.map_tprod]
    apply h o
    intro i
    change (C.P (o i) * C.P (o i)) (x i) = _
    rw [C.P_P, ite_eq_left rfl]
  refine LinearMap.ext fun v => ?_
  have hv : v = ∑ o : ι → ZMod 2, C.proj o v := by
    rw [← LinearMap.sum_apply, C.sum_proj]
    rfl
  rw [hv, map_sum, map_sum]
  exact sum_congr rfl fun o _ => congrArg (fun f : (TP k ι M) →ₗ[k] N => f v) (key o)

omit [LinearOrder ι] in
theorem proj_tprod {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) (o' : ι → ZMod 2) :
    C.proj o' (PiTensorProduct.tprod k x) = if o' = o then PiTensorProduct.tprod k x else 0 := by
  rw [proj, PiTensorProduct.map_tprod]
  split_ifs with h
  · subst h
    exact congrArg _ (funext hx)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply (PiTensorProduct.tprod k).map_coord_zero i
    rw [← hx i]
    change (C.P (o' i) * C.P (o i)) (x i) = 0
    rw [C.P_P, ite_eq_right hi]
    rfl

/-- Multiply each parity pattern by a sign. -/
def signOp (φ : (ι → ZMod 2) → ZMod 2) : Module.End k (TP k ι M) :=
  ∑ o, sg k (φ o) • C.proj o

theorem signOp_tprod (φ : (ι → ZMod 2) → ZMod 2) {o : ι → ZMod 2} {x : ι → M}
    (hx : C.IsHom o x) : C.signOp φ (PiTensorProduct.tprod k x) = sg k
      (φ o) • PiTensorProduct.tprod k x := by
  rw [signOp, LinearMap.sum_apply, sum_eq_single o]
  · rw [LinearMap.smul_apply, C.proj_tprod hx, ite_eq_left rfl]
  · intro o' _ ho'
    rw [LinearMap.smul_apply, C.proj_tprod hx, ite_eq_right ho', smul_zero]
  · intro h
    exact absurd (mem_univ o) h

omit [Fintype ι] in
theorem isHom_update {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) (A : Module.End k M)
    (c : ZMod 2) (hA : ∀ a, A * C.P a = C.P (a + c) * A) (l : ι) :
    C.IsHom (update o l (o l + c)) (update x l (A (x l))) := by
  intro i
  by_cases hi : i = l
  · subst hi
    rw [update_self, update_self]
    change (C.P (o i + c) * A) (x i) = _
    rw [← hA, mul_apply_eq_comp, hx i]
  · rw [update_of_ne hi, update_of_ne hi]
    exact hx i

omit [Fintype ι] [LinearOrder ι] in
theorem isHom_comp {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) (σ : Equiv.Perm ι) :
    C.IsHom (o ∘ σ.symm) (x ∘ σ.symm) := fun i => hx (σ.symm i)

/-- The factors of the `l`-th summand of the differential. -/
def famD (l : ι) : ι → Module.End k M := update (fun i => if i < l then C.κ else 1) l C.d

/-- The differential of the tensor power. -/
def D : Module.End k (TP k ι M) := ∑ l, PiTensorProduct.map (C.famD l)

theorem D_tprod {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) :
    C.D (PiTensorProduct.tprod k x) = ∑ l, sg k (bef l o) • PiTensorProduct.tprod k (update x l
      (C.d (x l))) := by
  rw [D, LinearMap.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [PiTensorProduct.map_tprod]
  have h : (fun i => C.famD l i (x i)) =
      fun i => (if i < l then sg k (o i) else 1) • update x l (C.d (x l)) i := by
    funext i
    by_cases hi : i = l
    · subst hi
      simp [famD]
    · rw [famD, update_of_ne hi, update_of_ne hi]
      split_ifs with h
      · exact C.κ_apply (hx i)
      · rw [one_smul]
        rfl
  rw [h, MultilinearMap.map_smul_univ]
  congr 1
  rw [bef, sg_sum]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The signed permutation of the tensor factors. -/
def perm (σ : Equiv.Perm ι) : Module.End k (TP k ι M) :=
  (PiTensorProduct.reindex k (fun _ : ι => M) σ).toLinearMap ∘ₗ C.signOp (kinv σ)

theorem perm_tprod (σ : Equiv.Perm ι) {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) :
    C.perm σ (PiTensorProduct.tprod k x) = sg k (kinv σ o) • PiTensorProduct.tprod k
      (x ∘ σ.symm) := by
  rw [perm, LinearMap.comp_apply, C.signOp_tprod _ hx, map_smul]
  congr 1
  exact PiTensorProduct.reindex_tprod σ x

theorem perm_one : C.perm (1 : Equiv.Perm ι) = 1 := by
  apply C.ext_hom
  intro o x hx
  rw [C.perm_tprod _ hx, kinv_one, sg_zero, one_smul]
  rfl

theorem perm_mul (σ τ : Equiv.Perm ι) : C.perm (σ * τ) = C.perm σ * C.perm τ := by
  apply C.ext_hom
  intro o x hx
  rw [mul_apply_eq_comp, C.perm_tprod _ hx, C.perm_tprod _ hx, map_smul,
    C.perm_tprod _ (C.isHom_comp hx τ), smul_smul, kinv_mul, sg_add]
  rfl

theorem perm_D (σ : Equiv.Perm ι) : C.perm σ * C.D = C.D * C.perm σ := by
  apply C.ext_hom
  intro o x hx
  rw [mul_apply_eq_comp, mul_apply_eq_comp, C.D_tprod hx, C.perm_tprod σ hx, map_sum,
    map_smul, C.D_tprod (C.isHom_comp hx σ), smul_sum,
    ← Equiv.sum_comp σ (fun l' => sg k (kinv σ o) • sg k (bef l' (o ∘ σ.symm)) •
      PiTensorProduct.tprod k (update (x ∘ σ.symm) l' (C.d ((x ∘ σ.symm) l'))))]
  refine sum_congr rfl fun l _ => ?_
  have hd : ∀ a, C.d * C.P a = C.P (a + 1) * C.d := C.d_P
  rw [map_smul, C.perm_tprod σ (C.isHom_update hx C.d 1 hd l), smul_smul, smul_smul, kinv_update,
    sg_add, sg_add]
  have hu : update (x ∘ σ.symm) (σ l) (C.d ((x ∘ σ.symm) (σ l))) =
      update x l (C.d (x l)) ∘ σ.symm := by
    rw [update_comp_equiv, Equiv.symm_symm, comp_apply, Equiv.symm_apply_apply]
  rw [hu]
  congr 1
  have h1 := sg_mul_self (k := k) (bef l o)
  linear_combination (sg k (kinv σ o) * sg k (bef (σ l) (o ∘ σ.symm))) * h1

/-- Apply the same endomorphism to every factor. -/
def dg (A : Module.End k M) : Module.End k (TP k ι M) := PiTensorProduct.map fun _ => A

omit [Fintype ι] [LinearOrder ι] in
theorem dg_one : dg (ι := ι) (1 : Module.End k M) = 1 := PiTensorProduct.map_one

omit [Fintype ι] [LinearOrder ι] in
theorem dg_mul (A B : Module.End k M) : dg (ι := ι) (A * B) = dg A * dg B :=
  PiTensorProduct.map_mul _ _

theorem κ_comm (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A) : A * C.κ = C.κ * A := by
  rw [κ, mul_sub, sub_mul, hA, hA]

theorem perm_dg (σ : Equiv.Perm ι) (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A) :
    C.perm σ * dg A = dg A * C.perm σ := by
  apply C.ext_hom
  intro o x hx
  have hx' : C.IsHom o fun i => A (x i) := by
    intro i
    change (C.P (o i) * A) (x i) = _
    rw [← hA, mul_apply_eq_comp, hx i]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, dg, PiTensorProduct.map_tprod, C.perm_tprod σ hx',
    C.perm_tprod σ hx, map_smul, PiTensorProduct.map_tprod]
  rfl

theorem dg_D (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A)
    (hd : A * C.d = C.d * A) : dg A * C.D (ι := ι) = C.D * dg A := by
  rw [D, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [dg, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext i
  by_cases hi : i = l
  · subst hi
    simp only [famD, update_self]
    exact hd
  · simp only [famD, update_of_ne hi]
    split_ifs
    · exact C.κ_comm A hA
    · rw [mul_one, one_mul]

section Action

variable {Γ : Type*} [Group Γ] (π : Γ →* Equiv.Perm ι) (ρ : Γ →* Module.End k M)
  (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g)

/-- The action on the tensor power: permute the factors with the Koszul sign and act on each
of them. -/
def act (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g) : Γ →* Module.End k (TP k ι M) where
  toFun g := C.perm (π g) * dg (ρ g)
  map_one' := by rw [map_one, map_one, C.perm_one, dg_one, one_mul]
  map_mul' g h := by
    rw [map_mul, map_mul, C.perm_mul, dg_mul, mul_assoc, ← mul_assoc (C.perm (π h)),
      C.perm_dg (π h) (ρ g) (hP g), mul_assoc, mul_assoc]

theorem act_apply (g : Γ) : C.act π ρ hP g = C.perm (π g) * dg (ρ g) := rfl

theorem D_act (hd : ∀ g, ρ g * C.d = C.d * ρ g) (g : Γ) :
    C.D * C.act π ρ hP g = C.act π ρ hP g * C.D := by
  rw [act_apply, ← mul_assoc, ← C.perm_D, mul_assoc, mul_assoc, C.dg_D (ρ g) (hP g) (hd g)]

end Action

end Tensor

end ParCx

end OMA.EV
