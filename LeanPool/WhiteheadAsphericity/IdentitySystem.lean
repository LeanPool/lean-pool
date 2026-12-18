/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.AlgebraImports

/-!
# Group equations with identity exponent matrix

This module defines the coefficient map and the assertion `target`.
The proof of `identity_target` is in `IdentitySystem.Main`.
-/

@[expose] public section

namespace IdentitySystem
noncomputable section

universe u v

/-- The free product of the coefficient group and the free group on the variables. -/
abbrev Word (G : Type u) [Group G] (m : Nat) :=
  Monoid.Coprod G (FreeGroup (Fin m))

variable {G : Type u} [Group G] {m : Nat}

/-- The exponent sum of the indicated variable in an equation word. -/
def exponent (w : Word G m) (j : Fin m) : Int :=
  Multiplicative.toAdd
    (FreeGroup.lift (fun k : Fin m =>
      Multiplicative.ofAdd (if k = j then (1 : Int) else 0))
      (Monoid.Coprod.snd w))

@[simp] theorem exponent_one (j : Fin m) :
    exponent (1 : Word G m) j = 0 := by
  simp [exponent]

@[simp] theorem exponent_mul (x y : Word G m) (j : Fin m) :
    exponent (x * y) j = exponent x j + exponent y j := by
  simp [exponent]

@[simp] theorem exponent_inv (x : Word G m) (j : Fin m) :
    exponent x⁻¹ j = -exponent x j := by
  simp [exponent]

@[simp] theorem exponent_coefficient (g : G) (j : Fin m) :
    exponent (Monoid.Coprod.inl g : Word G m) j = 0 := by
  simp [exponent]

@[simp] theorem exponent_generator (i j : Fin m) :
    exponent (Monoid.Coprod.inr (FreeGroup.of i) : Word G m) j =
      if i = j then 1 else 0 := by
  simp [exponent]

theorem exponent_conj (a x : Word G m) (j : Fin m) :
    exponent (a * x * a⁻¹) j = exponent x j := by
  simp only [exponent_mul, exponent_inv]
  omega

/-- The assertion of the identity-matrix theorem. -/
def target (w : Fin m -> Word G m) : Prop :=
  (forall i j : Fin m, exponent (w i) j = if i = j then 1 else 0) ->
  Function.Injective (fun g : G =>
    QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))
      (Monoid.Coprod.inl g))

/-- Map the original coefficients to the group presented by the system of equations. -/
def coefficientMap (w : Fin m -> Word G m) :
    G →* (Word G m ⧸ Subgroup.normalClosure (Set.range w)) :=
  (QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))).comp Monoid.Coprod.inl

/-- The kernel formulation of coefficient injectivity from the introduction
of *Nonsingular systems of equations over arbitrary groups*. -/
theorem injective_iff (w : Fin m -> Word G m) :
    Function.Injective (coefficientMap w) ↔
      ∀ g : G, Monoid.Coprod.inl g ∈ Subgroup.normalClosure (Set.range w) → g = 1 := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  constructor
  · intro h g hg
    apply h
    change QuotientGroup.mk _ = 1
    exact (QuotientGroup.eq_one_iff _).mpr hg
  · intro h g hg
    change g = 1
    apply h g
    change (QuotientGroup.mk (Monoid.Coprod.inl g) :
      Word G m ⧸ Subgroup.normalClosure (Set.range w)) = 1 at hg
    exact (QuotientGroup.eq_one_iff _).mp hg

/-- Unfolding the target leaves precisely the kernel condition. -/
theorem target_iff (w : Fin m → Word G m) :
    target w ↔
      ((∀ i j, exponent (w i) j = if i = j then 1 else 0) →
        ∀ g : G, Monoid.Coprod.inl g ∈ Subgroup.normalClosure (Set.range w) → g = 1) := by
  unfold target
  rw [← injective_iff]
  rfl

theorem target_empty (w : Fin 0 → Word G 0) : target w := by
  apply (target_iff w).mpr
  intro _ g hg
  have hn : Subgroup.normalClosure (Set.range w) ≤ ⊥ := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact Fin.elim0 i
  have h : (Monoid.Coprod.inl g : Word G 0) = 1 := hn hg
  simpa using congrArg (Monoid.Coprod.fst : Word G 0 →* G) h

/-- Count the disks with a specified row and orientation. -/
def diskCount {D : Type v} [Fintype D]
    (row : D → Fin m) (sign : D → Int) (i : Fin m) (s : Int) : Nat :=
  (Finset.univ.filter fun d => row d = i ∧ sign d = s).card

/-- Zero total exponent in each variable balances each row separately. -/
theorem disk_balance {D : Type v} [Fintype D]
    (w : Fin m → Word G m) (row : D → Fin m) (sign : D → Int)
    (hs : ∀ d, sign d = 1 ∨ sign d = -1)
    (hw : ∀ i j, exponent (w i) j = if i = j then 1 else 0)
    (hz : ∀ j, ∑ d, sign d * exponent (w (row d)) j = 0)
    (i : Fin m) :
    diskCount row sign i 1 = diskCount row sign i (-1) := by
  have term (d : D) : sign d * exponent (w (row d)) i =
      (if row d = i ∧ sign d = 1 then 1 else 0) -
      (if row d = i ∧ sign d = -1 then 1 else 0) := by
    rw [hw]
    rcases hs d with h | h <;> by_cases he : row d = i <;> simp [h, he]
  have h := hz i
  simp only [term, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, sub_eq_zero] at h
  exact Int.ofNat_inj.mp h

/-- The sum of the signed occurrences vanishes by the band pairing. -/
theorem sum_opposite {D : Type v} [Fintype D]
    (pair : Equiv.Perm D) (a : D → Int) (h : ∀ d, a (pair d) = -a d) :
    ∑ d, a d = 0 := by
  have he := Equiv.sum_comp pair a
  simp only [h, Finset.sum_neg_distrib] at he
  omega

/-- Pairing opposite signed occurrences makes the sum of the signed rows
vanish, so each row has the same number of positive and negative disks. -/
theorem paired_disk_balance {V D : Type v} [Fintype V] [Fintype D] [DecidableEq V]
    (w : Fin m → Word G m) (row : V → Fin m) (sign : V → Int)
    (hs : ∀ v, sign v = 1 ∨ sign v = -1)
    (hw : ∀ i j, exponent (w i) j = if i = j then 1 else 0)
    (disk : D → V) (pair : Equiv.Perm D) (occ : D → Fin m → Int)
    (hop : ∀ d j, occ (pair d) j = -occ d j)
    (hread : ∀ v j, sign v * exponent (w (row v)) j =
      ∑ d, if disk d = v then occ d j else 0)
    (i : Fin m) :
    diskCount row sign i 1 = diskCount row sign i (-1) := by
  apply disk_balance w row sign hs hw _ i
  intro j
  simp only [hread]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (sum_opposite pair (fun d => occ d j) (fun d => hop d j))
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [Finset.sum_eq_single (disk d)]
  · simp
  · intro v _ h
    simp [Ne.symm h]
  · simp

end
end IdentitySystem
