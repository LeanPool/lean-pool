/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.GroupImports

/-!
# Laurent descent for a cyclic cover

A Laurent chain with coefficients in an abelian group M is a finite-support
sequence of elements of M indexed by ℤ. Translation is multiplication by t,
the difference operator is multiplication by t - 1 and augmentation is
specialization at 1. No finiteness of the set of cells is needed.
-/

@[expose] public section

namespace CyclicTowers.Laurent

noncomputable section

open Finsupp

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Deck translation. -/
def shift : (ℤ →₀ M) →+ (ℤ →₀ M) :=
  Finsupp.mapDomain.addMonoidHom (fun i => i + 1)

/-- Multiplication by t - 1. -/
def difference : (ℤ →₀ M) →+ (ℤ →₀ M) :=
  shift - AddMonoidHom.id _

/-- Evaluation at t = 1. -/
def augment : (ℤ →₀ M) →+ M :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id M

@[simp] theorem augment_single (i : ℤ) (m : M) : augment (single i m) = m := by
  rw [augment, liftAddHom_apply_single]
  rfl

@[simp] theorem shift_single (i : ℤ) (m : M) :
    shift (single i m) = single (i + 1) m :=
  Finsupp.mapDomain_single

theorem shift_apply (x : ℤ →₀ M) (i : ℤ) : shift x i = x (i - 1) := by
  have hh : Function.Injective (fun j : ℤ => j + 1) := by
    intro a b hab
    exact add_right_cancel hab
  have h := Finsupp.mapDomain_apply_of_injective hh x (i - 1)
  simp only [sub_add_cancel] at h
  exact h

theorem difference_def (x : ℤ →₀ M) : difference x = shift x - x := rfl

theorem difference_apply (x : ℤ →₀ M) (i : ℤ) :
    difference x i = x (i - 1) - x i := by
  rw [difference_def, Finsupp.sub_apply, shift_apply]

@[simp] theorem augment_shift (x : ℤ →₀ M) : augment (shift x) = augment x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single i m => simp

@[simp] theorem augment_difference (x : ℤ →₀ M) : augment (difference x) = 0 := by
  simp [difference_def]

/-- Telescoping between two indices, including negative exponents. -/
private theorem divide_single (i : ℤ) (m : M) :
    ∃ y, difference y = single i m - single 0 m := by
  have aux (n : ℕ) (j : ℤ) :
      ∃ y, difference y = single (j + n) m - single j m := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨single (j + n) m + y, ?_⟩
      rw [map_add, hy, difference_def, shift_single, sub_add_sub_cancel]
      simp only [Nat.cast_succ, add_assoc]
  by_cases hi : 0 ≤ i
  · simpa [Int.toNat_of_nonneg hi] using aux i.toNat 0
  · obtain ⟨y, hy⟩ := aux (-i).toNat i
    refine ⟨-y, ?_⟩
    rw [map_neg, hy, neg_sub, Int.toNat_of_nonneg (by omega), add_neg_cancel]

theorem divide_remainder (x : ℤ →₀ M) :
    ∃ y, difference y = x - single 0 (augment x) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add u v hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨a + b, by rw [map_add, ha, hb, sub_add_sub_comm, map_add, single_add]⟩
  | single i m =>
    rw [augment_single]
    exact divide_single i m

/-- Vanishing at 1 is equivalent to divisibility by t - 1. -/
theorem augment_eq_zero_iff (x : ℤ →₀ M) :
    augment x = 0 ↔ ∃ y, difference y = x := by
  constructor
  · intro hx
    simpa [hx] using divide_remainder x
  · rintro ⟨y, rfl⟩
    exact augment_difference y

/-- The two extreme coefficients survive in the difference, with the upper
one translated by one. -/
theorem extremes (x : ℤ →₀ M) (h : x.support.Nonempty) :
    x.support.min' h ∈ (difference x).support ∧
    x.support.max' h + 1 ∈ (difference x).support := by
  let a := x.support.min' h
  let b := x.support.max' h
  have ha : x a ≠ 0 := mem_support_iff.mp (x.support.min'_mem h)
  have hb : x b ≠ 0 := mem_support_iff.mp (x.support.max'_mem h)
  have hpre : x (a - 1) = 0 := by
    apply notMem_support_iff.mp
    intro hm
    have hl : a ≤ a - 1 := x.support.min'_le _ hm
    omega
  have hpost : x (b + 1) = 0 := by
    apply notMem_support_iff.mp
    intro hm
    have hu : b + 1 ≤ b := x.support.le_max' _ hm
    omega
  change a ∈ (difference x).support ∧ b + 1 ∈ (difference x).support
  simp only [mem_support_iff, difference_apply, hpre, hpost, add_sub_cancel_right,
    zero_sub, sub_zero, neg_ne_zero]
  exact ⟨ha, hb⟩

theorem difference_eq_zero (x : ℤ →₀ M) (h : difference x = 0) : x = 0 := by
  by_contra hx
  have hh := (extremes x (support_nonempty_iff.mpr hx)).1
  simp [h] at hh

/-- The support lies in the half-open interval from a to b. -/
def Window (x : ℤ →₀ M) (a b : ℤ) : Prop :=
  ∀ i ∈ x.support, a ≤ i ∧ i < b

theorem shrink {x : ℤ →₀ M} {a b : ℤ} (h : Window (difference x) a b) :
    Window x a (b - 1) := by
  intro i hi
  obtain ⟨hl, hu⟩ := extremes x ⟨i, hi⟩
  have ha := (h _ hl).1
  have hb := (h _ hu).2
  have hil := x.support.min'_le i hi
  have hiu := x.support.le_max' i hi
  omega

/-- The filtration by powers of t - 1 is separated for all finite-support
sequences. The proof uses the width of the support, not its cardinality. -/
theorem separated (x : ℤ →₀ M)
    (h : ∀ n : ℕ, ∃ y, difference^[n] y = x) : x = 0 := by
  by_contra hx
  have hn := support_nonempty_iff.mpr hx
  let a := x.support.min' hn
  let b := x.support.max' hn + 1
  have hwindow : Window x a b := by
    intro i hi
    have hu : i ≤ x.support.max' hn := x.support.le_max' _ hi
    exact ⟨x.support.min'_le _ hi, by unfold b; omega⟩
  have aux (n : ℕ) (y : ℤ →₀ M) (hw : Window (difference^[n] y) a b) :
      Window y a (b - n) := by
    induction n generalizing y with
    | zero => simpa using hw
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hw
      have hh := shrink (ih (difference y) hw)
      simpa only [Nat.cast_succ, ← sub_sub] using hh
  let k := (b - a).toNat
  obtain ⟨y, hy⟩ := h k
  have hw := aux k y (by rw [hy]; exact hwindow)
  have hy0 : y = 0 := by
    by_contra hyne
    obtain ⟨i, hi⟩ := support_nonempty_iff.mpr hyne
    have hh := hw i hi
    unfold k at hh
    omega
  have hz (n : ℕ) : difference^[n] (0 : ℤ →₀ M) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [hy0, hz] at hy
  exact hx hy.symm

/-- The base operator is determined by the image of chains at height zero. -/
def specialize (d : (ℤ →₀ M) →+ (ℤ →₀ N)) : M →+ N :=
  augment.comp (d.comp (Finsupp.singleAddHom 0))

/-- The chain map condition for the generator of the deck group. -/
def Equivariant (d : (ℤ →₀ M) →+ (ℤ →₀ N)) : Prop :=
  ∀ x, d (shift x) = shift (d x)

variable {d : (ℤ →₀ M) →+ (ℤ →₀ N)}

theorem Equivariant.difference_map (hd : Equivariant d) (x : ℤ →₀ M) :
    d (difference x) = difference (d x) := by
  rw [difference_def, map_sub, hd, difference_def]

/-- Compatibility with specialization follows from equivariance alone. -/
theorem Equivariant.specialize_map (hd : Equivariant d) (x : ℤ →₀ M) :
    augment (d x) = specialize d (augment x) := by
  obtain ⟨y, hy⟩ := divide_remainder x
  have hh : augment (d (x - single 0 (augment x))) = 0 := by
    rw [← hy, hd.difference_map, augment_difference]
  rw [map_sub, map_sub, sub_eq_zero] at hh
  exact hh

/-- A kernel element can be divided by t - 1 while remaining in the kernel. -/
theorem kernel_divide (hd : Equivariant d) (h0 : Function.Injective (specialize d))
    {x : ℤ →₀ M} (hx : d x = 0) : ∃ y, difference y = x ∧ d y = 0 := by
  have ha : augment x = 0 := by
    apply h0
    rw [← hd.specialize_map, hx, map_zero, map_zero]
  obtain ⟨y, hy⟩ := (augment_eq_zero_iff x).mp ha
  exact ⟨y, hy, difference_eq_zero _ (by rw [← hd.difference_map, hy, hx])⟩

theorem kernel_zero (hd : Equivariant d) (h0 : Function.Injective (specialize d))
    {x : ℤ →₀ M} (hx : d x = 0) : x = 0 := by
  have hdiv (n : ℕ) : ∃ y, difference^[n] y = x ∧ d y = 0 := by
    induction n with
    | zero => exact ⟨x, rfl, hx⟩
    | succ n ih =>
      obtain ⟨y, hy, hdy⟩ := ih
      obtain ⟨z, hz, hdz⟩ := kernel_divide hd h0 hdy
      exact ⟨z, by rw [Function.iterate_succ_apply, hz, hy], hdz⟩
  apply separated
  intro n
  obtain ⟨y, hy, _⟩ := hdiv n
  exact ⟨y, hy⟩

/-- Injectivity after evaluation at t = 1 implies injectivity upstairs. -/
theorem injective_of_specialization (hd : Equivariant d)
    (h0 : Function.Injective (specialize d)) : Function.Injective d := by
  intro x y he
  exact sub_eq_zero.mp (kernel_zero hd h0 (x := x - y) (by rw [map_sub, he, sub_self]))

/-- Injectivity of the base boundary implies injectivity in the cyclic cover,
as in the chain argument of Remark 7.1 of the Whitehead preprint. For each
chosen lift, summing over the deck group recovers the base boundary. -/
theorem cyclic_cover {Faces Edges : Type*}
    (base : (Faces →₀ ℚ) →+ (Edges →₀ ℚ))
    (cover : (ℤ →₀ (Faces →₀ ℚ)) →+ (ℤ →₀ (Edges →₀ ℚ)))
    (hshift : Equivariant cover)
    (hcell : ∀ c, augment (cover (single 0 c)) = base c)
    (hbase : Function.Injective base) : Function.Injective cover := by
  have he : specialize cover = base := AddMonoidHom.ext hcell
  apply injective_of_specialization hshift
  rw [he]
  exact hbase

end

end CyclicTowers.Laurent
