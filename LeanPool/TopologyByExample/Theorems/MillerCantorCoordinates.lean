/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerCantorStrip

/-!
# Reflected Cantor coordinates for inverse-branch sequences

Prefix parity is a homeomorphism of binary sequence space. Composing it with
the ternary Cantor parametrization makes the two inverse-branch prefixes act
by x/3 and 1-x/3. These reflected coordinates match the endpoint pairings of
the tent inverse limit and supply the horizontal coordinate of its plane model.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.MillerCantor

/-- Prepend a bit to a binary sequence. -/
def prepend (b : Bool) (s : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => s n

/-- Prefix parity, the reflected binary coordinate change. -/
def parity (s : ℕ → Bool) : ℕ → Bool
  | 0 => s 0
  | n + 1 => Bool.xor (parity s n) (s (n + 1))

/-- Adjacent parity differences recover the original bits. -/
def difference (s : ℕ → Bool) : ℕ → Bool
  | 0 => s 0
  | n + 1 => Bool.xor (s n) (s (n + 1))

/-- Taking adjacent differences after prefix parity is the identity. -/
theorem difference_parity (s : ℕ → Bool) : difference (parity s) = s := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [difference, parity]

/-- Taking prefix parity after adjacent differences is the identity. -/
theorem parity_difference (s : ℕ → Bool) : parity (difference s) = s := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [parity, difference, ih]

/-- Prefix parity depends continuously on the binary sequence. -/
theorem continuous_parity : Continuous parity := by
  apply continuous_pi
  intro n
  induction n with
  | zero => exact continuous_apply 0
  | succ n ih =>
    exact (continuous_of_discreteTopology : Continuous (fun p : Bool × Bool ↦
      Bool.xor p.1 p.2)).comp (ih.prodMk (continuous_apply (n + 1)))

/-- Adjacent differences depend continuously on the binary sequence. -/
theorem continuous_difference : Continuous difference := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_apply 0
  | succ n =>
    change Continuous (fun s : ℕ → Bool ↦ Bool.xor (s n) (s (n + 1)))
    have h₁ : Continuous (fun s : ℕ → Bool ↦ s n) := continuous_apply n
    have h₂ : Continuous (fun s : ℕ → Bool ↦ s (n + 1)) := continuous_apply (n + 1)
    exact (continuous_of_discreteTopology : Continuous (fun p : Bool × Bool ↦
      Bool.xor p.1 p.2)).comp (h₁.prodMk h₂)

/-- Prefix parity is an actual homeomorphism of Cantor space. -/
def parityHomeomorph : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := parity
  invFun := difference
  left_inv := difference_parity
  right_inv := parity_difference
  continuous_toFun := continuous_parity
  continuous_invFun := continuous_difference

/-- The standard ternary coordinate of a binary sequence. -/
def ternary (s : ℕ → Bool) : ℝ := cantorSetHomeomorphNatToBool.symm s

/-- The standard coordinate is the ternary expansion with digits zero and two. -/
theorem ternary_eq_ofDigits (s : ℕ → Bool) :
    ternary s = Real.ofDigits (fun n ↦ cond (s n) (2 : Fin 3) 0) := rfl

/-- Complementing all bits reflects the ternary coordinate about the midpoint. -/
theorem ternary_complement (s : ℕ → Bool) : ternary (fun n ↦ !(s n)) = 1 - ternary s := by
  have hsum : ternary (fun n ↦ !(s n)) + ternary s = 1 := by
    rw [ternary_eq_ofDigits, ternary_eq_ofDigits, Real.ofDigits, Real.ofDigits,
      ← Summable.tsum_add Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm]
    have he : (fun n ↦ Real.ofDigitsTerm (fun i ↦ cond (!(s i)) (2 : Fin 3) 0) n +
        Real.ofDigitsTerm (fun i ↦ cond (s i) (2 : Fin 3) 0) n) =
        Real.ofDigitsTerm (fun _ ↦ Fin.last 2) := by
      funext n
      cases h : s n <;> simp [Real.ofDigitsTerm, h]
    rw [he]
    exact Real.ofDigits_const_last_eq_one 2
  linarith

/-- A zero prefix rescales the standard Cantor coordinate. -/
theorem ternary_prepend_false (s : ℕ → Bool) : ternary (prepend false s) = ternary s / 3 := by
  rw [ternary_eq_ofDigits, Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, prepend,
    Bool.cond_false, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add,
    pow_one, Nat.cast_ofNat]
  rw [ternary_eq_ofDigits]
  ring

/-- A one prefix selects the right third in the standard Cantor coordinate. -/
theorem ternary_prepend_true (s : ℕ → Bool) : ternary (prepend true s) = (2 + ternary s) / 3 := by
  rw [ternary_eq_ofDigits, Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, prepend,
    Bool.cond_true, Nat.cast_ofNat, zero_add, pow_one]
  rw [ternary_eq_ofDigits]
  norm_num
  ring

/-- Prefix parity after adding one bit is its xor with the old prefix parity. -/
theorem parity_prepend (b : Bool) (s : ℕ → Bool) (n : ℕ) :
    parity (prepend b s) (n + 1) = Bool.xor b (parity s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool.xor (parity (prepend b s) (n + 1)) (s (n + 1)) =
      Bool.xor b (Bool.xor (parity s n) (s (n + 1)))
    rw [ih, Bool.xor_assoc]

/-- A zero prefix leaves the remaining reflected digits unchanged. -/
theorem parity_prepend_false (s : ℕ → Bool) :
    parity (prepend false s) = prepend false (parity s) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [parity_prepend, prepend]

/-- A one prefix complements all remaining reflected digits. -/
theorem parity_prepend_true (s : ℕ → Bool) :
    parity (prepend true s) = prepend true (fun n ↦ !(parity s n)) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [parity_prepend, prepend]

/-- The reflected coordinate is a homeomorphism onto the actual ternary Cantor set. -/
def coordinateHomeomorph : (ℕ → Bool) ≃ₜ cantorSet :=
  parityHomeomorph.trans cantorSetHomeomorphNatToBool.symm

/-- The real reflected Cantor coordinate. -/
def coordinate : C((ℕ → Bool), ℝ) :=
  ⟨fun s ↦ coordinateHomeomorph s, continuous_subtype_val.comp coordinateHomeomorph.continuous⟩

/-- The reflected coordinate is the ternary coordinate of prefix parity. -/
theorem coordinate_eq_ternary (s : ℕ → Bool) : coordinate s = ternary (parity s) := rfl

/-- Reflected Cantor coordinates distinguish binary sequences. -/
theorem injective_coordinate : Function.Injective coordinate := by
  intro s t he
  exact coordinateHomeomorph.injective (Subtype.ext he)

/-- The reflected coordinate ranges over exactly the ternary Cantor set. -/
theorem range_coordinate : range coordinate = cantorSet := by
  apply Subset.antisymm
  · rintro x ⟨s, rfl⟩
    exact (coordinateHomeomorph s).property
  · intro x hx
    obtain ⟨s, hs⟩ := coordinateHomeomorph.surjective ⟨x, hx⟩
    exact ⟨s, congrArg Subtype.val hs⟩

/-- Every reflected coordinate lies between zero and one. -/
theorem coordinate_mem_unitInterval (s : ℕ → Bool) : coordinate s ∈ Icc (0 : ℝ) 1 :=
  cantorSet_subset_unitInterval (coordinateHomeomorph s).property

/-- A left inverse-branch prefix scales the horizontal coordinate by one third. -/
theorem coordinate_prepend_false (s : ℕ → Bool) :
    coordinate (prepend false s) = coordinate s / 3 := by
  rw [coordinate_eq_ternary, parity_prepend_false, ternary_prepend_false, coordinate_eq_ternary]

/-- A right inverse-branch prefix reflects the horizontal coordinate into the right third. -/
theorem coordinate_prepend_true (s : ℕ → Bool) :
    coordinate (prepend true s) = 1 - coordinate s / 3 := by
  rw [coordinate_eq_ternary, parity_prepend_true, ternary_prepend_true, ternary_complement,
    coordinate_eq_ternary]
  ring

end TopologyByExample.MillerCantor
