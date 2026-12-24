/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ChiControls

/-! # Chi Binary -/

@[expose] public section
namespace U1.Chi
open Finset
variable {D I H : Type*} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype H]
noncomputable section
/-- All independent uniform binary phase coordinates are sampled by Haar on D → F₂. -/
def binaryChar (v : D → ZMod 2) : AddChar (D → ZMod 2) ℝ
    where
  toFun := fun g => ∏ j, testChar (v j * g j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro g k
    simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, prod_mul_distrib]

/-- The additive homomorphism from binary label vectors to their real-valued characters. -/
def encode : (D → ZMod 2) →+ AddChar (D → ZMod 2) ℝ
    where
  toFun := binaryChar
  map_zero' := by apply AddChar.ext; intro g; simp [binaryChar]
  map_add' := by
    intro u v; apply AddChar.ext; intro g
    change
      (∏ j, testChar ((u j + v j) * g j)) =
        (∏ j, testChar (u j * g j)) * (∏ j, testChar (v j * g j))
    simp only [add_mul, AddChar.map_add_eq_mul, prod_mul_distrib]

theorem encode_at_probe (v : D → ZMod 2) (i : D) :
    encode v (fun j => if j = i then 1 else 0) = testChar (v i) :=
  by
  change (∏ j, testChar (v j * (if j = i then 1 else 0))) = _
  rw [prod_eq_single i] <;> simp_all

theorem sign_character_injective : Function.Injective testChar :=
  by
  have dis (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x <;>
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
  intro a b hab
  rcases dis a with rfl | rfl <;> rcases dis b with rfl | rfl <;> norm_num [testChar] at *

omit [DecidableEq D] in
theorem encode_injective : Function.Injective (encode (D := D)) := by
  classical
  intro v w e; funext i; apply sign_character_injective
  simpa only [encode_at_probe] using
    congrArg (fun p : AddChar (D → ZMod 2) ℝ => p (fun j => if j = i then 1 else 0)) e

omit [DecidableEq D] in
theorem encode_binary (v : D → ZMod 2) : encode v + encode v = 0 :=
  by
  rw [← map_add]
  have h : v + v = 0 := by
    funext i; change v i + v i = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [h, map_zero]

/-- Direct label enumerator in binary coordinates, not character indices. -/
def binaryW (v : I → D → ZMod 2) (b : D → ZMod 2) (u : ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset (Finset I)).erase ∅, if (∑ i ∈ s, v i) = b then u ^ s.card else 0

omit [DecidableEq D] in
theorem W_encodes_sums (v : I → D → ZMod 2) (b : D → ZMod 2) (u : ℝ) :
    W (fun i => encode (v i)) (encode b) u = binaryW v b u := by
  classical
  unfold W binaryW term
  apply sum_congr rfl; intro s _
  simp only [← map_sum, encode_injective.eq_iff]

/-- DRE11 finite identities for ordinary binary label vectors using the full finite
dual Haar prior in any chosen coordinates. No subset counting estimate is assumed. -/
theorem binary_physical_eq3 (μ : H → ℝ) (hm : Valid μ) (d : ℝ) (hd : |d| ≤ 1)
    (v : I → D → ZMod 2) (b : D → ZMod 2) (hb : b ≠ 0) (h : H → I → Bool) (z : H → Bool) :
    let L := fun i => encode (v i)
    pearson (withHeat μ (fun τ => shell d L (h τ))) (withHeat μ (fun _ _ => fair I)) =
        binaryW v 0 (d ^ 2) ∧
      pearson (withHeat μ (fun τ => target d L (encode b) (h τ) (z τ)))
          (withHeat μ (fun _ _ => fair I / 2)) =
        binaryW v 0 (d ^ 2) + binaryW v b (d ^ 2) :=
  by
  dsimp only
  have bn : encode b ≠ 0 := by intro e; apply hb; apply encode_injective; simpa using e
  obtain ⟨_, _, _, _, hs, ht⟩ :=
    physical_eq3 μ hm d hd (fun i => encode (v i)) (fun i => encode_binary (v i)) (encode b)
      (encode_binary b) bn h z
  have w0 := W_encodes_sums v 0 (d ^ 2)
  rw [map_zero] at w0
  rw [hs, ht, w0, W_encodes_sums]
  trivial
end
end U1.Chi
