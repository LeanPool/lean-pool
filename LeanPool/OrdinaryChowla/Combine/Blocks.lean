/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Basic
public import LeanPool.OrdinaryChowla.Law.Actions
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Aligned block assembly with all sliding windows controlled

A possible alignment is specified by the slot of the origin in its word.
For a fixed alignment any sliding window uses at most two words and one
initial slot. Averaging the loss over the alignments is exactly averaging
over the slots of the original word. No condition on the sample selector
is imposed.
-/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law

variable {σ : Type*} {N : ℕ} [NeZero N]

/-- Cyclic position reached by advancing `n` slots from `r`. -/
def slot (r : Fin N) (n : ℕ) : Fin N := r + Fin.ofNat N n

private theorem slot_add (r : Fin N) (n : ℕ) (i : Fin N) :
    slot r (n + i.val) = slot r n + i := by
  unfold slot
  rw [add_assoc]
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  exact (Nat.mod_add_mod n N i.val).symm

/-- At positions before the first complete block the initial anchor is
clamped to zero. This keeps the dictionary bound valid at every n. -/
def aligned (Z : ℕ → ℕ → σ) (F : σ → Fin N → ℝ) (r : Fin N) : Obs :=
  fun X n => F (Z X (n - (slot r n).val)) (slot r n)

private def joinWords (F : σ → Fin N → ℝ) (d : Fin N × σ × σ) (i : Fin N) : ℝ :=
  F (if N ≤ d.1.val + i.val then d.2.2 else d.2.1) (d.1 + i)

/-- All the words produced by all alignments share a single dictionary. -/
theorem aligned_slides [Fintype σ] (Z : ℕ → ℕ → σ) (F : σ → Fin N → ℝ) :
    ∃ D : Finset (Fin N → ℝ), D.card ≤ N * (Fintype.card σ) ^ 2 ∧
      ∀ r : Fin N, Slides N (aligned Z F r) D := by
  classical
  refine ⟨univ.image (joinWords F), card_image_le.trans ?_, ?_⟩
  · simp [sq]
  intro r X n
  let a := slot r n
  refine mem_image.mpr ⟨(a, Z X (n - a.val), Z X (n + N - a.val)), mem_univ _, ?_⟩
  funext i
  unfold aligned joinWords
  rw [slot_add]
  change F (if N ≤ a.val + i.val then Z X (n + N - a.val) else Z X (n - a.val)) (a + i) =
    F (Z X (n + i.val - (a + i).val)) (a + i)
  rw [Fin.val_add_eq_ite]
  split <;> congr 2 <;> omega

theorem assemble [Fintype σ] (u : Cut) (b : ℕ) {V Y : Obs}
    (hV : Bdd V) (hY : Bdd Y) (Z : ℕ → ℕ → σ)
    (F : σ → Fin N → ℝ) (hF : ∀ d i, |F d i| ≤ 1) :
    ∃ (C : Obs) (D : Finset (Fin N → ℝ)),
      UnitBound C ∧ Slides N C D ∧ D.card ≤ N * (Fintype.card σ) ^ 2 ∧
      I u b (fun X n => V X n * (C X n - Y X n) ^ 2) ≤
        I u b (fun X n => 𝔼 i : Fin N,
          V X (n + i.val) * (F (Z X n) i - Y X (n + i.val)) ^ 2) := by
  let G (i : Fin N) : Obs :=
    fun X n => V X n * (F (Z X (n - i.val)) i - Y X n) ^ 2
  let E (r : Fin N) : Obs := fun X n => V X n * (aligned Z F r X n - Y X n) ^ 2
  have hC (r : Fin N) : UnitBound (aligned Z F r) := fun _ _ => hF _ _
  have hE (r : Fin N) : Bdd (E r) := hV.mul (((hC r).bdd.sub hY).sq)
  have hG (i : Fin N) : Bdd (G i) := by
    have hf : UnitBound (fun X n => F (Z X (n - i.val)) i) := fun _ _ => hF _ _
    exact hV.mul (hf.bdd.sub hY).sq
  have he : (𝔼 r, I u b (E r)) = I u b (fun X n => 𝔼 i : Fin N,
      V X (n + i.val) * (F (Z X n) i - Y X (n + i.val)) ^ 2) := by
    calc
      _ = I u b (fun X n => 𝔼 r, E r X n) := (I_expect _ _ _ E (fun _ _ => hE _)).symm
      _ = I u b (fun X n => 𝔼 i, G i X n) := by
        apply I_congr
        intro X n _ _
        exact Fintype.expect_equiv (Equiv.addRight (Fin.ofNat N n)) _ _ fun _ => rfl
      _ = 𝔼 i, I u b (G i) := I_expect _ _ _ G fun _ _ => hG _
      _ = 𝔼 i : Fin N, I u b (fun X n => G i X (n + i.val)) :=
        expect_congr rfl fun i _ => (I_shift u b (hG i) i.val).symm
      _ = I u b (fun X n => 𝔼 i : Fin N, G i X (n + i.val)) :=
        (I_expect _ _ _ (fun i X n => G i X (n + i.val))
          (fun i _ => (hG i).comp (· + i.val))).symm
      _ = _ := by simp only [G, Nat.add_sub_cancel]
  obtain ⟨r, _, hr⟩ := exists_le_of_expect_le univ_nonempty he.le
  obtain ⟨D, hD, hslide⟩ := aligned_slides Z F
  exact ⟨_, D, hC r, hslide r, hD, hr⟩

end Chowla.Combine
