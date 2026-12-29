/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Envelope
public import LeanPool.OrdinaryChowla.Transport.Images
public import LeanPool.OrdinaryChowla.Transport.Native
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Finite transport at the scales of the lift comparison -/

@[expose] public section
noncomputable section

/-! ## Converting the transport scales to the lower log-P condition -/

section

open OAI.Erdos3

namespace Chowla.Transport

lemma Cost.cap (B : ℕ) : Cost (fun u => Transport.cap B u.p) := by
  refine ⟨(Polynomial.X + Polynomial.C B) ^ B + 1, fun u => ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom]
  exact ceil_exp_le_exp_add_one (pow_nonneg (add_nonneg u.hp (Nat.cast_nonneg _)) _)

lemma Cost.exp : Cost (fun u => ⌈Real.exp u.p⌉₊) := by
  refine ⟨Polynomial.X + 1, fun u => ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  exact ceil_exp_le_exp_add_one u.hp

/-- Number of repetitions allowed by the initial count and the exponential budget. -/
def repeatCount (R : ℕ) (u : ℝ) := R + ⌈Real.exp u⌉₊

/-- Size allowance for iterating finite choices and combining their estimates. -/
def roomSize (s w R B : ℕ) (u : ℝ) :=
  let X := cap B u
  let W := (repeatCount R u * X) ^ w
  X + W + ((2 ^ s + 1) * W * X ^ 2) + 1

lemma room_cost (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      ((roomSize s w R B u : ℕ) : ℝ) ^ 20 ≤ Real.exp ((u + C) ^ C) := by
  have hX := Cost.cap B
  have hW := (((Cost.const R).add Cost.exp).mul hX).pow w
  have hr : Cost (fun v => roomSize s w R B v.p) :=
    ((hX.add hW).add (((Cost.const (2 ^ s + 1)).mul hW).mul (hX.pow 2))).add (Cost.const 1)
  obtain ⟨C, hC, h⟩ := (hr.pow 20).bound
  refine ⟨C, hC, ?_⟩
  intro u hu
  let v : Data := ⟨0, 0, 0, u, hu, by simpa using
    hu, by simp [Real.exp_nonneg], by simp [Real.exp_nonneg]⟩
  rw [← Nat.cast_pow]
  exact h v

lemma two_pow_of_le_log {P W : ℕ} (hw : 0 < W) (hl : (W : ℝ) ≤ Real.log P) :
    2 ^ W ≤ P := by
  have hp : 0 < (P : ℝ) := by
    by_contra! hn
    have hp := le_antisymm hn (Nat.cast_nonneg _)
    rw [hp, Real.log_zero] at hl
    exact (Nat.cast_pos.mpr hw).not_ge hl
  have h : (2 : ℝ) ^ W ≤ P := by
    calc
      _ ≤ Real.exp 1 ^ W :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp W := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ _ := (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hp)
  exact_mod_cast h

lemma finite_room (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀ : ℝ) ^ (1 / 20 : ℝ) ≤ Real.log P → Real.exp ((u + C) ^ C) ≤ H₀ →
      cap B u ≤ cap C u ∧ 2 ^ ((repeatCount R u * cap B u) ^ w) ≤ P ∧ 1 ≤ (H : ℝ) ∧
      ((2 : ℝ) ^ s + 1) * ((repeatCount R u * cap B u : ℕ) : ℝ) ^ w * (cap B u : ℝ) ^ 2 < H := by
  obtain ⟨C, hC, h⟩ := room_cost s w R B
  refine ⟨C, hC, ?_⟩
  intro u hu P H₀ H hH hl he
  let X := cap B u
  let W := (repeatCount R u * X) ^ w
  let Y := roomSize s w R B u
  have hX : 0 < X := cap_pos _ _
  have hT : 0 < repeatCount R u := (show 0 < ⌈Real.exp u⌉₊ from one_le_ceil_exp u).trans_le
    (Nat.le_add_left _ _)
  have hW : 0 < W := pow_pos (Nat.mul_pos hT hX) w
  have hY : Y = X + W + (2 ^ s + 1) * W * X ^ 2 + 1 := rfl
  have hy : Y ≤ Y ^ 20 := le_self_pow₀ (by omega) (by decide)
  have hb : Y ^ 20 ≤ cap C u :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow]; exact (h u hu).trans (Nat.le_ceil _))
  have h₀ : (Y : ℝ) ^ 20 ≤ H₀ := (h u hu).trans he
  have h₁ : Y ^ 20 ≤ H₀ := by exact_mod_cast h₀
  have h₂ : (Y : ℝ) ≤ Real.log P := by
    have h' := Real.rpow_le_rpow (by positivity) h₀ (show 0 ≤ (1 / 20 : ℝ) by norm_num)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by
      norm_num, Real.rpow_one] at h'
    exact h'.trans hl
  refine ⟨(show X ≤ Y by omega).trans (hy.trans hb),
    two_pow_of_le_log hW ((Nat.cast_le.mpr (show W ≤ Y by omega)).trans h₂), ?_, ?_⟩
  · exact_mod_cast (show 1 ≤ H by omega)
  · have : (2 ^ s + 1) * W * X ^ 2 < H := by omega
    unfold W X at this
    exact_mod_cast this

end Chowla.Transport

end

open Module OAI.Erdos3 Filter

namespace Chowla.Transport

lemma controlled_weaken {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s P T T' X Y Z : ℕ} {N : ℝ} {F : NilpotentLieFiltration L s}
    {G : Subgroup (Orbit F.realification)} {e : Basis ι ℚ L}
    (h : Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P * N) Y) (Quality F e N Y) P T 1 Y)
    (ht : T' ≤ T) (hy : Y ≤ Z) :
    Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P * N) Z) (Quality F e N Z) P T' 1 Z := by
  intro g
  obtain ⟨E, hE, he, S, hS, hs, hrow⟩ := h g
  refine ⟨E, hE, (Nat.mul_le_mul_right _ ht).trans he, S, hS.trans hy, ?_, ?_⟩
  · intro z hz
    exact ⟨(hs z hz).1.mono hy, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z, hz, hl, hr, hres⟩ := hrow p hp he b a r har hg
    exact ⟨z, hz, hl, hr, hres.mono hy⟩

theorem native_factor_finite {s : ℕ} (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀ : ℝ) ^ (1 / 20 : ℝ) ≤ Real.log P → Real.exp ((u + C) ^ C) ≤ H₀ →
      ∀ T : ℕ, (T : ℝ) ≤ Real.exp u →
      ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X : ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u + 2) ^ 4)⌉₊ (A.space j)) →
      Controlled (progression D.filtration.realification) A.real.group
        (Quality D.filtration D.basis H X)
        (Quality D.filtration D.basis ((P : ℝ) * H) (cap C u))
        (Quality D.filtration D.basis H (cap C u)) P T 1 (cap C u) := by
  obtain ⟨B, w, _, _, h⟩ := native_factor_uniform hs
  obtain ⟨R, hR⟩ := eventually_atTop.mp h
  obtain ⟨C, hC, hroom⟩ := finite_room s w R B
  refine ⟨C, hC, ?_⟩
  intro u hu P H₀ H hH hl he T hT L _ _ d D A hD X hX hA
  obtain ⟨hy, hp, hn, hsmall⟩ := hroom u hu P H₀ H hH hl he
  have ht : T ≤ repeatCount R u :=
    (Nat.cast_le.mp (hT.trans (Nat.le_ceil _))).trans (Nat.le_add_left _ _)
  exact controlled_weaken (hR (repeatCount R u) (Nat.le_add_right _ _) u hu D A hD X hX hA
    P H hp hn hsmall) ht hy

end Chowla.Transport
