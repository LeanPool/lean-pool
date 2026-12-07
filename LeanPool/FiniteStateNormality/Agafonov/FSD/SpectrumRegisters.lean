/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumStages
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformHeightReg
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformDescentRegStep

/-!
# Register arithmetic for the spectrum circuit queries

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
All query fields are read in unary. The numerical selector involves a binary
logarithm and a power of two bounded by the input-length field.
-/

@[expose] public section



namespace Agafonov.FSD

open Holzer

private def cappedDouble (c x : ℕ) : ℕ :=
  if 2 * x ≤ c then 2 * x else c

private theorem cappedDouble_iter (c i : ℕ) (hc : 1 ≤ c) :
    (cappedDouble c)^[i] 1 = min c (2 ^ i) := by
  induction i with
  | zero => simp [min_eq_right hc]
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      by_cases h : 2 ^ i ≤ c
      · rw [min_eq_right h, Nat.mul_comm (2 ^ i) 2]
        unfold cappedDouble
        split_ifs with h'
        · exact (min_eq_right h').symm
        · exact (min_eq_left (by omega)).symm
      · rw [min_eq_left (by omega : c ≤ 2 ^ i)]
        have h₁ : ¬ 2 * c ≤ c := by omega
        have h₂ : c ≤ 2 ^ i * 2 := by omega
        simp only [cappedDouble, ite_eq_right h₁, min_eq_left h₂]

private theorem halving_iter (x i : ℕ) :
    (fun x : ℕ => x / 2)^[i] x = x / 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, pow_succ]

/-- The exponent in the lane width is a register-computable function of the stage. -/
theorem regComp_spectrumExponent {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) :
    RegComp r (fun y => Nat.log 2 (f y + 1) / 2) := by
  have hl : RegComp r (fun y => Nat.log 2 (f y + 1)) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.comp regComp_barringtonLog (fun _ => hf))
  exact RegComp.div hl (RegComp.const r 2)

/-- The selector width is computed with a bounded doubling register. -/
theorem regComp_spectrumWidth {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) :
    RegComp r (fun y => spectrumWidth (f y)) := by
  let step (a : Fin 1 → ℕ) := cappedDouble (a 0 + 1)
  have hs : RegComp 2 (fun y => step (Fin.init y) (y (Fin.last 1))) := by
    have hc := RegComp.add (RegComp.coord 2 0) (RegComp.const 2 1)
    have hx := RegComp.mul (RegComp.const 2 2) (RegComp.coord 2 1)
    exact RegComp.of_eq (fun _ => rfl) (RegComp.ite (IndReg.le hx hc) hx hc)
  have hi : RegComp 2 (fun y => (step (Fin.init y))^[y (Fin.last 1)] 1) := by
    refine RegComp.iter (step := step) (c0 := fun _ => 1) hs (RegComp.const 1 1) 1 le_rfl ?_
    intro a t i _
    rw [pow_one, rBase_snoc]
    have ha := lt_rBase a 0
    calc
      (step a)^[i] 1 = min (a 0 + 1) (2 ^ i) :=
        cappedDouble_iter _ _ (by omega)
      _ ≤ a 0 + 1 := min_le_left _ _
      _ < _ := by omega
  refine RegComp.of_eq (fun y => ?_) (RegComp.comp2 hi hf (regComp_spectrumExponent hf))
  change (cappedDouble (f y + 1))^[Nat.log 2 (f y + 1) / 2] 1 = spectrumWidth (f y)
  rw [cappedDouble_iter _ _ (by omega)]
  exact min_eq_right (spectrumWidth_le (f y))

/-- A queried bit is computed by taking parity after a bounded halving loop. -/
theorem regComp_testBit_value {r : ℕ} {f g : (Fin r → ℕ) → ℕ}
    (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun y => (if Nat.testBit (f y) (g y) then 1 else 0)) := by
  let step (_ : Fin 1 → ℕ) (x : ℕ) := x / 2
  have hs : RegComp 2 (fun y => step (Fin.init y) (y (Fin.last 1))) :=
    RegComp.div (RegComp.coord 2 (Fin.last 1)) (RegComp.const 2 2)
  have hi : RegComp 2 (fun y => (step (Fin.init y))^[y (Fin.last 1)] ((Fin.init y) 0)) := by
    refine RegComp.iter (step := step) (c0 := fun a => a 0) hs (RegComp.coord 1 0) 1 le_rfl ?_
    intro a t i _
    rw [pow_one, rBase_snoc]
    have ha := lt_rBase a 0
    calc
      (step a)^[i] (a 0) = a 0 / 2 ^ i := halving_iter _ _
      _ ≤ a 0 := Nat.div_le_self _ _
      _ < _ := by omega
  have hq := RegComp.comp2 hi hf hg
  refine RegComp.of_eq (fun y => ?_) (RegComp.mod hq (RegComp.const r 2))
  change ((fun n : ℕ => n / 2)^[g y] (f y)) % 2 =
    if (f y).testBit (g y) then 1 else 0
  rw [halving_iter, Nat.testBit_eq_decide_div_mod_eq]
  have h : f y / 2 ^ g y % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases he : f y / 2 ^ g y % 2 = 1
  · simp [he]
  · have hz : f y / 2 ^ g y % 2 = 0 := by omega
    simp [hz]

end Agafonov.FSD
