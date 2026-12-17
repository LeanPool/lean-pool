/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTicketHighAtom
public import Mathlib.Data.Nat.Log

/-! # Cubic Two Scale -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

theorem exists_dyadic_ticket_resolution (k L : ℕ) (hk : 0 < k) (h : k ≤ L) :
    ∃ n : ℕ, 2 ^ n ≤ L ∧ ((2 : ℕ) ^ n) ^ 2 ≤ k * L ∧ k * L < 4 * ((2 : ℕ) ^ n) ^ 2 :=
  by
  let n := Nat.log 4 (k * L)
  have hpos : 0 < k * L := Nat.mul_pos hk (hk.trans_le h)
  have hb := Nat.pow_log_le_self 4 hpos.ne'
  have hu := Nat.lt_pow_succ_log_self (show 1 < 4 by decide) (k * L)
  change 4 ^ n ≤ k * L at hb
  change k * L < 4 ^ (n + 1) at hu
  rw [pow_succ, ← show (2 : ℕ) ^ 2 = 4 by decide, pow_right_comm] at hu
  rw [← show (2 : ℕ) ^ 2 = 4 by decide, pow_right_comm] at hb
  refine ⟨n, ?_, hb, ?_⟩
  · nlinarith
  · nlinarith

/-- All original ordered tickets whose actual rational-function labels sum to the target. -/
def cubicOrderedSolutions (R L k : ℕ) (h : RF) : Finset (Fin k → CubicTicket L) :=
  univ.filter (fun x => (∑ i, siteM (cubicTicketSite R L (x i))) = h)

/-- Sieve bound on true six-face ordered observations for orders at most the side length.
The extra 16k/L is present only for a nonzero target. -/
theorem cubicOrdered_two_scale (R L k : ℕ) (h : RF) (hk : 0 < k) (hkL : k ≤ L) :
    ((cubicOrderedSolutions R L k h).card : ℝ) ≤
      (192 * (k : ℝ) * (L : ℝ)) ^ k * if h = 0 then 1 else (16 * (k : ℝ) / (L : ℝ)) :=
  by
  classical
  obtain ⟨n, hL, hd, hU⟩ := exists_dyadic_ticket_resolution k L hk hkL
  let D := ((2 : ℕ) ^ n : ℝ)
  let E := 16 * (k : ℝ) / (L : ℝ)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hk.trans_le hkL
  have hDr : 0 < D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hD1 : D ^ 2 ≤ (k : ℝ) * (L : ℝ) := by dsimp [D]; exact_mod_cast hd
  have hD2 : (k : ℝ) * (L : ℝ) ≤ 4 * D ^ 2 := by dsimp [D]; exact_mod_cast hU.le
  have hp : (2 * D / (L : ℝ)) ^ 2 ≤ E := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).2
    dsimp [E]
    have hh : (16 * (k : ℝ) / (L : ℝ)) * (L : ℝ) ^ 2 = 16 * (k : ℝ) * (L : ℝ) := by field_simp
    rw [hh]
    nlinarith
  have hd' : (2 * (k : ℝ) / D) ^ 2 ≤ E :=
    by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hDr)).2
    dsimp [E]
    rw [show 16 * (k : ℝ) / (L : ℝ) * D ^ 2 = (16 * (k : ℝ) * D ^ 2) / (L : ℝ) by ring]
    apply (le_div_iff₀ hLr).2
    have hm := mul_le_mul_of_nonneg_left hD2 (show 0 ≤ 4 * (k : ℝ) by positivity)
    nlinarith
  let p := cubicTicketProfile n R L
  let v : CubicFace × Site → RF := fun q => siteM q.2
  let s := cubicTicketHigh n R L
  have hCap (pre : List (CubicTicket L)) (hlen : pre.length < k) :
    ((univ.filter
            (fun t =>
              dependentTicket (F := frobeniusSubfield (K := RF) n) (v ∘ p) h pre t =
                true)).card :
        ℝ) ≤
      E * (Fintype.card (CubicTicket L) : ℝ) :=
    by
    let W := markedTicketSpan (F := frobeniusSubfield (K := RF) n) (v ∘ p) h pre
    have he :
      ((univ : Finset (CubicTicket L)).filter
          (fun t =>
            dependentTicket (F := frobeniusSubfield (K := RF) n) (v ∘ p) h pre t = true)) =
        univ.filter (fun t => siteM (p t).2 ∈ W) :=
      by
      ext t
      simp only [mem_filter, mem_univ, true_and, dependentTicket_eq_true]
      rfl
    rw [he]
    have hdW : (Module.finrank (frobeniusSubfield (K := RF) n) W : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast
        (markedTicketSpan_finrank_le (F := frobeniusSubfield (K := RF) n) (v ∘ p) h pre).trans
          (by omega : 1 + pre.length ≤ k)
    have hc := cubicTicket_low_count n R L hL W
    have he' : (2 * (Module.finrank (frobeniusSubfield (K := RF) n) W : ℝ) / D) ^ 2 ≤ E :=
      by
      refine le_trans ?_ hd'
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right (by gcongr) hDr.le
    exact hc.trans (mul_le_mul_of_nonneg_right he' (by positivity))
  have hn :=
    ticketEquation_two_scale p v s h k (cubicTicketHigh_injOn n R L) E hE
      (fun q hq => (cubicTicketHigh_atom n R L hL q hq).trans hp) hCap
  have heq : ticketEquation (v ∘ p) s h k = cubicOrderedSolutions R L k h :=
    by
    ext x
    simp only [ticketEquation, cubicOrderedSolutions, mem_filter, mem_univ, true_and]
    have hf (i : Fin k) : s (x i) • (v ∘ p) (x i) = siteM (cubicTicketSite R L (x i)) :=
      cubicTicket_factor n R L (x i)
    simp_rw [hf]
  rw [heq, cubicTicket_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_pow, ←
    mul_assoc, ← mul_pow] at hn
  refine hn.trans_eq ?_
  have hbase : 2 * (6 * (L : ℝ) ^ 2) * E = 192 * (k : ℝ) * (L : ℝ) :=
    by
    dsimp [E]
    field_simp
    ring
  rw [hbase]
  congr 1
  split <;> simp [E]

end
end U1.Chi
