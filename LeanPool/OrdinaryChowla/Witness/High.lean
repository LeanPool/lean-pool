/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Waves
public import LeanPool.OrdinaryChowla.Extract.Dyadic
public import LeanPool.OrdinaryChowla.Extract.Weighted
public import LeanPool.OrdinaryChowla.Minimax.High
public import LeanPool.OrdinaryChowla.Witness.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High-order detection for the minimax argument -/

@[expose] public section
noncomputable section

/-! ## Full-interval detection by transposing prime steps

For the first scale the original prime can exceed the local word length.
Use the short-grid estimate first and concatenate along its auxiliary primes.
-/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Entropy.Row

variable {P H s : ℕ}

private theorem short_scale (A B d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ B ≤ C ∧ ∀ u : ℕ,
      let v := A * (B * (u + 1) + 1)
      v ≤ C * (u + 1) ∧ 2 ^ (2 * v) * (4 * shortLength d u) ≤ 2 ^ (C * (u + 1)) := by
  let C := 2 * (A * (B + 1)) + B + d + 4
  refine ⟨C, by unfold C; omega, by unfold C; omega, ?_⟩
  intro u v
  have h : 2 * v + (2 + (u + d)) ≤ C * (u + 1) := by
    unfold v C
    nlinarith
  refine ⟨by omega, ?_⟩
  rw [shortLength, show 4 = (2 : ℕ) ^ 2 by decide, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

private theorem short_cover {b J : ℕ} (hJ : J ≤ H)
    (hP : 2 ^ b * H ≤ P) : 2 ^ b * J ^ 2 ≤ P * H := by
  rw [sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hJ).trans hP) hJ

/-- Short rows. The auxiliary grid has a prescribed length depending only
    on the detection order and signal precision. -/
theorem high_short (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P * H) → ℂ} {v : ∀ _p : S, Fin (P * H) → ℂ},
      let K := shortLength (orderOffset s) u
      2 ^ (C * (u + 1)) ≤ H → 2 ^ (C * (u + 1) ^ 2) * H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹ : ℝ) ^ u ≤ τ ^ (2 ^ s) * δ → Extract.Direct W s K δ τ →
      LocalRows W.toWaves S (P * H) 1 v →
      4 * D * δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹ : ℝ) ^ (C * (u + 1)) ≤ finiteSupportGowersNorm (joinOrder (2 ^ s))
        (window (P * H)) (padWord B) := by
  obtain ⟨A, _, hjoin⟩ := join_dyadic (show 0 < (2 : ℕ) ^ s by positivity)
  obtain ⟨B, _, h⟩ := high_dyadic hs
  obtain ⟨C, hC, hBC, hsz⟩ := short_scale A B (orderOffset s)
  refine ⟨C, hC, ?_⟩
  intro u P H W D δ τ S w f v K hH hP hS hD hw hcap hf hδ hτ hcost hd hv hc
  let J := auxStep H K
  let b := A * (B * (u + 1) + 1)
  obtain ⟨hb, hj⟩ := hsz u
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hP' : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hh : 2 ^ (B * (u + 1)) ≤ H :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans hH
  have hp : 2 ^ (B * (u + 1) ^ 2) ≤ P :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans
      ((Nat.le_mul_of_pos_right _ hH').trans hP)
  have hrow := h hh hp hS hD hw hcap hf hδ hτ hcost hd hv hc
  have hK : 0 < K := by unfold K shortLength; positivity
  have hJ : 2 ^ (2 * b) ≤ J := (Nat.le_div_iff_mul_le (by positivity : 0 < 4 * K)).mpr (hj.trans hH)
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have h₀ : b ≤ C * (u + 1) ^ 2 := hb.trans (Nat.mul_le_mul_left C
    (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))
  have hN : 2 ^ b * J ^ 2 ≤ P * H :=
    short_cover (Nat.div_le_self _ _) ((Nat.mul_le_mul_right H
      (Nat.pow_le_pow_right (by decide) h₀)).trans hP)
  have hn : J ≤ P * H :=
    (Nat.div_le_self H (4 * K)).trans (Nat.le_mul_of_pos_left _ hP')
  have heq : padded (P * H) J = rowLength (P * H) J 0 := by simp [padded, rowLength]
  obtain ⟨hM, hMN, hcover⟩ := rowLength_spec hj' hn (by omega : 0 < J)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hb).trans ?_
  exact hjoin hJ hN (padWord_supported f) (padWord_bound hf) hM hMN hcover hrow.le

end Chowla.Witness

end

/-! ## Full-interval detection from the long prime rows

The prime law may be any nonnegative weights on a subset of the dyadic
band. Only an upper bound on their density relative to the whole band
is required.
-/

section

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Entropy.Row

variable {P H s : ℕ}

theorem long_rows {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
    {w : S → ℝ} {B : Fin (P * H) → ℂ} {v : ∀ _p : S, Fin (P * H) → ℂ}
    (hs : 0 < s) (hP : 200 ^ 4 ≤ P) (hH : 0 < H)
    (hS : S ⊆ primes P) (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, ((primes P).card : ℝ) * w p ≤ D) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Extract.Direct W s H δ τ)
    (hv : LocalRows W.toWaves S (P * H) 1 v)
    (hc : 4 * D * δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖) :
    τ ^ (2 ^ s) * δ ≤ rows s H (primes P) (padWord B) := by
  have hv' := dilute_localRows hD hw hcap hv
  have hp : 0 < P := by omega
  refine Chowla.Direct.rows_of_hasRows (hasRows_of_localRows hv') hs hp hH rfl
    (band_nonempty hP) (fun _ h => (mem_primes.mp h).1) (padWord_supported B)
    (padWord_bound hB) hδ hτ hd ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hP), show D * (4 * δ) = 4 * D * δ by ring]
  exact hc

/-- Long rows, at order s before concatenation. All scale constants
    are chosen independently of the signal precision u. -/
theorem high_long (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P * H) → ℂ} {v : ∀ _p : S, Fin (P * H) → ℂ},
      2 ^ (C * (u + 1)) ≤ P → 2 ^ (C * (u + 1)) * P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹ : ℝ) ^ u ≤ τ ^ (2 ^ s) * δ → Extract.Direct W s H δ τ →
      LocalRows W.toWaves S (P * H) 1 v →
      4 * D * δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹ : ℝ) ^ (C * (u + 1)) ≤ finiteSupportGowersNorm (joinOrder s)
        (window (P * H)) (padWord B) := by
  obtain ⟨A, hA, hjoin⟩ := join_dyadic hs
  refine ⟨2 * A, by omega, ?_⟩
  intro u P H W D δ τ S w B v hp hh hS hD hw hcap hB hδ hτ hcost hd hv hc
  have hb : 34 ≤ A * (u + 1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200 ^ 4 ≤ P := (show 200 ^ 4 ≤ (2 : ℕ) ^ 34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; omega : 34 ≤ 2 * A * (u + 1))).trans
      hp)
  have hP : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hrow := long_rows hs hp' hH hS hD hw hcap hB hδ hτ hd hv hc
  have hu : A * (u + 1) ≤ 2 * A * (u + 1) := by rw [Nat.mul_assoc]; omega
  have hn : (2 : ℕ) ^ (A * (u + 1)) * P ^ 2 ≤ P * H := by
    rw [show 2 ^ (A * (u + 1)) * P ^ 2 = P * (2 ^ (A * (u + 1)) * P) by ring]
    exact Nat.mul_le_mul_left P ((Nat.mul_le_mul_right P
      (Nat.pow_le_pow_right (by decide) hu)).trans hh)
  rw [Nat.mul_assoc] at hp
  refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hu).trans ?_
  exact hjoin hp hn (padWord_supported B) (padWord_bound hB) hH
    (Nat.le_mul_of_pos_left H hP) le_rfl (hcost.trans hrow)

end Chowla.Witness

end

open scoped BigOperators
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {P H s : ℕ}

theorem joinOrder_ge_two (hs : 2 ≤ s) : 2 ≤ joinOrder s := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  unfold joinOrder
  omega

/-- Long progression branch with the pairing threshold of minimax. -/
theorem long_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2 ^ (C * (u + 1)) ≤ P → 2 ^ (C * (u + 1)) * P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹ : ℝ) ^ u ≤ τ ^ (2 ^ s) * δ →
      Extract.Direct W s H δ τ → 4 * D * δ ≤ η ^ 2 / 4 →
      High W S (P * H) w (joinOrder s) η ((2⁻¹ : ℝ) ^ (C * (u + 1))) := by
  obtain ⟨C, hC, h⟩ := high_long hs
  refine ⟨C, hC, ?_⟩
  intro u P H W D δ τ η S w hp hh hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hp hh hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

/-- First-scale branch with the pairing threshold of minimax. -/
theorem short_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2 ^ (C * (u + 1)) ≤ H → 2 ^ (C * (u + 1) ^ 2) * H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹ : ℝ) ^ u ≤ τ ^ (2 ^ s) * δ →
      Extract.Direct W s (shortLength (orderOffset s) u) δ τ → 4 * D * δ ≤ η ^ 2 / 4 →
      High W S (P * H) w (joinOrder (2 ^ s)) η ((2⁻¹ : ℝ) ^ (C * (u + 1))) := by
  obtain ⟨C, hC, h⟩ := high_short hs
  refine ⟨C, hC, ?_⟩
  intro u P H W D δ τ η S w hh hp hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hh hp hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

end Chowla.Witness
