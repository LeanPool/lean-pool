/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Approximation
public import LeanPool.OrdinaryChowla.Waves.Budget
public import LeanPool.OrdinaryChowla.Witness.Eventual
public import LeanPool.OrdinaryChowla.Direct.Source
import Mathlib.Tactic.Linarith

/-! # The long-row regime with a small prime scale

Here the constants may depend on a fixed target accuracy and density cap.
The input length only has to be large relative to the prime scale. The
order of the witness is independent of the requested accuracy.
-/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Wave Law Ladder

/-- Predicate on integer words indexed by step and complexity. -/
abbrev TestFamily := ℕ → ℝ → (ℤ → ℂ) → Prop

/-- The interval inverse theorem in the notation used by native niltests. -/
structure InverseFamily (G : TestFamily) : Prop where
  bound : ∀ s q u, G s q u → ∀ i, ‖u i‖ ≤ 1
  inverse : ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p →
    ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C) ^ C))) (G s ((p + C) ^ C))

/-- Geometric comparison at fixed complexity. These hypotheses only
involve complete dyadic prime bands, independently of the strip weights. -/
def SmallLift (W : Waves) (G : TestFamily) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ q : ℝ, 2 ≤ q → ∀ κ : ℝ, 0 < κ →
    ∃ L : ℕ, ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, log H ^ L ≤ (D : ℝ) →
      (↑(2 * D) : ℝ) ≤ root H →
      LiftPairing W (primes D) (D * H) (tests (D * H) (G s q))
        (sparseSize (exp (-q))) (exp (-q) / 20) (exp (-q) / (40 * κ))

variable {A : Source} {s D H : ℕ} {P : Finset ℕ} {δ κ ρ η : ℝ} {G : TestFamily}

theorem strip_sub (hδ : Small δ) (h : Strip D H P δ κ) : P ⊆ primes D := by
  intro p hp
  obtain ⟨hl, hu⟩ := h.range _ hp
  refine mem_primes.mpr ⟨⟨hl.le, ?_⟩, h.prime _ hp⟩
  have hh := hu.trans_le (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ.width_one)
    (Nat.cast_nonneg D))
  rw [Real.rpow_one, mul_comm] at hh
  exact_mod_cast hh

theorem strip_length (h : Strip D H P δ κ) : D ^ 2 ≤ H := by
  have hD : 1 ≤ (D : ℝ) := by exact_mod_cast h.pos
  have h' : (D : ℝ) ≤ root H :=
    (Nat.cast_le.mpr (show D ≤ 2 * D by omega)).trans h.small
  have he := (pow_le_pow_left₀ (Nat.cast_nonneg D) h' 2).trans
    (pow_le_pow_right₀ (hD.trans h') (by decide : 2 ≤ 100))
  rw [root_pow] at he
  exact_mod_cast he

theorem fixed_direct (hA : Direct.SourceBounds s A) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, 0 < m →
      Extract.Direct A.integer (s + 1) m (η ^ 2 / (16 * κ)) t := by
  obtain ⟨C, _, hd⟩ := hA.direct
  let d := η ^ 2 / (16 * κ)
  let p := max (C : ℝ) (-log d)
  have he : exp (-p) ≤ d :=
    (exp_le_exp.mpr (neg_le.mp (le_max_right (C : ℝ) (-log d)))).trans_eq
      (exp_log (by unfold d; positivity))
  exact ⟨_, exp_pos _, fun m hm F U hF hU hc =>
    hd p (le_max_left _ _) m hm F U hF hU (he.trans hc)⟩

theorem InverseFamily.fixed (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) (hρ : 0 < ρ) :
    ∃ q : ℝ, 2 ≤ q ∧ ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (ρ / 2) (exp (-q)) (G (k - 1) q) := by
  obtain ⟨C, hC, hi⟩ := h.inverse (k - 1) (by omega)
  let p := max 2 (-log (ρ / 2))
  have hp : 2 ≤ p := le_max_left _ _
  have hq : 2 ≤ (p + C) ^ C :=
    (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg C))).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) C]) (by omega))
  have he : exp (-p) ≤ ρ / 2 := by
    refine (exp_le_exp.mpr ?_).trans_eq (exp_log (by positivity))
    have hh : -log (ρ / 2) ≤ p := le_max_right _ _
    linarith
  refine ⟨_, hq, ?_⟩
  intro N hN f hf hg
  have hu := hi p hp N hN
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
  exact hu f hf (he.trans_lt hg)

/-- The uniform threshold for D from high-order extraction is absorbed
by increasing the logarithmic exponent by one. -/
theorem small_approx (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G) (hlift : SmallLift A.system G) :
    SmallApprox A.system := by
  intro δ hδ κ hκ
  let η := exp (-z δ)
  have hη : 0 < η := exp_pos _
  obtain ⟨t, ht, hd⟩ := fixed_direct hA hκ hη
  obtain ⟨ρ, C, hρ, hC, hhigh⟩ := Chowla.Witness.eventual_long (Nat.succ_pos s) hκ hη ht
  have hk := Chowla.Witness.joinOrder_ge_two (show 2 ≤ s + 1 by omega)
  obtain ⟨q, hq, hi⟩ := hinv.fixed hk hρ
  obtain ⟨L, hl⟩ := hlift (Chowla.Witness.joinOrder (s + 1) - 1) (by omega) q hq κ hκ
  refine ⟨L + 1, ?_⟩
  have htend : Tendsto (fun H : ℕ => log H) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hl, htend.eventually_ge_atTop C] with H hH hh hlog
  intro D hD P hP
  have hC' : (1 : ℝ) ≤ log H := (show 1 ≤ (C : ℝ) by exact_mod_cast hC).trans hlog
  have hp : C ≤ D := Nat.cast_le.mp <|
    hlog.trans ((le_self_pow₀ hC' (Nat.succ_ne_zero L)).trans hD)
  have hsub := strip_sub hδ hP
  have hcap (p : P) : ((primes D).card : ℝ) * reciprocal P p ≤ κ :=
    (mul_comm _ _).trans_le (hP.cap p p.property)
  have hhigh' := hhigh D H hp (strip_length hP) A.integer hd P hsub (reciprocal P)
    (fun _ => Band.weight_nonneg _ _) hcap
  have hN : 0 < D * H := Nat.mul_pos hP.pos (by omega)
  intro K hK
  refine calibrated hP.nonempty hsub hP.prime ?_ A.relative hcap hκ (exp_pos (-q))
    (tests_bound (hinv.bound (Chowla.Witness.joinOrder (s + 1) - 1) q)) (hhigh'.witness ?_) ?_ hK
  · intro p hp
    exact (mem_primes.mp (hsub hp)).1.2.le.trans
      ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))
  · exact fun f hf hg => hi _ hN f hf ((half_lt_self hρ).trans_le hg)
  · exact hh D ((pow_le_pow_right₀ hC' (Nat.le_succ L)).trans hD) hP.small

end Chowla.Minimax
