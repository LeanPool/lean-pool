/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Detection

/-!
# Counts in short intervals of logarithmic displacement

The frequency bounds are uniform over all vertex sets, labels, centers
and auxiliary phases. The center and vertex marks need no size bound.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M Z θ ε c : ℝ} {E : Finset ((ι × ℕ) × (κ × ℕ))}

theorem detectionMain_pos : 0 < detectionMain := by unfold detectionMain; positivity

theorem detectionError_pos : 0 < detectionError := by unfold detectionError; positivity

/-- The arithmetic parameters needed for simultaneous finite tests. -/
structure PrimeQuality (Y Q Z : ℝ) : Prop where
  one_le_Q : 1 ≤ Q
  Q_le_Y : Q ≤ Y
  pos : 0 < ((dyadicPrimes Q).card : ℝ)
  bound : ∀ t : ℝ, |t| ≤ Z →
    ‖primeSum (dyadicPrimes Q) (1 : DirichletCharacter ℂ 1) t‖ ≤
      96 * ((dyadicPrimes Q).card : ℝ) / (1 + |t|) +
        576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)

theorem eventually_primeQuality (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → PrimeQuality Y Q (Y ^ C) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    ((tendsto_dyadic_card hGRH).eventually (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH C hC] with Y hY hYlog hY₀ hprime
  intro Q hQmin hQmax
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ hYlog (show 1 ≤ 44 by decide)
  refine ⟨hYlog.trans hQlog, hQmax, hQ₀ Q (hY₀.trans hQlog), ?_⟩
  intro t ht
  have h₁ : ((1 : ℕ) : ℝ) ≤ Y ^ C := by simpa using Real.one_le_rpow hY hC
  simpa only [primeSum, ite_true] using hprime Q hQmin hQmax 1 h₁ 1 t ht

theorem PrimeQuality.one_le_Y (hp : PrimeQuality Y Q Z) : 1 ≤ Y :=
  hp.one_le_Q.trans hp.Q_le_Y

theorem PrimeQuality.Y_pos (hp : PrimeQuality Y Q Z) : 0 < Y :=
  zero_lt_one.trans_le hp.one_le_Y

theorem PrimeQuality.detect (hp : PrimeQuality Y Q Z) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hL : L.Nonempty) (hF : FrequencyControl m L u Y Z)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (hE : Detected E S T (dyadicPrimes Q) m L θ x y u v w) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (m * (L.card : ℝ)) :=
  detected_count hp.Y_pos hm hS hT (fun _ h => (mem_dyadicPrimes.mp h).2.2.ne_zero)
    hp.pos hL hv hw (shiftBound_of_control hp.one_le_Q hp.Q_le_Y hp.pos hF hp.bound) hE

/-- The displacement of a quadruple of endpoints and labels. -/
def displacement (Y : ℝ) (x : ι → ℝ) (y : κ → ℝ) (e : (ι × ℕ) × (κ × ℕ)) : ℝ :=
  Y * (pairLog y e.2 - pairLog x e.1)

theorem log_near_of_displacement {e : (ι × ℕ) × (κ × ℕ)}
    (hY : 0 < Y) (hm : (m : ℝ) * ε ≤ 64 * Y)
    (hd : |displacement Y x y e - c| ≤ ε) :
    (m : ℝ) * |pairLog x e.1 - pairLog y e.2 - - (c / Y)| ≤ 64 := by
  have hid : Y * (pairLog x e.1 - pairLog y e.2 - - (c / Y)) =
      -(displacement Y x y e - c) := by
    unfold displacement
    field_simp
    ring
  have ht := congrArg abs hid
  rw [abs_mul, abs_of_pos hY, abs_neg] at ht
  rw [← mul_le_mul_iff_of_pos_right hY, mul_assoc, mul_comm _ Y, ht]
  exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans hm

theorem PrimeQuality.short_interval (hp : PrimeQuality Y Q Z) (hZ : Y ^ 2 ≤ Z)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1)
    (hsub : E ⊆ (S ×ˢ dyadicPrimes Q) ×ˢ (T ×ˢ dyadicPrimes Q))
    (hd : ∀ e ∈ E, |displacement Y x y e - c| ≤ ε) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) * ε / Y := by
  obtain ⟨hm, hm₁, hm₂, htime⟩ := grid_control hp.one_le_Y hε₀ hε₁
  have hF : FrequencyControl ⌈Y / ε⌉₊ ({()} : Finset Unit) (fun _ => 0) Y Z := by
    refine ⟨fun k _ l _ z hz => ?_, fun k _ l _ h => (h (Subsingleton.elim _ _)).elim⟩
    simpa [diffTime] using (htime z hz).trans hZ
  have hE : Detected E S T (dyadicPrimes Q) ⌈Y / ε⌉₊ {()} (-(c / Y)) x y
      (fun _ => 0) (fun _ _ => 1) (fun _ _ => 1) := by
    refine ⟨hsub, fun e he => log_near_of_displacement hp.Y_pos
      (hm₂.trans (by linarith [hp.Y_pos])) (hd e he), ?_⟩
    intro e he k hk
    norm_num [markPhase, osc]
  refine (hp.detect hm hS hT (singleton_nonempty ()) hF
    (by intros; simp) (by intros; simp) hE).trans (add_le_add le_rfl ?_)
  simp only [card_singleton, Nat.cast_one, mul_one]
  rw [div_le_div_iff₀ (hp.Y_pos.trans_le hm) hp.Y_pos, mul_assoc _ ε, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hm₁ (mul_nonneg detectionMain_pos.le (by positivity))

end Chowla.PrimeTwist.Spectrum
