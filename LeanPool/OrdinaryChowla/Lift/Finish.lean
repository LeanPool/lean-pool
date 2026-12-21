/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.Lift.Height
public import LeanPool.OrdinaryChowla.Lift.PrimeScale
public import LeanPool.OrdinaryChowla.Lift.Loss

/-! # Applying both mixing estimates to the last surviving graph -/

@[expose] public section

namespace Chowla.Lift

open Finset Filter Chowla.Paths
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {E G : Edges α}
  {X φ ψ : α → ℝ} {P : Finset ℕ} {U W : Finset α} {V : ℕ → Finset α}
  {Y Q H t D σ β : ℝ} {k m : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem Synchronized.larger (h : Synchronized G U X φ P k Y Q H t D σ)
    (hle : G ≤ E) (hu : U ⊆ W) : Synchronized E W X φ P k Y Q H t D σ := by
  obtain ⟨S, b, z, hb, hB, hS, hc, hz, hφ⟩ := h
  refine ⟨S, b, z, hb, hB, hS.trans hu, hc.trans ?_, hz, hφ⟩
  exact Nat.cast_le.mpr (sum_le_sum fun x _ => sum_le_sum fun y _ => card_le_card (hle x y))

theorem left_reserve (h : Design (1 / Y) (kernel Y P E) U W V t D σ β)
    (hy : 0 < Y) (ht : t ≤ 1) (hs : 24 * σ ≤ t ^ 3) :
    U ⊆ V 4 ∧ D / 2 * Y + 2 * (σ * Y) ≤ U.card := by
  have ht0 := h.dpos.le.trans h.small
  have hl : t ^ 3 ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht0 ht (show 1 ≤ 3 by decide)
  have hle : D / 2 + 2 * σ ≤ t := by linarith [h.small]
  refine ⟨?_, ?_⟩
  · apply subset_trans _ (h.nested (Nat.zero_le 4))
    rw [h.start]
    exact subset_union_left
  rw [← mul_assoc, ← add_mul]
  exact (mul_le_mul_of_nonneg_right hle hy.le).trans ((mass_ge hy).mp h.left)

/-- All remaining quantitative data at the terminal height. -/
structure LastScale (Y Q : ℝ) (P : Finset ℕ) (k : ℕ) : Prop where
  scale : Scale Y Q P.card
  exponent_small : 16 * (exponent k : ℝ) ≤ Real.log Y
  wide : 2 * width k ≤ Y
  loss : MixingSize P.card k

theorem LastScale.apply (h : LastScale Y Q P k) (hk : 0 < k)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hφ : Phase E ψ k (1 / (10 * (m * H)))) (hm : Q ^ (rounds Y) ≤ (m : ℝ))
    (hψ : ∀ x, Near (m * ψ x - φ x) 0)
    (hd : Design (1 / Y) (kernel Y P E) U W V t D σ β)
    (ht : t ≤ 1) (hs : 24 * σ ≤ t ^ 3) (hσ : 0 < σ) (hβ : 0 < β)
    (hD : (P.card : ℝ) ^ (-(1 : ℝ) / 10) ≤ D / 2)
    (htwist : TwistedMix E (V 4) P k (Y ^ (exponent k)) (residueError P.card) (residueCost k))
    (hspace : SpatialMix E (V 4) X P Y Q (width k) (locationError (width k) P.card) locationCost) :
    Synchronized E (V 4) X φ P k Y Q (1 / (10 * H)) (maxDen k (D / 2))
      (errorBound k (D / 2)) (retained k (D / 2)) := by
  have hy := hp.ypos
  have hm' := (pow_pos hp.qpos (rounds Y)).trans_le hm
  have hH' := zero_lt_one.trans_le hH
  have hP := Nat.cast_pos.mp h.scale.npos
  obtain ⟨hu, hU⟩ := left_reserve hd hy ht hs
  have hd' : 0 < D / 2 := half_pos hd.dpos
  have hmin (x) (hx : x ∈ V 4) : D / 2 * (P.card : ℝ) ^ 2 ≤ (row E (V 4) x).card :=
    (mul_le_mul_of_nonneg_right (half_le_self hd.dpos.le) (sq_nonneg _)).trans
      (design_minimum hy hP hd x hx)
  have hwalk := h.scale.walk_size _ (hp.card_bound (V 4))
  have hfinal := hp.high_lift hk hP hφ (by positivity)
    (fun x hx => h.scale.degree hD (hmin x hx)) hwalk
    (h.scale.power_bound k) (h.scale.small_error h.exponent_small hm hH)
    hd' hmin (design_reaches hy hP hβ hd) hu hU (by positivity)
    (h.scale.factors hD h.exponent_small) htwist (h.loss.residue_le hD)
    (maxDen_pos hk hd') le_rfl (h.loss.den_lt h.scale hD)
    h.wide locationCost_pos.le (h.loss.location_le h.scale hk hD) hspace
  have hret := hfinal.return_scale (fun x _ => hψ x)
  rw [show (m : ℝ) * (1 / (10 * (m * H))) = 1 / (10 * H) by field_simp] at hret
  exact hret

/-- Terminal statement including its coefficient and denominator constants. -/
def Terminal (Y Q : ℝ) (P : Finset ℕ) (k : ℕ) : Prop :=
  ∀ {α : Type*} [Fintype α] [DecidableEq α] {E : Edges α} {X φ ψ : α → ℝ}
    {U W : Finset α} {V : ℕ → Finset α} {H t D σ β : ℝ} {m : ℕ},
    Positions E X P Y Q → 1 ≤ H →
    Phase E ψ k (1 / (10 * (m * H))) → Q ^ (rounds Y) ≤ (m : ℝ) →
    (∀ x, Near (m * ψ x - φ x) 0) →
    Design (1 / Y) (kernel Y P E) U W V t D σ β →
    t ≤ 1 → 24 * σ ≤ t ^ 3 → 0 < σ → 0 < β → (P.card : ℝ) ^ (-(1 : ℝ) / 10) ≤ D / 2 →
    Synchronized E (V 4) X φ P k Y Q (1 / (10 * H)) (maxDen k (D / 2))
      (errorBound k (D / 2)) (retained k (D / 2))

open ErdosGRH Chowla.PrimeTwist

theorem eventually_terminal (hGRH : GRH.DirichletLNonvanishingRightOfHalf) (hk : 0 < k) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      Terminal Y Q (dyadicPrimes Q) k := by
  filter_upwards [eventually_scale hGRH,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 * (exponent k : ℝ))),
    eventually_ge_atTop (2 * width k),
    eventually_counts hGRH (eventually_mixing_size k),
    eventually_twisted hGRH (exponent k) (Nat.cast_nonneg _),
    eventually_spatial hGRH] with Y hs hex hw hm htw hsp
  intro Q hq hu α inst dec E X φ ψ U W V H t D σ β m hp hH hφ hl hψ hd ht hs' hσ hβ hD
  have hlast : LastScale Y Q (dyadicPrimes Q) k := ⟨hs Q hq hu, hex, hw, hm Q hq hu⟩
  have hQ := hlast.scale
  have hN := Nat.cast_pos.mp hQ.npos
  refine hlast.apply hk hp hH hφ hl hψ hd ht hs' hσ hβ hD ?_ ?_
  · have hh := htw Q hQ.lower hQ.upper hN E X hp (V 4) k hk
    rw [Real.rpow_natCast] at hh
    exact hh
  exact hsp Q hQ.lower hQ.upper hN E X hp (V 4) (width k) (by unfold width cost; positivity)

end
end Chowla.Lift
