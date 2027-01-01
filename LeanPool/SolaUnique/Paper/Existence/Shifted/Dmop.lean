/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Lift2
public import LeanPool.SolaUnique.Paper.Prelim.DMOPStructure
public import LeanPool.SolaUnique.Frozen.Definitions
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Split
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail

/-! # Shifted: Dmop -/

public section

open MeasureTheory

namespace PLaplace.Paper

private theorem shift_len_rpow_le {n : ℕ} (d z : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    len (d + z) ^ r ≤ 2 ^ r * (len d ^ r + len z ^ r) := by
  have hadd : len (d + z) ≤ len d + len z := by
    simpa only [← norm_toLp_eq_len, WithLp.toLp_add] using
      norm_add_le (WithLp.toLp 2 d) (WithLp.toLp 2 z)
  have hmax : len d + len z ≤ 2 * max (len d) (len z) := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hm : 0 ≤ max (len d) (len z) := (len_nonneg d).trans (le_max_left _ _)
  calc
    _ ≤ (2 * max (len d) (len z)) ^ r :=
      Real.rpow_le_rpow (len_nonneg _) (hadd.trans hmax) hr
    _ = 2 ^ r * (max (len d) (len z)) ^ r := Real.mul_rpow (by norm_num) hm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total (len d) (len z) with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (len_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (len_nonneg _) _)

/-- `lem:shifted#dmop`. The field shifted by the energy
lift satisfies (DMOP-structure) with the original coercivity constant and a growth constant
depending only on `p, Λ`. It vanishes at zero and the shifted Dirichlet problem has a DMOP
renormalized solution. -/
theorem lem_shifted.dmop (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (Λ : ℝ) :
    ∃ Λ₀ : ℝ, ∀ {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
      (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
      (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
      (hpn : p < n) (ν : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
      (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_ha : IsCaratheodory Ω a)
      (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
      (g : TraceSpace Ω hΩb hΩL p) (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
      (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (u₀ : SobolevSpace Ω p) (_hu₀g : Submodule.Quotient.mk u₀ = g)
      (_hu₀ : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
          ℒ φ)
      (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_ha₀ : IsEnergyLiftShift a u₀ a₀),
      SatisfiesDMOPStructure Ω p hp hpn a₀ ν Λ₀
        (fun x => 1 + len (WithLp.ofLp (u₀.grad x)) ^ (p - 1)) ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a₀ x 0 = 0) ∧
      ∃ v : (Fin n → ℝ) → ℝ, IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v := by
  let C : ℝ := 2 ^ (p - 1)
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  refine ⟨Λ * (2 + C), ?_⟩
  intro n Ω hΩb _ hΩL hpn ν hν hνΛ a ha hgrowth g ℒ μ u₀ hu₀g hu₀ a₀ ha₀
  let ρ := volume.restrict (Ω : Set (Fin n → ℝ))
  let D : (Fin n → ℝ) → (Fin n → ℝ) := fun x => WithLp.ofLp (u₀.grad x)
  let κ : (Fin n → ℝ) → ℝ := fun x => 1 + len (D x) ^ (p - 1)
  have hp₁ : 1 < p := by linarith
  have hr : 0 < p - 1 := sub_pos.mpr hp₁
  have hΛ : 0 < Λ := hν.trans hνΛ
  have hνΛ₀ : ν ≤ Λ * (2 + C) := hνΛ.le.trans
    (le_mul_of_one_le_right hΛ.le (by linarith))
  have hs : ∀ᵐ x ∂ρ, ∀ z, a₀ x z = a x (D x + z) - a x (D x) :=
    ha₀ D Filter.EventuallyEq.rfl
  have hzero : ∀ᵐ x ∂ρ, a₀ x 0 = 0 := hs.mono fun x hx => by rw [hx, add_zero, sub_self]
  have hD : AEStronglyMeasurable D ρ :=
    (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u₀.grad)
  have hcar : IsCaratheodory Ω a₀ := by
    refine ⟨fun z => ?_, ?_⟩
    · have hz : AEStronglyMeasurable (fun x => D x + z) ρ :=
        hD.add (aestronglyMeasurable_const (b := z))
      have h₁ := aestronglyMeasurable_caratheodory_comp ha hz
      have h₂ := aestronglyMeasurable_caratheodory_comp ha hD
      exact ((h₁.sub h₂).congr (hs.mono fun x hx => (hx z).symm)).aemeasurable
    · filter_upwards [hs, ha.2] with x hx hcont
      rw [funext hx]
      exact (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hκ : MemLp κ (ENNReal.ofReal (p / (p - 1))) ρ := by
    let : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hpow := (Lp.memLp u₀.grad).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr.le, ← ENNReal.ofReal_div_of_pos hr] at hpow
    have hsum : MemLp (fun x => 1 + ‖u₀.grad x‖ ^ (p - 1))
        (ENNReal.ofReal (p / (p - 1))) ρ := (memLp_const (1 : ℝ)).add hpow
    simpa only [κ, D, norm_ofLp_eq_len] using hsum
  have hfield : ∀ᵐ x ∂ρ, 0 ≤ κ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a₀ x z) z ∧
        len (a₀ x z) ≤ Λ * (2 + C) * (κ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a₀ x z - a₀ x y) (z - y) := by
    filter_upwards [hgrowth, hs] with x hx hshift
    have hpowd := Real.rpow_nonneg (len_nonneg (D x)) (p - 1)
    refine ⟨by dsimp [κ]; positivity, fun z => ⟨?_, ?_⟩, fun z y hzy => ?_⟩
    · have h := (hx 0 (D x + z) (D x)).2
      rw [show D x + z - D x = z by abel] at h
      rwa [hshift]
    · have htriangle : len (a x (D x + z) - a x (D x)) ≤
          len (a x (D x + z)) + len (a x (D x)) := by
        simpa only [← norm_toLp_eq_len, WithLp.toLp_sub] using
          norm_sub_le (WithLp.toLp 2 (a x (D x + z))) (WithLp.toLp 2 (a x (D x)))
      have hpow := shift_len_rpow_le (D x) z hr.le
      have hpowz := Real.rpow_nonneg (len_nonneg z) (p - 1)
      calc
        len (a₀ x z) ≤ len (a x (D x + z)) + len (a x (D x)) := by rwa [hshift]
        _ ≤ Λ * (1 + len (D x + z) ^ (p - 1)) + Λ * (1 + len (D x) ^ (p - 1)) :=
          add_le_add (hx _ 0 0).1 (hx _ 0 0).1
        _ = Λ * (2 + len (D x + z) ^ (p - 1) + len (D x) ^ (p - 1)) := by ring
        _ ≤ Λ * ((2 + C) * (κ x + len z ^ (p - 1))) := by
          apply mul_le_mul_of_nonneg_left _ hΛ.le
          change _ ≤ (2 + C) * (1 + len (D x) ^ (p - 1) + len z ^ (p - 1))
          nlinarith
        _ = _ := by ring
    · have h := (hx 0 (D x + z) (D x + y)).2
      rw [show D x + z - (D x + y) = z - y by abel] at h
      rw [hshift z, hshift y, sub_sub_sub_cancel_right]
      have hlen : 0 < len (z - y) := by
        rw [len_eq_euclideanNorm, norm_pos_iff]
        exact fun hz => (sub_ne_zero.mpr hzy) (WithLp.toLp_injective 2 hz)
      exact (mul_pos hν (Real.rpow_pos_of_pos hlen _)).trans_le h
  refine ⟨⟨hcar, hν, hνΛ₀, hκ, hfield⟩, hzero, ?_⟩
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  obtain ⟨⟨μd, μp, μm⟩, hdec, -⟩ := DMOP.existsUnique_capSplit hn Ω hΩb p hp₁ μ
  obtain ⟨v, G, U, hrep, hmom, hid⟩ :=
    DMOP.exists_isTail hn Ω hΩb p hp₁ hpn.le a₀ ν (Λ * (2 + C)) κ
      hcar hν (hν.trans_le hνΛ₀) hκ hfield μ μd μp μm hdec
  refine ⟨v, hcar, ⟨ν, _, κ, hν, hνΛ₀, hκ, hfield⟩, hrep.1,
    G, μd, μp, μm, hdec, ?_, hmom, ?_⟩
  · intro k hk
    obtain ⟨z, hz, hzval, hzgrad, -⟩ := hrep.2.2.2.2 k hk
    exact ⟨z, hz, hzval, hzgrad⟩
  · intro w hw hwb k r wp wm hk hr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt hwt
    exact hid w hw hwb k r wp wm hk hr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt hwt.1 hwt.2.1

end PLaplace.Paper
