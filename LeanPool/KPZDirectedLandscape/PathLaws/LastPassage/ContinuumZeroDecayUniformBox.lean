/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumZeroDecayNetProbability
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumZeroDecayNearbyRandomConstant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumZeroDecayInterpolation
import Mathlib.Tactic

/-! # Continuum zero decay uniform box -/

@[expose] public section

open MeasureTheory

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

/-- DOV `P:zero-decay`, Proposition 10.6: the uniform box estimate from the
supplied one-point tail `T:TW-airy` and compact modulus `E:Ku1` from `P:mod-land`.
The net estimate `E:L-bd-Z` is produced by `zeroDecay_net_random_constant`, and
the nearby-pair estimate `E:L-bd` by `zeroDecay_nearby_random_constant`;
`zeroDecay_interpolation` combines them into the uniform box estimate. -/
theorem zeroDecay_uniform_box (A₀ a₀ : ℝ) (hA₀ : 0 < A₀) (ha₀ : 0 < a₀) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (b : ℝ), 2 ≤ b →
        ∀ (F : Ω → X → ℝ) (Ck : ℕ → Ω → ℝ),
        (∀ p, Measurable (fun ω => F ω p)) →
        (∀ p, ∀ m : ℝ, 0 < m →
          μ.real {ω | m * (p.val 3 - p.val 2) ^ ((1 : ℝ) / 3) < |F ω p|} ≤
            A₀ * Real.exp (-a₀ * m ^ ((3 : ℝ) / 2))) →
        (∀ n, Measurable (Ck n)) → (∀ n ω, 0 ≤ Ck n ω) →
        (∀ n (m : ℝ), 0 < m →
          μ.real {ω | m < Ck n ω} ≤
            A₀ * b ^ 10 * (2 : ℝ) ^ (6 * (n + 1)) *
              Real.exp (-a₀ * m ^ ((3 : ℝ) / 2))) →
        (∀ n, ∀ᵐ ω ∂μ, ∀ p q, (∀ i, |p.val i| ≤ b) → (∀ i, |q.val i| ≤ b) →
          ((2 : ℝ) ^ (n + 1))⁻¹ ≤ p.val 3 - p.val 2 →
          ((2 : ℝ) ^ (n + 1))⁻¹ ≤ q.val 3 - q.val 2 →
          0 < ‖p.val - q.val‖ →
          ‖p.val - q.val‖ ≤ (((2 : ℝ) ^ (n + 1))⁻¹) ^ 3 / b ^ 3 →
          |F ω p - F ω q| ≤ Ck n ω * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
            (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3)) →
        ∃ H : Ω → ℝ, Measurable H ∧ (∀ ω, 0 ≤ H ω) ∧
          (∀ m : ℝ, 0 < m → μ.real {ω | m < H ω} ≤
            C * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) ∧
          ∀ᵐ ω ∂μ, ∀ p, (∀ i, |p.val i| ≤ b) →
            |F ω p| ≤ H ω * (p.val 3 - p.val 2) ^ ((1 : ℝ) / 3) *
              (Real.log (4 * b / (p.val 3 - p.val 2))) ^ ((4 : ℝ) / 3) := by
  obtain ⟨Cn, dn, hCn, hdn, hnetProvider⟩ :=
    zeroDecay_net_random_constant (9 ^ 4) 32 A₀ a₀ (by positivity) (by norm_num) hA₀ ha₀
  obtain ⟨Cp, dp, hCp, hdp, hpairProvider⟩ :=
    zeroDecay_nearby_random_constant A₀ a₀ hA₀.le ha₀
  obtain ⟨K, hK, hinterpolate⟩ := zeroDecay_interpolation
  let C := Cn + Cp
  let a := min dn dp / (2 * K) ^ ((3 : ℝ) / 2)
  have hC : 0 < C := add_pos hCn hCp
  have ha : 0 < a := div_pos (lt_min hdn hdp) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨C, a, hC, ha, ?_⟩
  intro Ω _ μ _ b hb F Ck hFmeas hFtail hCmeas hCnonneg hCtail hnear
  let E (n : ℕ) := ↥(zeroDecayNet b (n + 1))
  let dur (n : ℕ) (p : E n) := p.val.val 3 - p.val.val 2
  let G (n : ℕ) (p : E n) (ω : Ω) := F ω p.val
  -- Use the finite-net count at the shifted level, converting its exponent to ℝ.
  have hcard (n : ℕ) : (Fintype.card (E n) : ℝ) ≤
      9 ^ 4 * b ^ 16 * (2 : ℝ) ^ (12 * ((n : ℝ) + 1)) := by
    have hraw := zeroDecayNet_card_le hb (n + 1)
    have hexp : ((12 * (n + 1) : ℕ) : ℝ) = 12 * ((n : ℝ) + 1) := by
      push_cast
      ring
    have hpow : (2 : ℝ) ^ (12 * (n + 1) : ℕ) =
        (2 : ℝ) ^ (12 * ((n : ℝ) + 1)) := by
      rw [← hexp, Real.rpow_natCast]
    simpa only [E, Fintype.card_coe, hpow] using hraw
  -- Net membership gives the level bounds; the box bounds give duration ≤ 2b.
  have hdur (n : ℕ) (p : E n) :
      (2 : ℝ) ^ (-((n : ℝ) + 1)) ≤ dur n p ∧
      dur n p ≤ 32 * b * (2 : ℝ) ^ (-((n : ℝ) + 1)) ∧ dur n p ≤ 2 * b := by
    have hp := (mem_zeroDecayNet hb (n + 1) p.val).mp p.property
    have hpow : zeroDecayScale (n + 1) = (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
      calc
        zeroDecayScale (n + 1) = ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)))⁻¹ := by
          rw [zeroDecayScale, Real.rpow_natCast]
        _ = (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
          rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by norm_num)]
    have ht₀ : -b ≤ p.val.val 2 := (abs_le.mp (hp.1 2)).1
    have ht₁ : p.val.val 3 ≤ b := (abs_le.mp (hp.1 3)).2
    have hbox : dur n p ≤ 2 * b := by
      dsimp [dur]
      linarith
    rw [← hpow]
    exact ⟨hp.2.1, hp.2.2.1, hbox⟩
  have hGmeas (n : ℕ) (p : E n) : Measurable (G n p) := hFmeas p.val
  have hGtail (n : ℕ) (p : E n) (u : ℝ) (hu : 0 < u) :
      μ.real {ω | u * (dur n p) ^ ((1 : ℝ) / 3) < |G n p ω|} ≤
        A₀ * Real.exp (-a₀ * u ^ ((3 : ℝ) / 2)) := by
    simpa only [G, dur] using hFtail p.val u hu
  obtain ⟨Anet, hAnetMeas, hAnetNonneg, hAnetBound, hAnetTail⟩ :=
    hnetProvider μ b hb E dur G hcard hdur hGmeas hGtail
  obtain ⟨Apair, hApairMeas, hApairNonneg, hApairTail, hApairBound⟩ :=
    hpairProvider μ b hb F Ck hCmeas hCnonneg hCtail hnear
  -- Combine the two constants on the same probability space.
  let H := fun ω => K * (Anet ω + Apair ω)
  refine ⟨H, measurable_const.mul (hAnetMeas.add hApairMeas),
    fun ω => mul_nonneg hK.le (add_nonneg (hAnetNonneg ω) (hApairNonneg ω)), ?_, ?_⟩
  · intro m hm
    have hnetThreshold : 0 < m / (2 * K) := div_pos hm (by positivity)
    -- If neither constant exceeds the common threshold, their sum is small.
    have hevent : {ω | m < H ω} ⊆
        {ω | m / (2 * K) < Anet ω} ∪ {ω | m / (2 * K) < Apair ω} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      dsimp [H] at hω
      by_contra hn
      push Not at hn
      have hden : 0 < 2 * K := by positivity
      have hcleared : (Anet ω + Apair ω) * (2 * K) ≤ m + m := by
        have h₁ := (le_div_iff₀ hden).mp hn.1
        have h₂ := (le_div_iff₀ hden).mp hn.2
        nlinarith
      nlinarith
    calc
      μ.real {ω | m < H ω} ≤ _ :=
        measureReal_mono hevent
      _ ≤ Cn * b ^ 12 * Real.exp (-dn * (m / (2 * K)) ^ ((3 : ℝ) / 2)) +
          Cp * Real.exp (-dp * (m / (2 * K)) ^ ((3 : ℝ) / 2)) := by
        calc
          _ ≤ μ.real {ω | m / (2 * K) < Anet ω} +
              μ.real {ω | m / (2 * K) < Apair ω} := by
                exact measureReal_union_le _ _
          _ ≤ _ := add_le_add (hAnetTail _ hnetThreshold) (hApairTail _ hnetThreshold)
      _ ≤ C * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2)) := by
        have hbpow : 1 ≤ b ^ (12 : ℕ) := one_le_pow₀ (by linarith)
        -- The minimum rate controls both tails after scaling the threshold.
        have hrate (d : ℝ) (hd : min dn dp ≤ d) :
            -d * (m / (2 * K)) ^ ((3 : ℝ) / 2) ≤ -a * m ^ ((3 : ℝ) / 2) := by
          rw [Real.div_rpow hm.le (by positivity : 0 ≤ 2 * K)]
          dsimp [a]
          calc
            -d * (m ^ ((3 : ℝ) / 2) / (2 * K) ^ ((3 : ℝ) / 2)) ≤
                -(min dn dp) * (m ^ ((3 : ℝ) / 2) / (2 * K) ^ ((3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (neg_le_neg hd)
                (div_nonneg (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg (by positivity) _))
            _ = -(min dn dp / (2 * K) ^ ((3 : ℝ) / 2)) * m ^ ((3 : ℝ) / 2) := by ring
        calc
          _ ≤ Cn * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2)) +
              Cp * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2)) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (hrate dn (min_le_left _ _)))
                (mul_nonneg hCn.le (pow_nonneg (by linarith : 0 ≤ b) _))
            · calc
                Cp * Real.exp (-dp * (m / (2 * K)) ^ ((3 : ℝ) / 2)) ≤
                    Cp * Real.exp (-a * m ^ ((3 : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr (hrate dp (min_le_right _ _))) hCp.le
                _ ≤ Cp * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2)) := by
                  have hcoef : Cp ≤ Cp * b ^ (12 : ℕ) := by
                    nlinarith [mul_nonneg hCp.le (sub_nonneg.mpr hbpow)]
                  exact mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
          _ = _ := by dsimp [C]; ring
  · -- Interpolate on the intersection of the two conull events.
    filter_upwards [hAnetBound, hApairBound] with ω hnet hpair
    intro p hp
    have hcentered : ∀ k : ℕ, 1 ≤ k → ∀ q ∈ zeroDecayNet b k,
        |F ω q| ≤ Anet ω * (q.val 3 - q.val 2) ^ ((1 : ℝ) / 3) *
          (Real.log (4 * b / (q.val 3 - q.val 2))) ^ ((2 : ℝ) / 3) := by
      intro k hk q hq
      have hk' : (k - 1) + 1 = k := by omega
      let q' : ↥(zeroDecayNet b ((k - 1) + 1)) := ⟨q, by simpa [hk'] using hq⟩
      have hqbound := hnet (k - 1) q'
      simpa [G, dur, q', hk'] using hqbound
    have hpair' := fun p q hp' hq' hδ hnear' => hpair p q hp' hq' hδ hnear'
    have := hinterpolate b (Anet ω) (Apair ω) hb (hAnetNonneg ω) (hApairNonneg ω)
      (F ω) hcentered hpair' p hp
    simpa [H] using this

end PathLaws.DL
