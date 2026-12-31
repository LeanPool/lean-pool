/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.DensityTest

/-! `ratiop#step4`. Differentiation along the records. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ENNReal

namespace PLaplace.Paper.ratiop

variable {n : ℕ} {Q Q' : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} {hp : 2 < p} {hpn : p < n}
  {b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {I : ℕ} {hI : 2 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q}
  {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
  {v₁ v₂ : (Fin n → ℝ) → ℝ} {H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)}
  {u₁ u₂ : (Fin n → ℝ) → EReal} {cStar : ℝ} {m : Radon.LocalSigned Q}

private theorem mass_compare {μ σ : Measure Q'} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (x : Q') (r c : ℝ) :
    ballMass σ x r ≤ ballMass (σ + ENNReal.ofReal c • μ) x r := by
  unfold ballMass
  rw [measureReal_def, measureReal_def, add_apply, smul_apply, smul_eq_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _))]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- `ratiop#step4`. For any admissible flux exponent,
comparison with the moving mean at the record radii forces the full density of
the half-parameter marginal to vanish almost everywhere. -/
theorem step4
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval)}
    (hPi : ∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
        cStar hset A E hAE
      N N.property (Pi N))
    {s : ℕ → Set.Ici (1 : ℝ)} (hs : Tendsto s atTop atTop)
    {P : Measure (↥Q' × unitInterval)} [IsLocallyFiniteMeasure P]
    (hv : ∀ φ : C_c(↥Q' × unitInterval, ℝ),
      Tendsto (fun j => ∫ z, φ z ∂Pi (s j)) atTop (𝓝 (∫ z, φ z ∂P)))
    (q : ℝ) (hq : 1 < q) (hqn : q < (n : ℝ) / ((n : ℝ) - 1)) :
    marginal P (ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) = 0 := by
  let μ := localMass hset m
  let σ := marginal P (ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))
  obtain ⟨_, _, hub, hj, _, hμ, _⟩ := step3 hset hAE hm hpol hPi hs hv
  obtain ⟨ν, Λ, _, _, hb, _⟩ := id hAE
  obtain ⟨κ, θ, hκ, hθ, hθ', C, hc⟩ := record_density n p hp hpn ν Λ
  obtain ⟨hC, htyp⟩ := hc q hq hqn
  obtain ⟨_, _, _, hσ, f, _, _, he, hd⟩ := htyp hset hAE hm hpol hb P hub
  have : IsFiniteMeasure (ENNReal.ofReal (2 ^ (p - 1)) • μ) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hσ
  rw [← he]
  suffices h : (fun x => ENNReal.ofReal (f x)) =ᵐ[μ] 0 by
    exact (withDensity_congr_ae h).trans withDensity_zero
  filter_upwards [hd] with x hx
  obtain ⟨hM, hd₁, hd₂, R, hR, ha, h26, hinf, hrec⟩ := hx
  let records := {k | IsRecordRadius Q m p hp hpn
    ⟨x, hset.closure_subset (subset_closure x.property)⟩ R hR ha κ hκ θ hθ hθ' k}
  let l := (atTop : Filter ℕ) ⊓ 𝓟 records
  have : l.NeBot := frequently_mem_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr hinf)
  let r := fun k : ℕ => θ ^ k * R
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have hθ1 : θ < 1 := by linarith
  have hr0 : Tendsto r l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall hr⟩
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1).mul_const R
    rw [zero_mul] at hh
    exact hh.mono_left inf_le_left
  have hsml (k : ℕ) : (euclidBall (x : Fin n → ℝ) (26 * r k) : Set (Fin n → ℝ)) ⊆
      (Q' : Set (Fin n → ℝ)) := by
    have hle : r k ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ1.le)
    exact fun y hy => h26 (show len (y - (x : Fin n → ℝ)) ≤ 26 * R from
      le_trans (show len (y - (x : Fin n → ℝ)) < 26 * r k from hy).le (by linarith))
  have hlim := (density_test hset hAE hm hpol hPi hs hv q κ θ (C q) hq hqn hC x l r hr0
    hM hd₁ (by filter_upwards [hrec] with k hk; exact ⟨hsml k, hk⟩)).2
  have hzero : Tendsto (fun k => ballMass σ x (r k) / ballMass μ x (r k)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun k => div_nonneg ENNReal.toReal_nonneg (hM _ (hr k)).le) ?_
    filter_upwards with k
    apply div_le_div_of_nonneg_right _ (hM _ (hr k)).le
    rw [(hj _).2]
    exact mass_compare x (r k) _
  have hf : f x = 0 := tendsto_nhds_unique (hd₂.comp hr0) hzero
  exact (congrArg ENNReal.ofReal hf).trans ENNReal.ofReal_zero

end PLaplace.Paper.ratiop

end
