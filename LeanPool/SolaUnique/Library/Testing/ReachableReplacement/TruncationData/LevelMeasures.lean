/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.HeightEstimates
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
public import LeanPool.SolaUnique.Library.Common.Sobolev.CarrierMeasures
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual

/-!
# Uniform height bounds and level measures

Compare adjacent height estimates to bound the level functionals uniformly.
Represent them by measures and construct the dual flux data.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty

namespace PLaplace.Testing

variable {n : ℕ}

/-- The truncations of the solutions at a height, with a bound on their gradients. -/
theorem RR4_trunc_seq {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {a₀ : (Fin n → ℝ) → ℝ} (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (h : ℝ) (hh : 0 < h) :
    ∃ Z : ℕ → zeroTraceSubspace Ω p,
      (∀ j, IsTruncationOf h hh (v j : SobolevSpace Ω p) (Z j : SobolevSpace Ω p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖(Z j : SobolevSpace Ω p).grad‖ ≤ C := by
  choose z hz using fun j => (exists_truncation h hh (v j : SobolevSpace Ω p)).exists
  let Z : ℕ → zeroTraceSubspace Ω p := fun j => ⟨z j,
      RR4_truncW_mem_zero h hh (v j).property (hz j)⟩
  obtain ⟨T, -, C, hC⟩ := RR4_trunc_limit hΩ hp a hc₀ ha₀ hcoer u v g F hgi hM hFm hv hlim h hh
  have hCg : ∀ j, ‖(Z j : SobolevSpace Ω p).grad‖ ≤ C := fun j =>
    (WithLp.norm_snd_le _ ((Z j : SobolevSpace Ω p) : WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ)))))).trans ((hC Z hz).1 j)
  exact ⟨Z, hz, C, (norm_nonneg _).trans (hCg 0), hCg⟩

/-- A band integral of a nonnegative integrable weight, bounded through its lower integral. -/
theorem RR4_indicator_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} (hwi : Integrable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) {S : Set α}
    (hS : NullMeasurableSet S μ) {B : ENNReal} (hB : B ≠ ⊤)
    (h : ∫⁻ x in S, ENNReal.ofReal (w x) ∂μ ≤ B) :
    ∫ x, S.indicator w x ∂μ ≤ B.toReal := by
  rw [integral_indicator₀ hS, integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hw0)
    hwi.aestronglyMeasurable.restrict]
  exact ENNReal.toReal_mono hB h

/-- Monotonicity of the right side of the level estimate in its error terms. -/
theorem RR4_level_mono {t L L' M c₀ c₁ X Y I J δ Λ : ℝ} (ht : 0 ≤ t) (hL' : 0 ≤ L')
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hX : X ≤ δ) (hY : Y ≤ δ) (hI : I ≤ J + δ)
    (h : Λ ≤ 3 * (t * L) * M + X + 2 * I +
      t * L' * (c₁ * ((2 * (t * L) * M + Y + 3 * I) / c₀ + I) + I)) :
    Λ ≤ 3 * (t * L) * M + δ + 2 * (J + δ) +
      t * L' * (c₁ * ((2 * (t * L) * M + δ + 3 * (J + δ)) / c₀ + (J + δ)) + (J + δ)) := by
  have hin : (2 * (t * L) * M + Y + 3 * I) / c₀ + I ≤
      (2 * (t * L) * M + δ + 3 * (J + δ)) / c₀ + (J + δ) := by
    have := div_le_div_of_nonneg_right (by linarith : 2 * (t * L) * M + Y + 3 * I ≤
      2 * (t * L) * M + δ + 3 * (J + δ)) hc₀.le
    linarith
  have hmid := mul_le_mul_of_nonneg_left hin hc₁
  have hout : t * L' * (c₁ * ((2 * (t * L) * M + Y + 3 * I) / c₀ + I) + I) ≤
      t * L' * (c₁ * ((2 * (t * L) * M + δ + 3 * (J + δ)) / c₀ + (J + δ)) + (J + δ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht hL')
  linarith

/-- The level estimate in the limit `j → ∞` at a fixed step `t` (route step 4): with `τ = t L`,
`L ≥ sup |φ|`, and `J` the mass of the weight `a₀ + a₁ + 1` on `{||U| - k| ≤ 2τ}`, where `U` is
the a.e. limit of `T_K v j`, `K > k + τ`,
`t |∫ a(x, D T_k u)·∇φ| ≤ 3 τ M + 2 J + t L' (c₁ ((2 τ M + 3 J)/c₀ + J) + J)`. -/
theorem RR4_fixed_step {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFc : ∀ j, Continuous (F j))
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hFN : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1)))) atTop (𝓝 0))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (φ : (Fin n → ℝ) → ℝ) (zφ : zeroTraceSubspace Ω p)
    (hzv : ⇑(zφ : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ)
    (hzg : (fun x => WithLp.ofLp ((zφ : SobolevSpace Ω p).grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x i => fderiv ℝ φ x (Pi.single i 1))
    (hΦm : AEStronglyMeasurable (fun x i => fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    {L L' : ℝ} (hL0 : 0 < L) (hL : ∀ x, |φ x| ≤ L)
    (hL' : ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ L')
    (k t K : ℝ) (hk : 0 < k) (ht : 0 < t) (hkt : t * L < k) (hK : 0 < K) (hkK : k + t * L < K)
    (U : (Fin n → ℝ) → ℝ)
    (hU : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => trunc K hK ((v j : SobolevSpace Ω p).value x)) atTop (𝓝 (U x)))
    (W : zeroTraceSubspace Ω p)
    (hW : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (((W : SobolevSpace Ω p).value x : ℝ) : EReal) =
        max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x))) :
    t * |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
      3 * (t * L) * M + 2 * (∫⁻ x in {x | |U x| ∈ Metric.closedBall k (2 * (t * L))},
          ENNReal.ofReal (a₀ x + a₁ x + 1) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal +
        t * L' * (c₁ * ((2 * (t * L) * M + 3 * (∫⁻ x in {x | |U x| ∈
          Metric.closedBall k (2 * (t * L))}, ENNReal.ofReal (a₀ x + a₁ x + 1)
            ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal) / c₀ +
          (∫⁻ x in {x | |U x| ∈ Metric.closedBall k (2 * (t * L))},
            ENNReal.ofReal (a₀ x + a₁ x + 1) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal) +
          (∫⁻ x in {x | |U x| ∈ Metric.closedBall k (2 * (t * L))},
            ENNReal.ofReal (a₀ x + a₁ x + 1) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ :=
    hstr.mono fun x hx => ⟨hx.1, fun ξ => (hx.2.2.2.2 ξ).1⟩
  have hτ0 : 0 < t * L := mul_pos ht hL0
  have hk' : 0 < k + t * L := by linarith
  have hL'0 : 0 ≤ L' := (len_nonneg _).trans (hL' 0)
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨Z, hZ, C, hC0, hC⟩ :=
    RR4_trunc_seq hΩ hp a hc₀ ha₀ hcoer u v g F hgi hM hFm hv hlim k hk
  obtain ⟨Z', hZ', C', hC'0, hC'⟩ :=
    RR4_trunc_seq hΩ hp a hc₀ ha₀ hcoer u v g F hgi hM hFm hv hlim (k + t * L) hk'
  obtain ⟨Zm, hZm, Cm, hCm0, hCm⟩ :=
    RR4_trunc_seq hΩ hp a hc₀ ha₀ hcoer u v g F hgi hM hFm hv hlim (k - t * L) (sub_pos.2 hkt)
  have hflux := RR4_flux_tendsto hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr u v g F hgi hM hFc hFm hFN hv hlim
    k hk W hW Z hZ hC _ hΦm (Eventually.of_forall hL')
  have hN0 : ∀ j, 0 ≤ (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1))) := fun j => Real.rpow_nonneg (integral_nonneg fun x => by
    have := len_nonneg (F j x); positivity) _
  -- the weight
  have ha₁i : Integrable a₁ (volume.restrict (Ω : Set (Fin n → ℝ))) := ha₁.integrable hq1
  have hwi : Integrable (fun x => a₀ x + a₁ x + 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (ha₀.add ha₁i).add (integrable_const 1)
  have hw0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x + a₁ x + 1 :=
    hstr.mono fun x hx => by linarith [hx.1, hx.2.1]
  have hwfin : ∫⁻ x, ENNReal.ofReal (a₀ x + a₁ x + 1)
      ∂(volume.restrict (Ω : Set (Fin n → ℝ))) ≠ ⊤ := hwi.lintegral_lt_top.ne
  set Jl := ∫⁻ x in {x | |U x| ∈ Metric.closedBall k (2 * (t * L))},
    ENNReal.ofReal (a₀ x + a₁ x + 1) ∂(volume.restrict (Ω : Set (Fin n → ℝ))) with hJl
  have hJlt : Jl ≠ ⊤ := ne_top_of_le_ne_top hwfin (setLIntegral_le_lintegral _ _)
  set J := Jl.toReal with hJ
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  -- the bands
  have hband := RR4_band_eventually (fun j x => trunc K hK ((v j : SobolevSpace Ω p).value x)) U
    (fun j => (continuous_trunc K hK).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    hU (fun x => ENNReal.ofReal (a₀ x + a₁ x + 1)) hwfin k (t * L) hτ0
    (fun j => {x | k - t * L ≤ |(v j : SobolevSpace Ω p).value x| ∧
      |(v j : SobolevSpace Ω p).value x| < k + t * L})
    (fun j x hx => by
      have hxK : |(v j : SobolevSpace Ω p).value x| ≤ K := by linarith [hx.2]
      change k - t * L ≤ |trunc K hK ((v j : SobolevSpace Ω p).value x)| ∧
        |trunc K hK ((v j : SobolevSpace Ω p).value x)| ≤ k + t * L
      rw [RR4_trunc_eq_self hK hxK]
      exact ⟨hx.1, hx.2.le⟩)
  -- the bound for every `δ > 0`
  have hδ : ∀ δ : ℝ, 0 < δ → t * |∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
      3 * (t * L) * M + δ + 2 * (J + δ) +
        t * L' * (c₁ * ((2 * (t * L) * M + δ + 3 * (J + δ)) / c₀ + (J + δ)) + (J + δ)) := by
    intro δ hδ
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * C' + t * ‖(zφ : SobolevSpace Ω p).grad‖ + C + Cm :=
      ⟨_, rfl⟩
    have hev2 : ∀ᶠ j in atTop, (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
        (1 / (p / (p - 1))) * B < δ := by
      have h := hFN.mul_const B
      rw [zero_mul] at h
      exact h.eventually (gt_mem_nhds hδ)
    have hev3 : ∀ᶠ j in atTop, t * |∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
        3 * (t * L) * M + δ + 2 * (J + δ) +
          t * L' * (c₁ * ((2 * (t * L) * M + δ + 3 * (J + δ)) / c₀ + (J + δ)) + (J + δ)) := by
      filter_upwards [hband (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ), hev2] with j h1 h2
      have hwm : AEMeasurable (fun x => |(v j : SobolevSpace Ω p).value x|)
          (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        continuous_abs.measurable.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable
      have hSm : NullMeasurableSet {x | k - t * L ≤ |(v j : SobolevSpace Ω p).value x| ∧
          |(v j : SobolevSpace Ω p).value x| < k + t * L}
          (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        show NullMeasurableSet ({x | k - t * L ≤ |(v j : SobolevSpace Ω p).value x|} ∩
          {x | |(v j : SobolevSpace Ω p).value x| < k + t * L}) _ from
        (nullMeasurableSet_le aemeasurable_const hwm).inter
          (nullMeasurableSet_lt hwm aemeasurable_const)
      have hI : ∫ x in (Ω : Set (Fin n → ℝ)),
          {x | k - t * L ≤ |(v j : SobolevSpace Ω p).value x| ∧
            |(v j : SobolevSpace Ω p).value x| < k + t * L}.indicator
            (fun x => a₀ x + a₁ x + 1) x ≤ J + δ := by
        refine (RR4_indicator_le_of_lintegral hwi hw0 hSm
          (ENNReal.add_ne_top.2 ⟨hJlt, ENNReal.ofReal_ne_top⟩) h1).trans (le_of_eq ?_)
        rw [ENNReal.toReal_add hJlt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le]
      have hlev := RR4_level_total hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr (v j) (g j) (F j) (hgi j)
        (hFc j) (hFm j).1 (hv j) (hM j) φ zφ hzv hzg hΦm hL hL' k t hk ht hkt hk' _ _ _ (hZ j)
        (hZ' j) (hZm j)
      have hzn := norm_nonneg (zφ : SobolevSpace Ω p).grad
      have hX : (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
          (1 / (p / (p - 1))) * (2 * ‖(Z' j : SobolevSpace Ω p).grad‖ +
            t * ‖(zφ : SobolevSpace Ω p).grad‖ + ‖(Z j : SobolevSpace Ω p).grad‖ +
            ‖(Zm j : SobolevSpace Ω p).grad‖) ≤ δ := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (hN0 j)) h2.le
        linarith [hC j, hC' j, hCm j]
      have hY : (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
          (1 / (p / (p - 1))) * (‖(Z' j : SobolevSpace Ω p).grad‖ +
            ‖(Zm j : SobolevSpace Ω p).grad‖) ≤ δ := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (hN0 j)) h2.le
        have := mul_nonneg ht.le hzn
        linarith [hC j, hC' j, hCm j]
      exact RR4_level_mono ht.le hL'0 hc₀ hc₁.le hX hY hI hlev
    exact le_of_tendsto (hflux.abs.const_mul t) hev3
  -- `δ → 0`
  have hcont : Tendsto (fun δ : ℝ => 3 * (t * L) * M + δ + 2 * (J + δ) +
      t * L' * (c₁ * ((2 * (t * L) * M + δ + 3 * (J + δ)) / c₀ + (J + δ)) + (J + δ)))
      (𝓝[>] 0) (𝓝 (3 * (t * L) * M + 0 + 2 * (J + 0) +
        t * L' * (c₁ * ((2 * (t * L) * M + 0 + 3 * (J + 0)) / c₀ + (J + 0)) + (J + 0)))) :=
    ((by fun_prop : Continuous fun δ : ℝ => 3 * (t * L) * M + δ + 2 * (J + δ) +
      t * L' * (c₁ * ((2 * (t * L) * M + δ + 3 * (J + δ)) / c₀ + (J + δ)) + (J + δ))).tendsto
        0).mono_left nhdsWithin_le_nhds
  have hfin := ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun δ hδ' => hδ δ hδ')
  simp only [add_zero] at hfin
  exact hfin

/-- Division of the fixed-step estimate by the step, once the band mass is `J ≤ 2 A t L`. -/
theorem RR4_step_div {t L L' M c₀ c₁ A J Λ : ℝ} (ht : 0 < t) (hL' : 0 ≤ L') (hc₀ : 0 < c₀)
    (hc₁ : 0 ≤ c₁) (hJ : J ≤ 2 * A * t * L)
    (h : t * Λ ≤ 3 * (t * L) * M + 2 * J + t * L' * (c₁ * ((2 * (t * L) * M + 3 * J) / c₀ + J) +
        J)) :
    Λ ≤ 3 * L * M + 4 * A * L +
      L' * (c₁ * ((2 * t * L * M + 6 * A * t * L) / c₀ + 2 * A * t * L) + 2 * A * t * L) := by
  have hin : (2 * (t * L) * M + 3 * J) / c₀ + J ≤
      (2 * (t * L) * M + 3 * (2 * A * t * L)) / c₀ + 2 * A * t * L := by
    have := div_le_div_of_nonneg_right (by linarith : 2 * (t * L) * M + 3 * J ≤
      2 * (t * L) * M + 3 * (2 * A * t * L)) hc₀.le
    linarith
  have hmid := mul_le_mul_of_nonneg_left hin hc₁
  have hout : t * L' * (c₁ * ((2 * (t * L) * M + 3 * J) / c₀ + J) + J) ≤
      t * L' * (c₁ * ((2 * (t * L) * M + 3 * (2 * A * t * L)) / c₀ + 2 * A * t * L) +
        2 * A * t * L) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht.le hL')
  have heq : 3 * (t * L) * M + 2 * (2 * A * t * L) + t * L' * (c₁ * ((2 * (t * L) * M +
      3 * (2 * A * t * L)) / c₀ + 2 * A * t * L) + 2 * A * t * L) =
      t * (3 * L * M + 4 * A * L +
        L' * (c₁ * ((2 * t * L * M + 6 * A * t * L) / c₀ + 2 * A * t * L) + 2 * A * t * L)) := by
    ring
  refine le_of_mul_le_mul_left ?_ ht
  linarith

/-- The measure bound at a good height (route step 4; DMM, proof of Theorem 3.1): every interval
`[N + 1, N + 2]` contains a height `k` with `|∫ a(x, D T_k u)·∇φ| ≤ (3 M + 4 A) L` for all smooth
tests `φ` with `|φ| ≤ L`, where `A = 2 (∫ (a₀ + a₁ + 1) + 2)` does not depend on `N`. The height
is a good height (`RR4_good_heights`) of the image of the weight `a₀ + a₁ + 1` under `|T_{N+4} u|`;
the fixed-step estimate (`RR4_fixed_step`) is divided by `t` and `t → 0`. -/
theorem RR4_height_bound {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFc : ∀ j, Continuous (F j))
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hFN : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1)))) atTop (𝓝 0))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (N : ℕ) :
    ∃ k ∈ Set.Icc ((N : ℝ) + 1) (N + 2), ∀ φ : (Fin n → ℝ) → ℝ,
      Problem.dirichlet.IsSmoothTest Ω φ → ∀ L : ℝ, 0 < L → (∀ x, |φ x| ≤ L) →
      ∀ W : zeroTraceSubspace Ω p,
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        (((W : SobolevSpace Ω p).value x : ℝ) : EReal) =
          max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x))) →
      |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
        3 * L * M + 4 * (2 * ((∫⁻ x, ENNReal.ofReal (a₀ x + a₁ x + 1)
          ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal + 2)) * L := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith)]
    linarith
  have ha₁i : Integrable a₁ (volume.restrict (Ω : Set (Fin n → ℝ))) := ha₁.integrable hq1
  have hwi : Integrable (fun x => a₀ x + a₁ x + 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (ha₀.add ha₁i).add (integrable_const 1)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = N + 4 := ⟨_, rfl⟩
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hK : 0 < K := by rw [hKdef]; linarith
  obtain ⟨U, hUdef⟩ : ∃ U : (Fin n → ℝ) → ℝ,
      U = fun x => (max (-((K : ℝ) : EReal)) (min ((K : ℝ) : EReal) (u x))).toReal := ⟨_, rfl⟩
  have hU : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => trunc K hK ((v j : SobolevSpace Ω p).value x)) atTop (𝓝 (U x)) := by
    filter_upwards [hlim] with x hx
    rw [hUdef]
    exact RR4_tendsto_trunc_pt K hK hx
  have hUm : AEMeasurable (fun x => |U x|) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    continuous_abs.measurable.comp_aemeasurable (aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (continuous_trunc K hK).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)) hU).aemeasurable
  obtain ⟨μw, hμw⟩ : ∃ μw : Measure (Fin n → ℝ), μw = (volume.restrict
      (Ω : Set (Fin n → ℝ))).withDensity (fun x => ENNReal.ofReal (a₀ x + a₁ x + 1)) :=
    ⟨_, rfl⟩
  have hμwf : IsFiniteMeasure μw := by
    rw [hμw]
    exact isFiniteMeasure_withDensity_ofReal hwi.2
  have hUm' : AEMeasurable (fun x => |U x|) μw := by
    rw [hμw]
    exact hUm.mono_ac (withDensity_absolutelyContinuous _ _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure ℝ, ρ = μw.map (fun x => |U x|) := ⟨_, rfl⟩
  have hρf : IsFiniteMeasure ρ := by
    rw [hρ]
    exact Measure.isFiniteMeasure_map μw _
  obtain ⟨k, hkI, hev⟩ := RR4_good_heights ρ N
  have hρB : ∀ r : ℝ, ρ (Metric.closedBall k r) =
      ∫⁻ x in {x | |U x| ∈ Metric.closedBall k r}, ENNReal.ofReal (a₀ x + a₁ x + 1)
        ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := fun r => by
    rw [hρ, Measure.map_apply_of_aemeasurable hUm' Metric.isClosed_closedBall.measurableSet, hμw,
      withDensity_apply']
    rfl
  have hρU : ρ.real Set.univ = (∫⁻ x, ENNReal.ofReal (a₀ x + a₁ x + 1)
      ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal := by
    rw [measureReal_def, hρ, Measure.map_apply_of_aemeasurable hUm' MeasurableSet.univ,
      Set.preimage_univ, hμw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * ((∫⁻ x, ENNReal.ofReal (a₀ x + a₁ x + 1)
      ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal + 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    have := ENNReal.toReal_nonneg (a := ∫⁻ x, ENNReal.ofReal (a₀ x + a₁ x + 1)
      ∂(volume.restrict (Ω : Set (Fin n → ℝ))))
    linarith
  rw [hρU, ← hA] at hev
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨k, hkI, fun φ hφ L hL0 hL W hW => ?_⟩
  rw [← hA]
  -- the test data of `φ`
  obtain ⟨L', hL'⟩ := (continuous_smoothGradient hφ.1).norm.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_smoothGradient hφ.2.1).norm
  have hLφ : ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ L' := fun x => by
    rw [← ofLp_smoothGradient, ← norm_ofLp_eq_len]
    exact hL' ⟨x, rfl⟩
  have hL'0 : 0 ≤ L' := (norm_nonneg _).trans (hL' ⟨0, rfl⟩)
  have hΦm : AEStronglyMeasurable (fun x i => fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_pi fun _ => (hφ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
  obtain ⟨zt, hzv, hzg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p) hφ.1 hφ.2.1
  obtain ⟨zφ, hzφ⟩ : ∃ zφ : zeroTraceSubspace Ω p, (zφ : SobolevSpace Ω p) = zt :=
    ⟨⟨zt, Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨φ, hφ.1, hφ.2.1, hφ.2.2, hzv, hzg⟩)⟩, rfl⟩
  rw [← hzφ] at hzv hzg
  -- one step
  have hstep : ∀ t : ℝ, 0 < t → t * L < 1 / 2 → 2 * (t * L) < ε →
      |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤ 3 * L * M + 4 * A * L +
        L' * (c₁ * ((2 * t * L * M + 6 * A * t * L) / c₀ + 2 * A * t * L) + 2 * A * t * L) := by
    intro t ht ht1 ht2
    have hk : 0 < k := by linarith [hkI.1]
    have hkt : t * L < k := by linarith [hkI.1]
    have hkK : k + t * L < K := by rw [hKdef]; linarith [hkI.2]
    have hfs := RR4_fixed_step hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr u v g F hgi hM hFc hFm hFN hv hlim
      φ zφ hzv hzg hΦm hL0 hL hLφ k t K hk ht hkt hK hkK U hU W hW
    have hτ : 0 < 2 * (t * L) := by positivity
    have hJ : (∫⁻ x in {x | |U x| ∈ Metric.closedBall k (2 * (t * L))},
        ENNReal.ofReal (a₀ x + a₁ x + 1) ∂(volume.restrict (Ω : Set (Fin n → ℝ)))).toReal ≤
        2 * A * t * L := by
      rw [← hρB]
      have h1 : ρ (Metric.closedBall k (2 * (t * L))) ≤ ENNReal.ofReal (A * (2 * (t * L))) :=
        hεs ⟨hτ, ht2⟩
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans (le_of_eq ?_))
      congr 1
      ring
    exact RR4_step_div ht hL'0 hc₀ hc₁.le hJ hfs
  -- `t → 0`
  have hlimt : Tendsto (fun t : ℝ => 3 * L * M + 4 * A * L +
      L' * (c₁ * ((2 * t * L * M + 6 * A * t * L) / c₀ + 2 * A * t * L) + 2 * A * t * L))
      (𝓝[>] 0) (𝓝 (3 * L * M + 4 * A * L)) := by
    have h := ((by fun_prop : Continuous fun t : ℝ => 3 * L * M + 4 * A * L +
      L' * (c₁ * ((2 * t * L * M + 6 * A * t * L) / c₀ + 2 * A * t * L) +
        2 * A * t * L)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert h using 2
    simp
  have h0 : Tendsto (fun t : ℝ => t * L) (𝓝[>] 0) (𝓝 0) := by
    have h := ((by fun_prop : Continuous fun t : ℝ => t * L).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [zero_mul] at h
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t * L < 1 / 2 ∧ 2 * (t * L) < ε := by
    filter_upwards [self_mem_nhdsWithin, h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 /
        2)),
      h0.eventually (gt_mem_nhds (half_pos hε))] with t h1 h2 h3
    exact ⟨h1, h2, by linarith⟩
  exact ge_of_tendsto hlimt (hev2.mono fun t ht => hstep t ht.1 ht.2.1 ht.2.2)

/-! ### The measures -/

/-- The functional `φ ↦ ∫ A·∇φ` only sees the values of `φ` on `Ω`. -/
theorem RR4_flux_congr {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (A : (Fin n → ℝ) → (Fin n → ℝ))
    {φ ψ : (Fin n → ℝ) → ℝ} (h : ∀ x ∈ (Ω : Set (Fin n → ℝ)), φ x = ψ x) :
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx => ?_
  have he : φ =ᶠ[𝓝 x] ψ := Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) h
  simp only [he.fderiv_eq]

/-- Additivity of `φ ↦ ∫ A·∇φ` on smooth tests. -/
theorem RR4_flux_add {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (A : (Fin n → ℝ) → (Fin n → ℝ))
    {φ ψ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφi : Integrable (fun x => dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hψi : Integrable (fun x => dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ (fun z => φ z + ψ z) x
        (Pi.single i 1)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1))) +
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
  rw [← integral_add hφi hψi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hD : (fun i => fderiv ℝ (fun z => φ z + ψ z) x (Pi.single i 1)) =
      (fun i => fderiv ℝ φ x (Pi.single i 1)) + fun i => fderiv ℝ ψ x (Pi.single i 1) := by
    rw [show (fun z => φ z + ψ z) = φ + ψ from rfl,
      fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
    rfl
  simp only [hD, dot_add_right]

/-- Homogeneity of `φ ↦ ∫ A·∇φ` on smooth tests. -/
theorem RR4_flux_smul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (A : (Fin n → ℝ) → (Fin n → ℝ))
    (c : ℝ) {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ (fun z => c * φ z) x
        (Pi.single i 1)) =
      c * ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hD : (fun i => fderiv ℝ (fun z => c * φ z) x (Pi.single i 1)) =
      c • fun i => fderiv ℝ φ x (Pi.single i 1) := by
    rw [fderiv_const_mul (hφ.differentiable (by simp) x)]
    rfl
  simp only [hD, dot_smul]

/-- The measure of a flux functional (route step 5): if `|∫ A·∇φ| ≤ C L` for all smooth tests
with `|φ| ≤ L`, then `∫ A·∇φ = ∫ φ dλ` for a finite signed measure `λ` on `Ω` of total variation
at most `C` by Riesz representation and density of smooth tests. -/
theorem RR4_measure_of_bound {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (A : (Fin n → ℝ) → (Fin n → ℝ))
    (hA : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ →
      Integrable (fun x => dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ → ∀ L : ℝ, 0 < L →
      (∀ x, |φ x| ≤ L) →
      |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤ C * L) :
    ∃ s : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      (∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ x ∂<•s) ∧
      s.totalVariation.real Set.univ ≤ C := by
  choose φf hφf hφfx using fun f : smoothTestSubmodule Problem.dirichlet Ω hΩ =>
    exists_smoothTest_of_mem_smoothTestSubmodule hΩ f f.property
  have hval : ∀ (f : smoothTestSubmodule Problem.dirichlet Ω hΩ) (x : Fin n → ℝ)
      (hx : x ∈ (Ω : Set (Fin n → ℝ))),
      φf f x = (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)) ⟨x, hx⟩ := fun f x hx =>
    (hφfx f ⟨x, hx⟩).symm
  let T : smoothTestSubmodule Problem.dirichlet Ω hΩ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (A x) (fun i => fderiv ℝ (φf f) x (Pi.single i 1))
      map_add' := fun f g => by
        rw [RR4_flux_congr A (ψ := fun z => φf f z + φf g z) fun x hx => by
          rw [hval _ x hx, hval f x hx, hval g x hx]
          rfl]
        exact RR4_flux_add A (hφf f).1 (hφf g).1 (hA _ (hφf f)) (hA _ (hφf g))
      map_smul' := fun c f => by
        rw [RR4_flux_congr A (ψ := fun z => c * φf f z) fun x hx => by
          rw [hval _ x hx, hval f x hx]
          rfl]
        exact RR4_flux_smul A c (hφf f).1 }
  have hT : ∀ f, |T f| ≤ (C.toNNReal : ℝ) * ‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ := by
    intro f
    rw [Real.coe_toNNReal C hC0]
    have hb : ∀ x, |φf f x| ≤ ‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ := by
      intro x
      by_cases hx : x ∈ (Ω : Set (Fin n → ℝ))
      · rw [hval f x hx, ← Real.norm_eq_abs, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm
          (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)).toBCF ⟨x, hx⟩
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((hφf f).2.2 h)), abs_zero]
        exact norm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hC _ (hφf f) (‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ + ε / (C + 1))
      (by positivity) fun x => (hb x).trans (le_add_of_nonneg_right (by positivity))
    have h2 : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc |T f| ≤ C * (‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ + ε / (C + 1)) := h
      _ ≤ _ := by rw [mul_add]; linarith
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
    show LocallyCompactSpace ↥(Ω : Set (Fin n → ℝ)) from Ω.isOpen.locallyCompactSpace
  obtain ⟨s, hs, hsC, -⟩ := Radon.existsUnique_of_dense_tests _
    (dense_smooth_testSpace Problem.dirichlet Ω hΩ) T C.toNNReal hT
  refine ⟨s, fun φ hφ => ?_, by rwa [Real.coe_toNNReal C hC0] at hsC⟩
  have hmem : rr4TestC0 φ hφ ∈ smoothTestSubmodule Problem.dirichlet Ω hΩ :=
    Submodule.subset_span ⟨φ, hφ, fun x => rfl⟩
  have h1 := hs ⟨_, hmem⟩
  have h2 : T ⟨_, hmem⟩ = ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (A x) (fun i => fderiv ℝ φ x (Pi.single i 1)) :=
    RR4_flux_congr A fun x hx => by rw [hval _ x hx]; rfl
  rw [← h2, ← h1]
  rfl

/-- A uniformly bounded sequence of functionals converging on a dense set converges
everywhere. -/
theorem RR4_tendsto_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → StrongDual ℝ E) (T0 : StrongDual ℝ E) {M : ℝ} (hM : ∀ j, ‖T j‖ ≤ M)
    (D : Set E) (hD : Dense D) (hconv : ∀ f ∈ D, Tendsto (fun j => T j f) atTop (𝓝 (T0 f)))
    (ψ : E) : Tendsto (fun j => T j ψ) atTop (𝓝 (T0 ψ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hB : 0 < M + ‖T0‖ + 1 := by positivity
  obtain ⟨f, hfb, hfD⟩ := Metric.dense_iff.1 hD ψ (ε / (2 * (M + ‖T0‖ + 1))) (by positivity)
  have hd : dist f ψ < ε / (2 * (M + ‖T0‖ + 1)) := hfb
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hconv f hfD) (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj => ?_⟩
  have h1 : dist (T j ψ) (T j f) ≤ M * dist f ψ := by
    rw [dist_eq_norm, ← map_sub, dist_comm, dist_eq_norm]
    exact ((T j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _))
  have h3 : dist (T0 f) (T0 ψ) ≤ ‖T0‖ * dist f ψ := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact T0.le_opNorm _
  have h2 := hN j hj
  have h4 : (M + ‖T0‖) * dist f ψ ≤ (M + ‖T0‖) * (ε / (2 * (M + ‖T0‖ + 1))) :=
    mul_le_mul_of_nonneg_left hd.le (by positivity)
  have h5 : (M + ‖T0‖) * (ε / (2 * (M + ‖T0‖ + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc dist (T j ψ) (T0 ψ) ≤ dist (T j ψ) (T j f) + dist (T j f) (T0 f) + dist (T0 f) (T0 ψ) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- Weak-* convergence on `C₀(Ω)` from convergence on the smooth tests and a uniform bound on
the total variation (density of smooth tests and Riesz duality for total variation). -/
theorem RR4_weakstar {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (lam : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) {M : ℝ}
    (hM : ∀ j, (lam j).totalVariation.real Set.univ ≤ M)
    (hconv : ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ →
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(lam j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))) :
    ∀ ψ : C₀(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ y, ψ y ∂<•(lam j)) atTop (𝓝 (∫ᵛ y, ψ y ∂<•μ)) := by
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
    show LocallyCompactSpace ↥(Ω : Set (Fin n → ℝ)) from Ω.isOpen.locallyCompactSpace
  choose L hL using (Radon.c0Action_bijective (X := ↥(Problem.dirichlet.carrier Ω))).1
  intro ψ
  have hnorm : ∀ j, ‖L (lam j)‖ ≤ M := fun j => by
    rw [Radon.norm_c0Action (lam j) (L (lam j)) (hL (lam j))]
    exact hM j
  have hD : ∀ f ∈ (smoothTestSubmodule Problem.dirichlet Ω hΩ :
      Set C₀(↥(Problem.dirichlet.carrier Ω), ℝ)),
      Tendsto (fun j => L (lam j) f) atTop (𝓝 (L μ f)) := by
    intro f hf
    obtain ⟨φ, hφ, hφx⟩ := exists_smoothTest_of_mem_smoothTestSubmodule hΩ f hf
    simp only [hL, hφx]
    exact hconv φ hφ
  have key := RR4_tendsto_of_dense (fun j => L (lam j)) (L μ) hnorm _
    (dense_smooth_testSpace Problem.dirichlet Ω hΩ) hD ψ
  simpa only [hL] using key

/-- The gradient of a smooth test is bounded and measurable. -/
theorem RR4_test_grad {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : Problem.dirichlet.IsSmoothTest Ω φ) :
    ∃ L' : ℝ, (∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ L') ∧
      AEStronglyMeasurable (fun x i => fderiv ℝ φ x (Pi.single i 1))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨L, hL⟩ := (continuous_smoothGradient hφ.1).norm.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_smoothGradient hφ.2.1).norm
  refine ⟨L, fun x => ?_, (continuous_pi fun _ => (hφ.1.continuous_fderiv (by simp)).clm_apply
    continuous_const).aestronglyMeasurable⟩
  rw [← ofLp_smoothGradient, ← norm_ofLp_eq_len]
  exact hL ⟨x, rfl⟩

/-- The forcing fields: after dropping finitely many indices, `∫ |F j|^{p'} ≤ 1` and
`‖F j‖_{p'} → 0` in the real form used above. -/
theorem RR4_F_data {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} (hp : 1 < p)
    (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hFt : ∀ j, ContDiff ℝ ∞ (F j) ∧ HasCompactSupport (F j) ∧
      tsupport (F j) ⊆ (Ω : Set (Fin n → ℝ)))
    (hF : Tendsto (fun j => eLpNorm (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    ∃ j0 : ℕ, (∀ j, MemLp (fun x => len (F (j + j0) x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F (j + j0) x) ^ (p / (p - 1)) ≤ 1) ∧
      Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F (j + j0) x) ^ (p / (p - 1))) ^
        (1 / (p / (p - 1)))) atTop (𝓝 0) := by
  have hp1 : 0 < p - 1 := by linarith
  have hq : 0 < p / (p - 1) := div_pos (by linarith) hp1
  have hmem : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    ((continuous_len.comp (hFt j).1.continuous).memLp_of_hasCompactSupport
      (μ := volume) ((hFt j).2.1.comp_left (by simp [len, dot]))).restrict _
  have heq : ∀ j, eLpNorm (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) =
      ENNReal.ofReal ((∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
        (1 / (p / (p - 1)))) := fun j => by
    rw [(hmem j).eLpNorm_eq_integral_rpow_norm
      (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hq) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le, one_div]
    simp only [norm_len]
  have hI0 : ∀ j, 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) := fun j =>
    integral_nonneg fun x => by have := len_nonneg (F j x); positivity
  have hFN : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1)))) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF
    rw [ENNReal.toReal_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, heq j]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (hI0 j) _)
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hFN.eventually (gt_mem_nhds one_pos))
  refine ⟨j0, fun j => ⟨hmem (j + j0), ?_⟩, (tendsto_add_atTop_iff_nat j0).2 hFN⟩
  by_contra hcon
  have h1 := Real.one_lt_rpow (not_le.1 hcon) (one_div_pos.2 hq)
  have h2 := hj0 (j + j0) (Nat.le_add_left _ _)
  linarith

end PLaplace.Testing
