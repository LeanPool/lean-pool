/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Iteration
public import LeanPool.SolaUnique.Library.Positive.LocalBound.Absorb
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.MeanInequalities

/-!
# Local boundedness of subsolutions

`essSup_posPart_le_mean`: for `2 < p < n` and `κ ≥ 1` there is `C ≥ 1` such that for every weak
subsolution `v` of a structural field in `Q` and every ball with `{|y - x| ≤ 2r} ⊆ Q`, `v₊` is
integrable on `B(x, 2r)` and `ess sup_{B(x, r)} v₊ ≤ C ⨍_{B(x, 2r)} v₊`.

Proof.
1. `Z(s) = max 0 (ess sup_{B(x, s)} v₊).toReal`. The `Lᵖ`–`L^∞` bound
   `essSup_posPart_le_rpow_mean` with outer radius `2r` makes `Z` bounded on `[r, 3r/2]`, and
   `v₊ ≤ Z(s)` a.e. on `B(x, s)` for `s < 2r`.
2. For `r ≤ ρ < σ ≤ 3r/2`, the same bound at `(ρ, σ)`, `v₊ᵖ ≤ Z(σ)^{p-1} v₊` on `B(x, σ)`, the
   volume ratio `|B(x, 2r)| / |B(x, σ)| = (2r/σ)ⁿ ≤ 2ⁿ` (`PLaplace.volume_real_euclidBall`) and the
   weighted mean inequality (`PLaplace.young_half`) give
   `Z(ρ) ≤ ½ Z(σ) + A (σ - ρ)^{-γp}`, `A = 2^{p-1} C₃ᵖ 2ⁿ M (3r/2)^{γp}`, `M = ⨍_{B(x, 2r)} v₊`.
3. The absorption lemma `le_mul_rpow_of_absorb` on `[r, 3r/2]` gives
   `Z(r) ≤ c A (r/2)^{-γp} = c 2^{p-1} C₃ᵖ 2ⁿ 3^{γp} M`; the powers of `r` cancel.

## Main statements

* `PLaplace.volume_real_euclidBall`: `|B(x, s)| = sⁿ |B₁|`.
* `PLaplace.young_half`: `a^{1-1/p} Y^{1/p} ≤ a/2 + 2^{p-1} Y`.
* `PLaplace.Positive.essSup_posPart_le_mean`: local boundedness of subsolutions.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace PLaplace.Positive

section U5Helpers

open scoped ENNReal

theorem U5_rpow_mul_eq {W Z D p : ℝ} (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hp : 0 < p) :
    W * (Z ^ (p - 1) * D) ^ (1 / p) = Z ^ (1 - p⁻¹) * (W ^ p * D) ^ p⁻¹ := by
  rw [one_div, Real.mul_rpow (Real.rpow_nonneg hZ _) hD, Real.mul_rpow (Real.rpow_nonneg hW _) hD,
    ← Real.rpow_mul hZ, Real.rpow_rpow_inv hW hp.ne']
  have hpp : (p - 1) * p⁻¹ = 1 - p⁻¹ := by field_simp
  rw [hpp]
  ring

end U5Helpers

/-- `W (Z^{p-q} D)^{1/p} = Z^{1 - 1/P} (W^P D^{1/q})^{1/P}` with `P = p/q`. -/
theorem rpow_mul_eq_of_exponent_ratio {W Z D p q : ℝ} (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (hp : 0 < p)
    (hq : 0 < q) (hqp : q < p) :
    W * (Z ^ (p - q) * D) ^ (1 / p) =
      Z ^ (1 - (p / q)⁻¹) * (W ^ (p / q) * D ^ (1 / q)) ^ (p / q)⁻¹ := by
  have hP : 0 < p / q := div_pos hp hq
  rw [Real.mul_rpow (Real.rpow_nonneg hZ _) hD,
    Real.mul_rpow (Real.rpow_nonneg hW _) (Real.rpow_nonneg hD _),
    ← Real.rpow_mul hZ, Real.rpow_rpow_inv hW hP.ne', ← Real.rpow_mul hD]
  have e1 : (p - q) * (1 / p) = 1 - (p / q)⁻¹ := by field_simp
  have e2 : 1 / q * (p / q)⁻¹ = 1 / p := by field_simp
  rw [e1, e2]
  ring

private theorem integrable_lower_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {p q : ℝ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hqp : q < p) (hf : ∀ x, 0 ≤ f x)
    (hfp : Integrable (fun x => f x ^ p) μ) : Integrable (fun x => f x ^ q) μ := by
  have hmeas : AEStronglyMeasurable (fun x => f x ^ q) μ := by
    have h := hfp.aestronglyMeasurable.aemeasurable.pow_const (q / p)
    refine h.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Real.rpow_mul (hf x)]
    congr 1
    field_simp
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hfp) hmeas
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf x) _)]
  change f x ^ q ≤ 1 + f x ^ p
  rcases le_total (f x) 1 with h | h
  · have := Real.rpow_le_one (hf x) h hq0.le
    linarith [Real.rpow_nonneg (hf x) p]
  · have := Real.rpow_le_rpow_of_exponent_le h hqp.le
    linarith

private theorem setAverage_nonneg_of_forall {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ⨍ x in s, f x ∂μ := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg hf)

private theorem rpow_mean_radius_cancel {r c A K M γ P q C₃ : ℝ} {n : ℕ}
    (hr : 0 < r) (hM0 : 0 ≤ M)
    (hA : A = 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) * (3 * r / 2) ^ (γ * P))
    (hK : K = c * (2 ^ (P - 1) * C₃ ^ P * ((2 : ℝ) ^ n) ^ (1 / q)) * 3 ^ (γ * P)) :
    c * A * (r / 2) ^ (-(γ * P)) = K * M ^ (1 / q) := by
  have hr2 : 0 < r / 2 := by linarith
  have hx : (r / 2) ^ (γ * P) * ((r / 2) ^ (γ * P))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hr2 _).ne'
  rw [hA, show 3 * r / 2 = 3 * (r / 2) by ring, Real.mul_rpow (by norm_num) hr2.le,
    Real.rpow_neg hr2.le, Real.mul_rpow (by positivity) hM0]
  calc c * (2 ^ (P - 1) * C₃ ^ P * (((2 : ℝ) ^ n) ^ (1 / q) * M ^ (1 / q)) *
        (3 ^ (γ * P) * (r / 2) ^ (γ * P))) * ((r / 2) ^ (γ * P))⁻¹ =
      K * M ^ (1 / q) * ((r / 2) ^ (γ * P) * ((r / 2) ^ (γ * P))⁻¹) := by rw [hK]; ring
    _ = K * M ^ (1 / q) := by rw [hx, mul_one]

/-- Local boundedness from an `L^q` mean, `0 < q ≤ 1`: for `2 < p < n` and `κ ≥ 1` there is
`C ≥ 1` such that for every weak subsolution `v` of a structural field in `Q` and every ball with
`{|y - x| ≤ 2r} ⊆ Q`, `v₊^q` is integrable on `B(x, 2r)` and
`ess sup_{B(x, r)} v₊ ≤ C (⨍_{B(x, 2r)} v₊^q)^{1/q}`. -/
theorem essSup_posPart_le_small_rpow_mean (n : ℕ) (p κ q : ℝ) (hp : 2 < p ∧ p < (n : ℝ))
    (hκ : 1 ≤ κ) (hq : 0 < q ∧ q ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSubsolution Q p b v G →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
        {y : Fin n → ℝ | len (y - x) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x (2 * r) : Set (Fin n → ℝ)) volume ∧
          essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
              (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) ≤
            ((C * (⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ q) ^ (1 / q) :
              ℝ) : EReal) := by
  obtain ⟨hp2, hpn⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hqp : q < p := by linarith
  set P : ℝ := p / q with hPdef
  have hP1 : 1 < P := (one_lt_div hq0).2 hqp
  have hP0 : 0 < P := by linarith
  obtain ⟨C₃, γ, hC₃, hγ, hU3⟩ := essSup_posPart_le_rpow_mean n p κ ⟨hp2, hpn⟩ hκ
  have hC₃0 : 0 ≤ C₃ := by linarith
  have hγP : 0 < γ * P := mul_pos hγ hP0
  obtain ⟨c, hc, hU4⟩ :=
    le_mul_rpow_of_absorb (θ := 2⁻¹) (γ := γ * P) ⟨by norm_num, by norm_num⟩ hγP
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = c * (2 ^ (P - 1) * C₃ ^ P * ((2 : ℝ) ^ n) ^ (1 / q)) *
      3 ^ (γ * P) := ⟨_, rfl⟩
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro Q b ν hν hSt v G hsub x r hr hQ
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : ℝ, V₁ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨_, rfl⟩
  have hvol : ∀ s, 0 < s → volume.real (euclidBall x s : Set (Fin n → ℝ)) = s ^ n * V₁ :=
    fun s hs => hV₁ ▸ PLaplace.volume_real_euclidBall x hs
  have hfin : ∀ s, 0 < s → volume (euclidBall x s : Set (Fin n → ℝ)) < ⊤ :=
    fun s hs => PLaplace.volume_euclidBall_lt_top x hs
  have hballmono : ∀ s t : ℝ, s ≤ t →
      (euclidBall x s : Set (Fin n → ℝ)) ⊆ euclidBall x t := fun s t h y hy =>
    show len (y - x) < t from lt_of_lt_of_le (show len (y - x) < s from hy) h
  have hU3' : ∀ ρ σ : ℝ, 0 < ρ → ρ < σ → σ ≤ 2 * r →
      IntegrableOn (fun y => max (v y) 0 ^ p) (euclidBall x σ : Set (Fin n → ℝ)) volume ∧
        essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
            (volume.restrict (euclidBall x ρ : Set (Fin n → ℝ))) ≤
          ((C₃ * (σ / (σ - ρ)) ^ γ *
            (⨍ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p) ^ (1 / p) : ℝ) :
              EReal) :=
    fun ρ σ hρ hρσ hσ => hU3 Q b ν hν hSt v G hsub x ρ σ hρ hρσ
      (fun y hy => hQ (le_trans hy hσ))
  have hav0p (s : ℝ) : 0 ≤ ⨍ y in (euclidBall x s : Set (Fin n → ℝ)), max (v y) 0 ^ p :=
    setAverage_nonneg_of_forall fun y => Real.rpow_nonneg (le_max_right _ _) _
  have hbd0 : ∀ ρ σ : ℝ, 0 < ρ → ρ < σ → 0 ≤ C₃ * (σ / (σ - ρ)) ^ γ *
      (⨍ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p) ^ (1 / p) :=
    fun ρ σ hρ h => mul_nonneg (mul_nonneg hC₃0
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (Real.rpow_nonneg (hav0p σ) _)
  -- integrability of `v₊^q` on `B(x, 2r)`
  have hint : IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x (2 * r) : Set (Fin n → ℝ))
      volume := by
    obtain ⟨hint2p, -⟩ := hU3' r (2 * r) hr (by linarith) le_rfl
    have : IsFiniteMeasure (volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 (hfin _ (by linarith)).ne
    exact integrable_lower_rpow hp0 hq0 hqp (fun y => le_max_right (v y) 0) hint2p
  refine ⟨hint, ?_⟩
  -- the mean `M` of `v₊^q`
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ q := ⟨_, rfl⟩
  rw [← hM]
  have hV2 : 0 < volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos (PLaplace.volume_euclidBall_ne_zero x (by linarith))
      (PLaplace.volume_euclidBall_lt_top x (by linarith)).ne
  have hIM : ∫ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ q =
      volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) * M := by
    rw [hM, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV2.ne', one_mul]
  have hM0 : 0 ≤ M := hM.symm ▸ setAverage_nonneg_of_forall
    (fun y => Real.rpow_nonneg (le_max_right (v y) 0) q)
  -- the function `Z`
  obtain ⟨E, hE⟩ : ∃ E : ℝ → EReal, ∀ s, E s = essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
      (volume.restrict (euclidBall x s : Set (Fin n → ℝ))) := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, ∀ s, Z s = max 0 (E s).toReal := ⟨_, fun _ => rfl⟩
  have hZ0 : ∀ s, 0 ≤ Z s := fun s => (hZ s).symm ▸ le_max_left _ _
  have hEZ : ∀ s, 0 < s → s < 2 * r → E s ≤ ((Z s : ℝ) : EReal) := by
    intro s hs hs2
    obtain ⟨-, hb⟩ := hU3' s (2 * r) hs hs2 le_rfl
    rw [← hE] at hb
    rw [hZ]
    exact PLaplace.le_coe_max_toReal hb
  have hae : ∀ s, 0 < s → s < 2 * r →
      ∀ᵐ y ∂(volume.restrict (euclidBall x s : Set (Fin n → ℝ))), max (v y) 0 ≤ Z s := by
    intro s hs hs2
    filter_upwards [ae_le_essSup (f := fun y => ((max (v y) 0 : ℝ) : EReal))
      (μ := volume.restrict (euclidBall x s : Set (Fin n → ℝ)))] with y hy
    rw [← hE] at hy
    exact EReal.coe_le_coe_iff.1 (hy.trans (hEZ s hs hs2))
  -- `Z` is bounded on `[r, 3r/2]`
  have hbdd : BddAbove (Z '' Set.Icc r (3 * r / 2)) := by
    refine ⟨C₃ * 4 ^ γ *
      (⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 ^ p) ^ (1 / p), ?_⟩
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    obtain ⟨-, hb⟩ := hU3' s (2 * r) (by linarith) (by linarith) le_rfl
    rw [← hE] at hb
    have h4 : (2 * r / (2 * r - s)) ^ γ ≤ 4 ^ γ :=
      Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith))
        ((div_le_iff₀ (by linarith)).2 (by linarith)) hγ.le
    rw [hZ]
    refine (PLaplace.max_toReal_le (hbd0 s (2 * r) (by linarith) (by linarith)) hb).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC₃0)
      (Real.rpow_nonneg (hav0p _) _)
  -- the Young step
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) *
      (3 * r / 2) ^ (γ * P) := ⟨_, rfl⟩
  have hB0 : 0 ≤ 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hC₃0 _)) (Real.rpow_nonneg (by positivity) _)
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg hB0 (Real.rpow_nonneg (by linarith) _)
  have hstep : ∀ ρ σ : ℝ, r ≤ ρ → ρ < σ → σ ≤ 3 * r / 2 →
      Z ρ ≤ 2⁻¹ * Z σ + A * (σ - ρ) ^ (-(γ * P)) := by
    intro ρ σ hrρ hρσ hσR
    have hρ0 : 0 < ρ := by linarith
    have hσ0 : 0 < σ := by linarith
    have hσ2 : σ < 2 * r := by linarith
    have hs : 0 < σ - ρ := by linarith
    obtain ⟨hintσ, hbd⟩ := hU3' ρ σ hρ0 hρσ hσ2.le
    rw [← hE] at hbd
    obtain ⟨m, hm⟩ : ∃ m : ℝ,
        m = ⨍ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := hm ▸ hav0p σ
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = C₃ * (σ / (σ - ρ)) ^ γ := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := hW ▸ mul_nonneg hC₃0 (Real.rpow_nonneg (div_nonneg hσ0.le hs.le) _)
    have hZρ : Z ρ ≤ W * m ^ (1 / p) := by
      rw [hZ, hW, hm]
      exact PLaplace.max_toReal_le (hbd0 ρ σ hρ0 hρσ) hbd
    have hZσ0 := hZ0 σ
    have hZp : 0 ≤ Z σ ^ (p - q) := Real.rpow_nonneg hZσ0 _
    have hmle : m ≤ Z σ ^ (p - q) * (2 ^ n * M) := by
      have hsubσ : (euclidBall x σ : Set (Fin n → ℝ)) ⊆ euclidBall x (2 * r) :=
        hballmono σ (2 * r) hσ2.le
      have hintσ1 : IntegrableOn (fun y => max (v y) 0 ^ q) (euclidBall x σ : Set (Fin n → ℝ))
          volume := hint.mono_set hsubσ
      have h1 : ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p ≤
          Z σ ^ (p - q) * ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ q := by
        rw [← integral_const_mul]
        refine integral_mono_ae hintσ (hintσ1.const_mul _) ?_
        filter_upwards [hae σ hσ0 hσ2] with y hy
        have ht := le_max_right (v y) 0
        calc max (v y) 0 ^ p = max (v y) 0 ^ (p - q) * max (v y) 0 ^ q := by
              rw [← Real.rpow_add' ht (by linarith)]
              ring_nf
          _ ≤ Z σ ^ (p - q) * max (v y) 0 ^ q :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht hy (by linarith))
                (Real.rpow_nonneg ht _)
      have h2 : ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ q ≤
          volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) * M := by
        rw [← hIM]
        exact setIntegral_mono_set hint
          (Eventually.of_forall fun y => Real.rpow_nonneg (le_max_right _ _) _)
          (ae_of_all _ hsubσ)
      have h3 : (volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ *
          volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) ≤ 2 ^ n := by
        have hV10 : 0 < V₁ := by
          rw [hV₁, measureReal_def]
          exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
            measure_ball_lt_top.ne
        rw [hvol σ hσ0, hvol (2 * r) (by linarith), inv_mul_le_iff₀ (by positivity), mul_pow]
        have hrσ : r ^ n ≤ σ ^ n := pow_le_pow_left₀ hr.le (by linarith) n
        have h2n : (0 : ℝ) ≤ 2 ^ n * V₁ := by positivity
        calc 2 ^ n * r ^ n * V₁ = (2 ^ n * V₁) * r ^ n := by ring
          _ ≤ (2 ^ n * V₁) * σ ^ n := mul_le_mul_of_nonneg_left hrσ h2n
          _ = σ ^ n * V₁ * 2 ^ n := by ring
      have hVσ : 0 ≤ (volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ :=
        inv_nonneg.2 measureReal_nonneg
      calc m = (volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ *
            ∫ y in (euclidBall x σ : Set (Fin n → ℝ)), max (v y) 0 ^ p := by
            rw [hm, setAverage_eq, smul_eq_mul]
        _ ≤ (volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ *
            (Z σ ^ (p - q) * (volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ)) * M)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hZp)) hVσ
        _ = Z σ ^ (p - q) * (((volume.real (euclidBall x σ : Set (Fin n → ℝ)))⁻¹ *
            volume.real (euclidBall x (2 * r) : Set (Fin n → ℝ))) * M) := by ring
        _ ≤ Z σ ^ (p - q) * (2 ^ n * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hM0) hZp
    have hD0 : (0 : ℝ) ≤ 2 ^ n * M := by positivity
    have hY0 : 0 ≤ W ^ P * (2 ^ n * M) ^ (1 / q) :=
      mul_nonneg (Real.rpow_nonneg hW0 _) (Real.rpow_nonneg hD0 _)
    have hchain : Z ρ ≤ 2⁻¹ * Z σ + 2 ^ (P - 1) * (W ^ P * (2 ^ n * M) ^ (1 / q)) :=
      calc Z ρ ≤ W * m ^ (1 / p) := hZρ
        _ ≤ W * (Z σ ^ (p - q) * (2 ^ n * M)) ^ (1 / p) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0 hmle (by positivity)) hW0
        _ = Z σ ^ (1 - P⁻¹) * (W ^ P * (2 ^ n * M) ^ (1 / q)) ^ P⁻¹ :=
            rpow_mul_eq_of_exponent_ratio hW0 hZσ0 hD0 hp0 hq0 hqp
        _ ≤ 2⁻¹ * Z σ + 2 ^ (P - 1) * (W ^ P * (2 ^ n * M) ^ (1 / q)) :=
            PLaplace.young_half hZσ0 hY0 hP1
    have hq0' : 0 ≤ σ / (σ - ρ) := div_nonneg hσ0.le hs.le
    have hWp : W ^ P = C₃ ^ P * (σ ^ (γ * P) * (σ - ρ) ^ (-(γ * P))) := by
      rw [hW, Real.mul_rpow hC₃0 (Real.rpow_nonneg hq0' _), ← Real.rpow_mul hq0',
        Real.div_rpow hσ0.le hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
    have hσp : σ ^ (γ * P) ≤ (3 * r / 2) ^ (γ * P) := Real.rpow_le_rpow hσ0.le hσR hγP.le
    have hT0 : 0 ≤ (σ - ρ) ^ (-(γ * P)) := Real.rpow_nonneg hs.le _
    calc Z ρ ≤ 2⁻¹ * Z σ + 2 ^ (P - 1) * (W ^ P * (2 ^ n * M) ^ (1 / q)) := hchain
      _ = 2⁻¹ * Z σ + 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) * σ ^ (γ * P) *
          (σ - ρ) ^ (-(γ * P)) := by rw [hWp]; ring
      _ ≤ 2⁻¹ * Z σ + 2 ^ (P - 1) * C₃ ^ P * (2 ^ n * M) ^ (1 / q) * (3 * r / 2) ^ (γ * P) *
          (σ - ρ) ^ (-(γ * P)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσp hB0) hT0)
      _ = 2⁻¹ * Z σ + A * (σ - ρ) ^ (-(γ * P)) := by rw [hA]
  -- absorption on `[r, 3r/2]`
  have hfin' := hU4 Z r (3 * r / 2) A (by linarith) hA0 (fun t _ => hZ0 t) hbdd hstep
  have hR : 3 * r / 2 - r = r / 2 := by ring
  rw [hR] at hfin'
  have hcancel := rpow_mean_radius_cancel hr hM0 hA hK
  have hEr := hEZ r hr (by linarith)
  rw [hE] at hEr
  refine hEr.trans (EReal.coe_le_coe_iff.2 ?_)
  calc Z r ≤ K * M ^ (1 / q) := hfin'.trans_eq hcancel
    _ ≤ max 1 K * M ^ (1 / q) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hM0 _)

/-- Local boundedness: for `2 < p < n` and `κ ≥ 1` there is `C ≥ 1` such that for every field
with coercivity `ν > 0` and growth `κν` on `Q`, every weak subsolution `v` in `Q` and every ball
with `closedB x (2r) ⊆ Q`, `v₊` is integrable on `B(x, 2r)` and
`ess sup_{B(x, r)} v₊ ≤ C ⨍_{B(x, 2r)} v₊`. -/
theorem essSup_posPart_le_mean (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSubsolution Q p b v G →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
        {y : Fin n → ℝ | len (y - x) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => max (v y) 0) (euclidBall x (2 * r) : Set (Fin n → ℝ)) volume ∧
          essSup (fun y => ((max (v y) 0 : ℝ) : EReal))
              (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) ≤
            ((C * ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 : ℝ) : EReal) := by
  obtain ⟨C, hC, h⟩ := essSup_posPart_le_small_rpow_mean n p κ 1 hp hκ ⟨zero_lt_one, le_rfl⟩
  refine ⟨C, hC, ?_⟩
  intro Q b ν hν hSt v G hsub x r hr hQ
  simpa only [Real.rpow_one, div_one] using h Q b ν hν hSt v G hsub x r hr hQ

end PLaplace.Positive

end
