/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Comp
public import LeanPool.SolaUnique.Paper.Flux.PhiD
public import LeanPool.SolaUnique.Paper.Prelim.LocalReg.OscFromMean
import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.LogChainRule

/-! # Decay: Approx Oscillation -/

public section

open MeasureTheory Filter

namespace PLaplace.Paper

private theorem average_mono_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g) :
    (⨍ x, f x ∂μ) ≤ ⨍ x, g x ∂μ := by
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg hle) (inv_nonneg.mpr measureReal_nonneg)

private theorem abs_average_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    |⨍ x, f x ∂μ| ≤ ⨍ x, |f x| ∂μ := by
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := μ) f)) (inv_nonneg.mpr measureReal_nonneg)

private theorem average_abs_sub_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (a : ℝ) :
    (⨍ x, |f x - a| ∂μ) ≤ (⨍ x, |f x - g x| ∂μ) + (⨍ x, |g x - a| ∂μ) := by
  have hfg : Integrable (fun x => |f x - g x|) μ := (hf.sub hg).abs
  have hga : Integrable (fun x => |g x - a|) μ := (hg.sub (integrable_const a)).abs
  rw [← average_add hfg hga]
  exact average_mono_integrable (hf.sub (integrable_const a)).abs
    ((hf.sub hg).abs.add (hg.sub (integrable_const a)).abs)
    (Eventually.of_forall fun x => abs_sub_le (f x) (g x) a)

private theorem average_abs_sub_mean_le {n : ℕ} {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (euclidBall x₀ r : Set (Fin n → ℝ))) (a : ℝ) :
    let B : Set (Fin n → ℝ) := euclidBall x₀ r
    (⨍ x in B, |f x - (⨍ y in B, f y)|) ≤ 2 * ⨍ x in B, |f x - a| := by
  let B : Set (Fin n → ℝ) := euclidBall x₀ r
  let μ := volume.restrict B
  have hB₀ : volume B ≠ 0 := volume_euclidBall_ne_zero x₀ hr
  have hBtop : volume B ≠ ⊤ := volume_euclidBall_ne_top x₀ r
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hBtop
  have hfμ : Integrable f μ := hf
  let m := ⨍ y, f y ∂μ
  have ha : Integrable (fun _ : Fin n → ℝ => a) μ := integrable_const a
  have hm : |a - m| ≤ ⨍ x, |f x - a| ∂μ := by
    have hm' : (⨍ x, ((f - (fun _ => a)) : (Fin n → ℝ) → ℝ) x ∂μ) = m - a := by
      rw [average_sub hfμ ha]
      change m - (⨍ _x in B, a) = m - a
      rw [setAverage_const hB₀ hBtop]
    rw [abs_sub_comm a m, ← hm']
    exact abs_average_le μ (fun x => f x - a)
  change (⨍ x, |f x - m| ∂μ) ≤ 2 * ⨍ x, |f x - a| ∂μ
  calc
    (⨍ x, |f x - m| ∂μ) ≤ (⨍ x, |f x - a| ∂μ) + (⨍ _x, |a - m| ∂μ) :=
      average_abs_sub_le hfμ ha m
    _ ≤ 2 * ⨍ x, |f x - a| ∂μ := by
      rw [setAverage_const (μ := volume) hB₀ hBtop]
      linarith only [hm]

private theorem average_abs_sub_mean_le_of_ae_osc {n : ℕ} {x₀ : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) {h : (Fin n → ℝ) → ℝ} {A : ℝ}
    (hh : IntegrableOn h (euclidBall x₀ r : Set (Fin n → ℝ)))
    (hosc : ∀ᵐ x ∂volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ)),
      ∀ᵐ y ∂volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ)), |h x - h y| ≤ A) :
    let B : Set (Fin n → ℝ) := euclidBall x₀ r
    (⨍ x in B, |h x - (⨍ y in B, h y)|) ≤ A := by
  let B : Set (Fin n → ℝ) := euclidBall x₀ r
  let μ := volume.restrict B
  have hB₀ : volume B ≠ 0 := volume_euclidBall_ne_zero x₀ hr
  have hBtop : volume B ≠ ⊤ := volume_euclidBall_ne_top x₀ r
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hBtop
  have hhμ : Integrable h μ := hh
  let m := ⨍ y, h y ∂μ
  change (⨍ x, |h x - m| ∂μ) ≤ A
  rw [← setAverage_const (μ := volume) hB₀ hBtop A]
  refine average_mono_integrable (hhμ.sub (integrable_const m)).abs (integrable_const A) ?_
  filter_upwards [hosc] with x hx
  have hcx : Integrable (fun _ : Fin n → ℝ => h x) μ := integrable_const _
  have he : (⨍ y, (((fun _ => h x) - h) : (Fin n → ℝ) → ℝ) y ∂μ) = h x - m := by
    rw [average_sub hcx hhμ]
    change (⨍ _y in B, h x) - m = h x - m
    rw [setAverage_const hB₀ hBtop]
  rw [← he]
  refine (abs_average_le μ (fun y => h x - h y)).trans ?_
  have hbound := average_mono_integrable (hcx.sub hhμ).abs (integrable_const A) hx
  change (⨍ y, |h x - h y| ∂μ) ≤ ⨍ _y in B, A at hbound
  rwa [setAverage_const hB₀ hBtop] at hbound

private theorem average_mul_radius_le {n : ℕ} (x₀ : Fin n → ℝ) {R σ : ℝ} (hR : 0 < R)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) {f : (Fin n → ℝ) → ℝ}
    (hf : IntegrableOn f (euclidBall x₀ R : Set (Fin n → ℝ))) (hfn : ∀ x, 0 ≤ f x) :
    (⨍ x in (euclidBall x₀ (σ * R) : Set (Fin n → ℝ)), f x) ≤
      (σ ^ n)⁻¹ * ⨍ x in (euclidBall x₀ R : Set (Fin n → ℝ)), f x := by
  have hsub := euclidBall_mono x₀ (mul_le_of_le_one_left hR.le hσ₁)
  have hvol : volume.real (euclidBall x₀ (σ * R) : Set (Fin n → ℝ)) =
      σ ^ n * volume.real (euclidBall x₀ R : Set (Fin n → ℝ)) := by
    rw [volume_real_euclidBall x₀ (mul_pos hσ hR), volume_real_euclidBall x₀ hR,
      mul_pow, mul_assoc]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol, mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hf (Eventually.of_forall hfn) (Eventually.of_forall hsub))
      (inv_nonneg.mpr measureReal_nonneg))
    (inv_nonneg.mpr (pow_nonneg hσ.le _))

/-- `lem:decay#approx-oscillation`: the oscillation estimate for each
approximant, with the density formed from the mass of the open ball. -/
theorem lem_decay.approx_oscillation (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ (c β : ℝ) (cσ : ℝ → ℝ), 0 < c ∧ 0 < β ∧ β < 1 ∧
      (∀ σ : ℝ, 0 < σ → σ ≤ 1 / 4 → 0 < cσ σ) ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
        (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) (I : ℕ) (hI : 1 ≤ I)
        (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ),
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq →
        (∀ i j, (mSeq i j).neg = 0) →
        ∀ (i : Fin I) (x₀ : Q) (R : ℝ) (hR : 0 < R)
          (hBQ : {y | len (y - (x₀ : Fin n → ℝ)) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) (j : ℕ)
          (Dvj : (Fin n → ℝ) → (Fin n → ℝ)),
          MemSobolevLoc Q p (by linarith) (vSeq i j) Dvj →
        ∀ (h : (Fin n → ℝ) → ℝ) (Dh : (Fin n → ℝ) → (Fin n → ℝ)),
          MemSobolev (euclidBall (x₀ : Fin n → ℝ) R) p (by linarith) h Dh →
          (∃ w ∈ zeroTraceSubspace (euclidBall (x₀ : Fin n → ℝ) R) p,
            w.value =ᵐ[volume.restrict (euclidBall (x₀ : Fin n → ℝ) R : Set (Fin n → ℝ))]
              fun x => h x - vSeq i j x) →
          IsLocalWeakSolution (euclidBall (x₀ : Fin n → ℝ) R) p hp hpn b
            (IsCenteredField.mono (fun y (hy : len (y - (x₀ : Fin n → ℝ)) < R) =>
              hBQ (le_of_lt hy)) ⟨ν, Λ, hb⟩) h .eq →
          ∃ hvint : ∀ r : ℝ, 0 < r → r ≤ R →
              IntegrableOn (vSeq i j) (euclidBall (x₀ : Fin n → ℝ) r : Set (Fin n → ℝ)),
            let Φ := fluxExcess Q (vSeq i j) x₀ R hR hBQ (hvint R hR le_rfl)
            let M := ((mSeq i j).pos.real
              (Subtype.val ⁻¹' (euclidBall (x₀ : Fin n → ℝ) R : Set (Fin n → ℝ))) /
                R ^ ((n : ℝ) - p)) ^ (1 / (p - 1))
            ∀ (σ : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4),
              fluxExcess Q (vSeq i j) x₀ (σ * R) (mul_pos hσ hR)
                  (fun y (hy : len (y - (x₀ : Fin n → ℝ)) ≤ σ * R) =>
                    hBQ (hy.trans (mul_le_of_le_one_left hR.le (by linarith))))
                  (hvint (σ * R) (mul_pos hσ hR) (mul_le_of_le_one_left hR.le (by linarith))) ≤
                c * σ ^ β * Φ + cσ σ * M := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hone : 1 < sStar n p hp hpn := by
    have hn : (2 : ℝ) < n := hp.trans hpn
    rw [sStar, lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1), one_mul]
    have hprod := mul_pos (show (0 : ℝ) < n by linarith) (show 0 < p - 2 by linarith)
    nlinarith only [hprod]
  obtain ⟨C, hC, HC⟩ := lem_comp n p hp hpn ν 1 le_rfl hone
  obtain ⟨c, β, hc, hβ, hβ₁, Hosc⟩ := lem_local_reg.osc_from_mean n p hp hpn ν Λ
  let cσ (σ : ℝ) := (2 * (σ ^ n)⁻¹ + 2 * c * σ ^ β) * C
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  refine ⟨2 * c, β, cσ, mul_pos (by norm_num) hc₀, hβ, hβ₁, ?_, ?_⟩
  · intro σ hσ _
    dsimp only [cσ]
    positivity
  intro Q b hb I hI mSeq vSeq hL hnonneg i x₀ R hR hBQ j Dvj hDvj h Dh hDh htrace hsol
  let v := vSeq i j
  let x : Fin n → ℝ := x₀
  let B (r : ℝ) : Set (Fin n → ℝ) := euclidBall x r
  have hBsub : B R ⊆ (Q : Set (Fin n → ℝ)) := fun y (hy : len (y - x) < R) => hBQ (show len (y -
      x) ≤ R from le_of_lt hy)
  have hcl : closure (B R) ⊆ (Q : Set (Fin n → ℝ)) :=
    (Positive.Z3_closure_euclidBall_subset x R).trans hBQ
  let : IsFiniteMeasure (volume.restrict (B R)) :=
    isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top x R)
  have hv : IntegrableOn v (B R) :=
    (hDvj.1 (euclidBall x R) (Positive.Z3_isCompact_closure_euclidBall x R) hcl).integrable
      (ENNReal.one_le_ofReal.mpr Fact.out)
  have hh : IntegrableOn h (B R) := hDh.1.integrable (ENNReal.one_le_ofReal.mpr Fact.out)
  have hvint : ∀ r : ℝ, 0 < r → r ≤ R → IntegrableOn v (B r) :=
    fun r _ hr => hv.mono_set (euclidBall_mono x hr)
  refine ⟨hvint, ?_⟩
  intro Φ M σ hσ hσ'
  have hσ₁ : σ ≤ 1 := by linarith
  have hsub : B (σ * R) ⊆ B R := euclidBall_mono x (mul_le_of_le_one_left hR.le hσ₁)
  let : IsFiniteMeasure (volume.restrict (B (σ * R))) :=
    isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top x (σ * R))
  have hvσ := hv.mono_set hsub
  have hhσ := hh.mono_set hsub
  let a := ⨍ y in B R, v y
  let aσ := ⨍ y in B (σ * R), h y
  let A := ⨍ y in B R, |v y - h y|
  have hA : A ≤ C * M := by
    have hcomp := (HC Λ Q b hb I hI mSeq vSeq hL hnonneg i x R hR hBQ j Dvj hDvj
      h Dh hDh htrace hsol).2
    exact (le_add_of_nonneg_right (mul_nonneg hR.le (Real.rpow_nonneg
      (average_nonneg fun y => Real.rpow_nonneg (len_nonneg (Dvj y - Dh y)) _) _))).trans hcomp
  have hmean : (⨍ y in B R, |h y - a|) ≤ A + Φ := by
    change (⨍ y in B R, |h y - a|) ≤ A + ⨍ y in B R, |v y - a|
    simpa only [A, abs_sub_comm (h _)] using average_abs_sub_le hh hv a
  have hosc := Hosc Q b hb x R hR hBsub h Dh hDh hsol a σ hσ hσ'
  have hcσ : 0 ≤ c * σ ^ β := mul_nonneg hc₀.le (Real.rpow_nonneg hσ.le _)
  have hhh : (⨍ y in B (σ * R), |h y - aσ|) ≤ c * σ ^ β * (A + Φ) :=
    (average_abs_sub_mean_le_of_ae_osc (mul_pos hσ hR) hhσ hosc).trans
      (mul_le_mul_of_nonneg_left hmean hcσ)
  change (⨍ y in B (σ * R), |v y - (⨍ z in B (σ * R), v z)|) ≤
    2 * c * σ ^ β * Φ + cσ σ * M
  calc
    _ ≤ 2 * (⨍ y in B (σ * R), |v y - aσ|) :=
      average_abs_sub_mean_le (mul_pos hσ hR) hvσ aσ
    _ ≤ 2 * ((⨍ y in B (σ * R), |v y - h y|) + ⨍ y in B (σ * R), |h y - aσ|) :=
      mul_le_mul_of_nonneg_left (average_abs_sub_le hvσ hhσ aσ) (by norm_num)
    _ ≤ 2 * ((σ ^ n)⁻¹ * A + c * σ ^ β * (A + Φ)) := by
      have hsmall := average_mul_radius_le x hR hσ hσ₁ (hv.sub hh).abs
        (fun y => abs_nonneg (v y - h y))
      exact mul_le_mul_of_nonneg_left (add_le_add hsmall hhh) (by norm_num)
    _ = 2 * c * σ ^ β * Φ + (2 * (σ ^ n)⁻¹ + 2 * c * σ ^ β) * A := by ring
    _ ≤ _ := by
      rw [show cσ σ * M = (2 * (σ ^ n)⁻¹ + 2 * c * σ ^ β) * (C * M) by
        dsimp only [cσ]; ring]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by positivity))

end PLaplace.Paper

end
