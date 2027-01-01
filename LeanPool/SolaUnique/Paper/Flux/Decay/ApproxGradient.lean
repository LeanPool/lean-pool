/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Comp
public import LeanPool.SolaUnique.Paper.Flux.PhiD
public import LeanPool.SolaUnique.Paper.Prelim.LocalReg.GradientFromMean
import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.LogChainRule
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Decay: Approx Gradient -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace PLaplace.Paper

private noncomputable def ballNormalizedMeasure {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    Measure (Fin n → ℝ) :=
  (volume (euclidBall x r : Set (Fin n → ℝ)))⁻¹ • volume.restrict (euclidBall x r)

private theorem ballNormalizedMeasure_probability {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (ballNormalizedMeasure x r) := by
  constructor
  rw [ballNormalizedMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (volume_euclidBall_ne_zero x hr) (volume_euclidBall_ne_top x r)

private theorem memLp_ballNormalizedMeasure {n : ℕ} {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    {E : Type*} [NormedAddCommGroup E] {G : (Fin n → ℝ) → E} {s : ℝ≥0∞}
    (hG : MemLp G s (volume.restrict (euclidBall x r : Set (Fin n → ℝ)))) :
    MemLp G s (ballNormalizedMeasure x r) :=
  hG.smul_measure (ENNReal.inv_ne_top.mpr (volume_euclidBall_ne_zero x hr))

private theorem lpNorm_ballNormalizedMeasure {n : ℕ} {x : Fin n → ℝ} {r s : ℝ} (hs : 0 < s)
    {G : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hG : AEStronglyMeasurable G (ballNormalizedMeasure x r)) :
    lpNorm G (ENNReal.ofReal s) (ballNormalizedMeasure x r) =
      (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), ‖G y‖ ^ s) ^ (1 / s) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top hG,
    ENNReal.toReal_ofReal hs.le, ballNormalizedMeasure, ← setAverage_eq', one_div]

private theorem average_half_le {n : ℕ} (x₀ : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (euclidBall x₀ R : Set (Fin n → ℝ)))
    (hfn : ∀ x, 0 ≤ f x) :
    (⨍ x in (euclidBall x₀ (R / 2) : Set (Fin n → ℝ)), f x) ≤
      (2 : ℝ) ^ n * ⨍ x in (euclidBall x₀ R : Set (Fin n → ℝ)), f x := by
  have hsub := euclidBall_mono x₀ (show R / 2 ≤ R by linarith)
  have hvol : volume.real (euclidBall x₀ (R / 2) : Set (Fin n → ℝ)) =
      volume.real (euclidBall x₀ R : Set (Fin n → ℝ)) / (2 : ℝ) ^ n := by
    rw [volume_real_euclidBall x₀ (half_pos hR), volume_real_euclidBall x₀ hR,
      div_pow, div_mul_eq_mul_div]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol, inv_div,
    div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hf (Eventually.of_forall hfn) (Eventually.of_forall hsub))
      (inv_nonneg.mpr measureReal_nonneg)) (by positivity)

private theorem integrable_len_rpow {n : ℕ} {μ : Measure (Fin n → ℝ)} {s : ℝ} (hs : 0 < s)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLp G (ENNReal.ofReal s) μ) :
    Integrable (fun y => len (G y) ^ s) μ := by
  have h := (memLp_len hG).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs).ne'
      ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hs.le, Real.norm_of_nonneg (len_nonneg _)] using h

/-- `lem:decay#approx-gradient`: the normalized gradient moment of an
approximant is controlled by its excess and the density formed from the mass of the open ball. -/
theorem lem_decay.approx_gradient (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (s : ℝ) (hs : 1 ≤ s) (hss : s < sStar n p hp hpn) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∃ c : ℝ, 0 < c ∧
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
          ∃ hvint : IntegrableOn (vSeq i j) (euclidBall (x₀ : Fin n → ℝ) R : Set (Fin n → ℝ)),
            let Φ := fluxExcess Q (vSeq i j) x₀ R hR hBQ hvint
            let M := ((mSeq i j).pos.real
              (Subtype.val ⁻¹' (euclidBall (x₀ : Fin n → ℝ) R : Set (Fin n → ℝ))) /
                R ^ ((n : ℝ) - p)) ^ (1 / (p - 1))
            IntegrableOn (fun y => len (Dvj y) ^ s)
              (euclidBall (x₀ : Fin n → ℝ) (R / 2) : Set (Fin n → ℝ)) ∧
            R * (⨍ y in (euclidBall (x₀ : Fin n → ℝ) (R / 2) : Set (Fin n → ℝ)),
                len (Dvj y) ^ s) ^ (1 / s) ≤ c * (M + Φ) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have invs : 0 ≤ 1 / s := by positivity
  have hsp : s ≤ p := by
    have hh : sStar n p hp hpn < p := by
      rw [sStar, div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
      linarith only [hpn]
    exact (hss.trans hh).le
  obtain ⟨C, hC, HC⟩ := lem_comp n p hp hpn ν s hs hss
  obtain ⟨c, hc, Hgrad⟩ := lem_local_reg.gradient_from_mean n p hp hpn ν Λ
  let k := ((2 : ℝ) ^ n) ^ (1 / s)
  have hk : 0 < k := by dsimp only [k]; positivity
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  refine ⟨max ((k + c) * C) c, lt_of_lt_of_le hc₀ (le_max_right _ _), ?_⟩
  intro Q b hb I hI mSeq vSeq hL hnonneg i x₀ R hR hBQ j Dvj hDvj h Dh hDh htrace hsol
  let v := vSeq i j
  let x : Fin n → ℝ := x₀
  let B (r : ℝ) : Set (Fin n → ℝ) := euclidBall x r
  let μ (r : ℝ) := volume.restrict (B r)
  have hBsub : B R ⊆ (Q : Set (Fin n → ℝ)) :=
    fun y (hy : len (y - x) < R) => hBQ (show len (y - x) ≤ R from le_of_lt hy)
  have hcl : closure (B R) ⊆ (Q : Set (Fin n → ℝ)) :=
    (Positive.Z3_closure_euclidBall_subset x R).trans hBQ
  have hsub : B (R / 2) ⊆ B R := euclidBall_mono x (by linarith)
  have hμ : μ (R / 2) ≤ μ R := Measure.restrict_mono hsub le_rfl
  let : IsFiniteMeasure (μ R) := isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top x R)
  let : IsFiniteMeasure (μ (R / 2)) := isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top x (R
      / 2))
  have hv : IntegrableOn v (B R) :=
    (hDvj.1 (euclidBall x R) (Positive.Z3_isCompact_closure_euclidBall x R) hcl).integrable
      (ENNReal.one_le_ofReal.mpr Fact.out)
  have hh : IntegrableOn h (B R) := hDh.1.integrable (ENNReal.one_le_ofReal.mpr Fact.out)
  have hV : MemLp Dvj (ENNReal.ofReal p) (μ R) :=
    hDvj.2.1 (euclidBall x R) (Positive.Z3_isCompact_closure_euclidBall x R) hcl
  have hH : MemLp Dh (ENNReal.ofReal p) (μ R) := hDh.2.1
  have hle : ENNReal.ofReal s ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hsp
  have hVs : MemLp Dvj (ENNReal.ofReal s) (μ (R / 2)) :=
    (hV.mono_measure hμ).mono_exponent hle
  refine ⟨hv, ?_⟩
  intro Φ M
  refine ⟨integrable_len_rpow hs₀ hVs, ?_⟩
  let a := ⨍ y in B R, v y
  let A := ⨍ y in B R, |v y - h y|
  let J := (⨍ y in B R, len (Dvj y - Dh y) ^ s) ^ (1 / s)
  have hcomp : A + R * J ≤ C * M := (HC Λ Q b hb I hI mSeq vSeq hL hnonneg i x R hR hBQ
    j Dvj hDvj h Dh hDh htrace hsol).2
  have hmean : (⨍ y in B R, |h y - a|) ≤ A + Φ := by
    have hvh : IntegrableOn (fun y => |v y - h y|) (B R) := (hv.sub hh).abs
    have hva : IntegrableOn (fun y => |v y - a|) (B R) := (hv.sub (integrable_const a)).abs
    have hha : IntegrableOn (fun y => |h y - a|) (B R) := (hh.sub (integrable_const a)).abs
    change (⨍ y in B R, |h y - a|) ≤ (⨍ y in B R, |v y - h y|) + ⨍ y in B R, |v y - a|
    rw [← average_add hvh hva, average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae hha (hvh.add hva) ?_)
      (inv_nonneg.mpr measureReal_nonneg)
    exact Eventually.of_forall fun y => by
      simpa only [Pi.add_apply, abs_sub_comm (h y) (v y)] using abs_sub_le (h y) (v y) a
  let μ₀ := ballNormalizedMeasure x (R / 2)
  let : IsProbabilityMeasure μ₀ := ballNormalizedMeasure_probability x (half_pos hR)
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  let U := fun y => e (Dvj y)
  let H := fun y => e (Dh y)
  have hU : MemLp U (ENNReal.ofReal s) μ₀ :=
    e.comp_memLp' (memLp_ballNormalizedMeasure (half_pos hR) hVs)
  have hHp : MemLp H (ENNReal.ofReal p) μ₀ :=
    e.comp_memLp' (memLp_ballNormalizedMeasure (half_pos hR) (hH.mono_measure hμ))
  have hHs : MemLp H (ENNReal.ofReal s) μ₀ := hHp.mono_exponent hle
  have hUs : lpNorm U (ENNReal.ofReal s) μ₀ =
      (⨍ y in B (R / 2), len (Dvj y) ^ s) ^ (1 / s) := by
    rw [lpNorm_ballNormalizedMeasure hs₀ hU.aestronglyMeasurable]
    simp only [U, e, ContinuousLinearEquiv.coe_coe, norm_symm_eq_len, B]
  have hHD : lpNorm H (ENNReal.ofReal p) μ₀ =
      (⨍ y in B (R / 2), len (Dh y) ^ p) ^ (1 / p) := by
    rw [lpNorm_ballNormalizedMeasure (by linarith : 0 < p) hHp.aestronglyMeasurable]
    simp only [H, e, ContinuousLinearEquiv.coe_coe, norm_symm_eq_len, B]
  have hsubNorm : lpNorm (U - H) (ENNReal.ofReal s) μ₀ =
      (⨍ y in B (R / 2), len (Dvj y - Dh y) ^ s) ^ (1 / s) := by
    rw [lpNorm_ballNormalizedMeasure hs₀ (hU.sub hHs).aestronglyMeasurable]
    simp only [U, H, Pi.sub_apply, e, ContinuousLinearEquiv.coe_coe,
      ← map_sub (EuclideanSpace.equiv (Fin n) ℝ).symm, norm_symm_eq_len, B]
  have hdiff : lpNorm (U - H) (ENNReal.ofReal s) μ₀ ≤ k * J := by
    have hpDiff : MemLp (fun y => Dvj y - Dh y) (ENNReal.ofReal p) (μ R) := hV.sub hH
    have hsDiff := hpDiff.mono_exponent hle
    have hj := average_half_le x hR (integrable_len_rpow hs₀ hsDiff)
      (fun y => Real.rpow_nonneg (len_nonneg (Dvj y - Dh y)) s)
    rw [hsubNorm]
    refine (Real.rpow_le_rpow (average_nonneg fun y => Real.rpow_nonneg (len_nonneg _) _)
      hj invs).trans_eq ?_
    exact Real.mul_rpow (by positivity) (average_nonneg fun y => Real.rpow_nonneg (len_nonneg _) _)
  have hHle : lpNorm H (ENNReal.ofReal s) μ₀ ≤ lpNorm H (ENNReal.ofReal p) μ₀ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hHp.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hle)
  have hsum : lpNorm U (ENNReal.ofReal s) μ₀ ≤
      lpNorm (U - H) (ENNReal.ofReal s) μ₀ + lpNorm H (ENNReal.ofReal p) μ₀ := by
    have htri := lpNorm_add_le (hU.sub hHs) (g := H) (ENNReal.one_le_ofReal.mpr hs)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add le_rfl hHle)
  have hHbound : R * lpNorm H (ENNReal.ofReal p) μ₀ ≤ c * (A + Φ) := by
    rw [hHD]
    exact (Hgrad Q b hb x R hR hBsub h Dh hDh hsol a).trans (mul_le_mul_of_nonneg_left hmean hc₀.le)
  have hA₀ : 0 ≤ A := average_nonneg fun y => abs_nonneg (v y - h y)
  have hJ₀ : 0 ≤ R * J := mul_nonneg hR.le
    (Real.rpow_nonneg (average_nonneg fun y => Real.rpow_nonneg (len_nonneg (Dvj y - Dh y)) _) _)
  have hΦ₀ : 0 ≤ Φ := average_nonneg fun y => abs_nonneg (v y - a)
  have hM₀ : 0 ≤ M := Real.rpow_nonneg (div_nonneg measureReal_nonneg
    (Real.rpow_nonneg hR.le _)) _
  change R * (⨍ y in B (R / 2), len (Dvj y) ^ s) ^ (1 / s) ≤ max ((k + c) * C) c * (M + Φ)
  calc
    _ ≤ R * (k * J + lpNorm H (ENNReal.ofReal p) μ₀) := by
      rw [← hUs]
      exact mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hdiff le_rfl)) hR.le
    _ ≤ k * (R * J) + c * (A + Φ) := by
      rw [mul_add, mul_left_comm R k]
      exact add_le_add le_rfl hHbound
    _ ≤ ((k + c) * C) * M + c * Φ := by
      have hA := (le_add_of_nonneg_right hJ₀).trans hcomp
      have hJ := (le_add_of_nonneg_left hA₀).trans hcomp
      calc
        k * (R * J) + c * (A + Φ) = (k * (R * J) + c * A) + c * Φ := by ring
        _ ≤ (k * (C * M) + c * (C * M)) + c * Φ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hJ hk.le)
            (mul_le_mul_of_nonneg_left hA hc₀.le)) le_rfl
        _ = _ := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hΦ₀)

end PLaplace.Paper

end
