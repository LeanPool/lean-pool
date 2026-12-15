/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Move.Condition
public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite minima under profile and Gaussian perturbations (pl:3108–3112, 3134–3138). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal BigOperators

theorem gauss_ciInf_add {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ) :
    (⨅ i, f i + c) = (⨅ i, f i) + c := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro i
    rw [sub_le_iff_le_add]
    exact ciInf_le (Finite.bddBelow_range _) i
  · exact le_ciInf fun i => add_le_add_left (ciInf_le (Finite.bddBelow_range _) i) _

theorem gauss_abs_ciInf_sub_le {ι : Type*} [Finite ι] [Nonempty ι]
    (f g : ι → ℝ) (D : ℝ) (h : ∀ i, |f i - g i| ≤ D) :
    |(⨅ i, f i) - ⨅ i, g i| ≤ D := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, add_comm D (⨅ i, g i),
    add_comm D (⨅ i, f i), ← gauss_ciInf_add, ← gauss_ciInf_add]
  exact ⟨ciInf_mono (Finite.bddBelow_range _) fun i => by linarith only [(abs_le.mp (h i)).2],
    ciInf_mono (Finite.bddBelow_range _) fun i => by linarith only [(abs_le.mp (h i)).1]⟩

theorem gauss_integrable_ciInf {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [Nonempty ι]
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun z => ⨅ i, f i z) P := by
  classical
  let := Fintype.ofFinite ι
  have hb (z : Ω) (i : ι) : |f i z| ≤ ∑ j, |f j z| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j z)) (Finset.mem_univ i)
  apply (integrable_finsetSum Finset.univ fun i _ => (hf i).abs).mono'
  · exact (AEMeasurable.iInf fun i => (hf i).aemeasurable).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_ciInf fun i => (neg_le_neg (hb z i)).trans (neg_abs_le _), ?_⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (ciInf_le (Finite.bddBelow_range (fun j => f j z)) i).trans
      ((le_abs_self _).trans (hb z i))

theorem gauss_abs_integral_ciInf_sub_le {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    [Nonempty ι] {P : Measure Ω} {f g : ι → Ω → ℝ} {D : Ω → ℝ}
    (hf : ∀ i, Integrable (f i) P) (hg : ∀ i, Integrable (g i) P)
    (hD : Integrable D P) (h : ∀ᵐ z ∂P, ∀ i, |f i z - g i z| ≤ D z) :
    |(∫ z, ⨅ i, f i z ∂P) - ∫ z, ⨅ i, g i z ∂P| ≤ ∫ z, D z ∂P := by
  rw [← integral_sub (gauss_integrable_ciInf hf) (gauss_integrable_ciInf hg)]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((gauss_integrable_ciInf hf).sub (gauss_integrable_ciInf hg)).abs hD ?_)
  exact h.mono fun z hz => gauss_abs_ciInf_sub_le (fun i => f i z) (fun i => g i z) (D z) hz

theorem gauss_integrable_gaussianReal_id (v : ℝ≥0) :
    Integrable (fun c : ℝ => c) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal' 1 (by simp) (μ := 0) (v := v)).integrable le_rfl

/-- Coordinatewise scaling by standard deviations transports the standard normal product. -/
theorem gauss_stddev_measurePreserving {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) :
    MeasurePreserving (fun (ξ : ι → ℝ) i => Real.sqrt (v i : ℝ) * ξ i)
      (gaussIncrLaw ι 1) (Measure.pi fun i => gaussianReal 0 (v i)) := by
  apply measurePreserving_pi
  intro i
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp only [mul_one, NNReal.coe_mk, Real.sq_sqrt (NNReal.coe_nonneg _)]

private theorem gauss_noisyMin_stddev (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {j : ℕ} [NeZero j] (G : Config 1 → ℤ → ℝ) (hG : ∀ y, Integrable (G · y) P)
    (y : Fin j → ℤ) (u : Fin j → ℝ) (v : Fin j → ℝ≥0) :
    noisyMin P G y u v = ∫ z : Config 1 × (Fin j → ℝ), ⨅ i,
      u i + ∑ l ∈ Finset.Iio i, Real.sqrt (v l : ℝ) * z.2 l + G z.1 (y i) - G z.1 0
      ∂(P.prod (gaussIncrLaw (Fin j) 1)) := by
  let ν := Measure.pi fun i => gaussianReal 0 (v i)
  let f (z : Config 1 × (Fin j → ℝ)) :=
    ⨅ i : Fin j, u i + ∑ l ∈ Finset.Iio i, z.2 l + G z.1 (y i) - G z.1 0
  have hf : Integrable f (P.prod ν) := by
    refine gauss_integrable_ciInf fun i => ?_
    have hξ (l : Fin j) : Integrable (fun z : Config 1 × (Fin j → ℝ) => z.2 l) (P.prod ν) :=
      ((measurePreserving_eval (fun l : Fin j => gaussianReal 0 (v l))
        l).integrable_comp_of_integrable (gauss_integrable_gaussianReal_id (v l))).comp_snd P
    exact (((integrable_const _).add (integrable_finsetSum _ fun l _ => hξ l)).add
      ((hG (y i)).comp_fst ν)).sub ((hG 0).comp_fst ν)
  let m := Prod.map (id : Config 1 → Config 1)
    (fun (ξ : Fin j → ℝ) l => Real.sqrt (v l : ℝ) * ξ l)
  have hm : MeasurePreserving m (P.prod (gaussIncrLaw (Fin j) 1)) (P.prod ν) :=
    (MeasurePreserving.id P).prod (gauss_stddev_measurePreserving v)
  have hae : AEStronglyMeasurable f ((P.prod (gaussIncrLaw (Fin j) 1)).map m) :=
    hm.map_eq.symm ▸ hf.aestronglyMeasurable
  have he := integral_map hm.measurable.aemeasurable hae
  rw [hm.map_eq] at he
  exact he

private theorem gauss_sum_noise_bound {j : ℕ} (a : Fin j → ℝ) (i : Fin j) :
    |∑ l ∈ Finset.Iio i, a l| ≤ ∑ l, |a l| :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => abs_nonneg (a l)))

/-- Coupling the noisy minima by common standard normals bounds the change by the sum of changes
in their standard deviations. This also applies when some variances vanish. -/
theorem gauss_noisyMin_variance_le (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {j : ℕ} [NeZero j] (G : Config 1 → ℤ → ℝ) (hG : ∀ y, Integrable (G · y) P)
    (y : Fin j → ℤ) (u : Fin j → ℝ) (v w : Fin j → ℝ≥0) :
    |noisyMin P G y u v - noisyMin P G y u w| ≤
      (∫ c, |c| ∂gaussianReal 0 1) * ∑ i, |Real.sqrt (v i : ℝ) - Real.sqrt (w i : ℝ)| := by
  let ν := gaussIncrLaw (Fin j) 1
  let σ (b : Fin j → ℝ≥0) i := Real.sqrt (b i : ℝ)
  let f (b : Fin j → ℝ≥0) (i : Fin j) (z : Config 1 × (Fin j → ℝ)) :=
    u i + ∑ l ∈ Finset.Iio i, σ b l * z.2 l + G z.1 (y i) - G z.1 0
  have hξ (i : Fin j) : Integrable (fun z : Config 1 × (Fin j → ℝ) => z.2 i) (P.prod ν) :=
    ((measurePreserving_eval (fun _ : Fin j => gaussianReal 0 1) i).integrable_comp_of_integrable
      (gauss_integrable_gaussianReal_id 1)).comp_snd P
  have hf (b : Fin j → ℝ≥0) (i : Fin j) : Integrable (f b i) (P.prod ν) :=
    (((integrable_const _).add (integrable_finsetSum _ fun l _ =>
      (hξ l).const_mul _)).add ((hG (y i)).comp_fst ν)).sub ((hG 0).comp_fst ν)
  let D (z : Config 1 × (Fin j → ℝ)) :=
    ∑ i, |σ v i - σ w i| * |z.2 i|
  have hD : Integrable D (P.prod ν) :=
    integrable_finsetSum _ fun i _ => (hξ i).abs.const_mul _
  have hDb : ∀ᵐ z ∂P.prod ν, ∀ i, |f v i z - f w i z| ≤ D z := by
    filter_upwards with z i
    have hh : f v i z - f w i z = ∑ l ∈ Finset.Iio i, (σ v l - σ w l) * z.2 l := by
      dsimp [f]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hh]
    simpa only [D, abs_mul] using gauss_sum_noise_bound (fun l => (σ v l - σ w l) * z.2 l) i
  rw [gauss_noisyMin_stddev P G hG y u v, gauss_noisyMin_stddev P G hG y u w]
  change |(∫ z, ⨅ i, f v i z ∂P.prod ν) - ∫ z, ⨅ i, f w i z ∂P.prod ν| ≤ _
  refine (gauss_abs_integral_ciInf_sub_le (hf v) (hf w) hD hDb).trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => (hξ i).abs.const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, mul_comm, integral_fun_snd (fun ξ : Fin j → ℝ => |ξ i|), probReal_univ,
  one_smul]
  congr 1
  have h := measurePreserving_eval (fun _ : Fin j => gaussianReal 0 1) i
  have hm : Measurable (fun c : ℝ => |c|) := continuous_abs.measurable
  have he : ν.map (Function.eval i) = gaussianReal 0 1 := h.map_eq
  rw [← he]
  exact (integral_map (μ := ν) h.measurable.aemeasurable hm.aestronglyMeasurable).symm

/-- A zero variance in each interval recovers the original minimum. -/
theorem gauss_noisyMin_zero (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {j : ℕ} [NeZero j] (G : Config 1 → ℤ → ℝ) (hG : ∀ y, Integrable (G · y) P)
    (y : Fin j → ℤ) (u : Fin j → ℝ) :
    noisyMin P G y u (fun _ => 0) = ∫ ω, ⨅ l : Fin j, u l + G ω (y l) - G ω 0 ∂P := by
  rw [gauss_noisyMin_stddev P G hG]
  simp only [NNReal.coe_zero, Real.sqrt_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [integral_fun_fst (fun ω : Config 1 => ⨅ i : Fin j, u i + G ω (y i) - G ω 0),
    probReal_univ, one_smul]

/-- At the final sites, compare with pure Gaussian noise. A common profile value cancels in
expectation by stationarity. -/
theorem gauss_noisyMin_collapse (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {j : ℕ} [NeZero j] (G : Config 1 → ℤ → ℝ) (hG : ∀ y, Integrable (G · y) P)
    (y : Fin j → ℤ) (u : Fin j → ℝ) (v : Fin j → ℝ≥0) (a : ℤ)
    (hmean : (∫ ω, G ω a ∂P) = ∫ ω, G ω 0 ∂P)
    (D : Config 1 → ℝ) (hD : Integrable D P)
    (hbound : ∀ᵐ ω ∂P, ∀ i, |G ω (y i) - G ω a| ≤ D ω) :
    |noisyMin P G y u v - ∫ ξ, ⨅ i, u i + ∑ l ∈ Finset.Iio i, ξ l
      ∂(Measure.pi fun i => gaussianReal 0 (v i))| ≤ ∫ ω, D ω ∂P := by
  let ν := Measure.pi fun i => gaussianReal 0 (v i)
  let N (i : Fin j) (ξ : Fin j → ℝ) := u i + ∑ l ∈ Finset.Iio i, ξ l
  let f (i : Fin j) (z : Config 1 × (Fin j → ℝ)) := N i z.2 + G z.1 (y i) - G z.1 0
  let g (i : Fin j) (z : Config 1 × (Fin j → ℝ)) := N i z.2 + (G z.1 a - G z.1 0)
  have hN (i : Fin j) : Integrable (N i) ν :=
    (integrable_const _).add (integrable_finsetSum _ fun l _ =>
      ((measurePreserving_eval (fun i : Fin j => gaussianReal 0 (v i))
      l).integrable_comp_of_integrable
        (gauss_integrable_gaussianReal_id (v l))))
  have hf (i : Fin j) : Integrable (f i) (P.prod ν) :=
    (((hN i).comp_snd P).add ((hG (y i)).comp_fst ν)).sub ((hG 0).comp_fst ν)
  have hg (i : Fin j) : Integrable (g i) (P.prod ν) :=
    ((hN i).comp_snd P).add (((hG a).sub (hG 0)).comp_fst ν)
  have h := gauss_abs_integral_ciInf_sub_le hf hg (hD.comp_fst ν)
    (((measurePreserving_fst (μ := P) (ν := ν)).quasiMeasurePreserving.ae hbound).mono fun z hz i =>
    by
      simpa only [f, g, show ∀ a b c d : ℝ, a + b - c - (a + (d - c)) = b - d by
        intros; ring] using hz i)
  have he : (∫ z, ⨅ i, g i z ∂(P.prod ν)) = ∫ ξ, ⨅ i, N i ξ ∂ν := by
    simp_rw [g, gauss_ciInf_add]
    have hi : Integrable (fun z : Config 1 × (Fin j → ℝ) => G z.1 a - G z.1 0)
        (P.prod ν) := ((hG a).comp_fst ν).sub ((hG 0).comp_fst ν)
    rw [integral_add ((gauss_integrable_ciInf hN).comp_snd P) hi,
      integral_fun_snd (fun ξ => ⨅ i, N i ξ), integral_fun_fst (fun ω => G ω a - G ω 0),
      probReal_univ, probReal_univ, one_smul, one_smul,
      integral_sub (hG a) (hG 0), hmean, sub_self, add_zero]
  rwa [he, integral_fun_fst, probReal_univ, one_smul] at h

end FPPCurvature
