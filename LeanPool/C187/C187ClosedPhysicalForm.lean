/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ClosedFormGraph

/-! Common domain and shifted-form completeness for the physical Kato
perturbation, given the infinitesimal bound in the weak-gradient convention. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

variable {N M : ℕ}

/-- The physical infinitesimal relative form estimate in the manuscript's real
configuration coordinates and its half-Laplacian normalization. -/
def PhysicalRelativePairBound (N M : ℕ) (w : KatoPlane → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : ConfigurationL2 N M, HasL2WeakPartials u →
    WeightFinite (configurationPairWeight w) u ∧
      (∫ x, |configurationPairWeight w x| * u x ^ 2) ≤ ε * physicalKinetic u + C * ‖u‖ ^ 2

/-- Conversion from the nonnegative-integral convention of the heat-kernel
estimate to the real Bochner integrals of the actual form domain. -/
theorem physicalRelativePairBound_of_lintegral {w : KatoPlane → ℝ} (hw : Measurable w)
    (hrel : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : ConfigurationL2 N M, HasL2WeakPartials u →
      (∫⁻ x, ENNReal.ofReal |configurationPairWeight w x| * ‖u x‖ₑ ^ 2)
        ≤ ENNReal.ofReal (ε * physicalKinetic u + C * ‖u‖ ^ 2)) :
    PhysicalRelativePairBound N M w := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hrel ε hε
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  let f := fun x ↦ |configurationPairWeight w x| * u x ^ 2
  have hfn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hfm : AEStronglyMeasurable f volume :=
    ((continuous_abs.measurable.comp
      (measurable_configurationPairWeight hw)).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable u).pow 2)
  have hlin : (∫⁻ x, ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal (ε * physicalKinetic u + C * ‖u‖ ^ 2) := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal |configurationPairWeight w x| * ‖u x‖ₑ ^ 2 := by
        apply lintegral_congr
        intro x
        change ENNReal.ofReal (|configurationPairWeight w x| * u x ^ 2) = _
        rw [ENNReal.ofReal_mul (abs_nonneg _)]
        congr 1
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := hbound u hu
  have hinteg : Integrable f volume := ⟨hfm,
    (hasFiniteIntegral_iff_ofReal hfn).mpr (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hinteg, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hinteg hfn] at hlin
  have hkin : 0 ≤ physicalKinetic u := by
    unfold physicalKinetic
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      integral_nonneg fun x ↦ mul_self_nonneg (formPartials u i x))
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg hε.le hkin) (mul_nonneg hC.le (sq_nonneg _)))).mp hlin

/-- A relative pair bound gives the physical weighted form exactly the
oscillator form domain, uniformly in the coupling. -/
theorem physicalFormDomain_eq_oscillatorFormDomain {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy : ℝ) :
    physicalFormDomain (N := N) (M := M) ωx ωy w = oscillatorFormDomain ωx ωy := by
  obtain ⟨C, _, hC⟩ := hrel 1 zero_lt_one
  ext u
  constructor
  · rintro ⟨hD, hU, _, hp⟩
    exact ⟨hD, hU, by simp [WeightFinite], hp⟩
  · rintro ⟨hD, hU, _, hp⟩
    exact ⟨hD, hU, (hC u hD).1, hp⟩

/-- The shifted quadratic energy used in the closed-form criterion. -/
noncomputable def shiftedPhysicalEnergy (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (shift : ℝ) (u : ConfigurationL2 N M) : ℝ :=
  physicalForm ωx ωy g w u u + shift * ‖u‖ ^ 2

private theorem abs_pair_integral_le_absolute {u : ConfigurationL2 N M} {w : KatoPlane → ℝ} :
    |∫ x, configurationPairWeight w x * u x * u x| ≤
      ∫ x, |configurationPairWeight w x| * u x ^ 2 := by
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  change |configurationPairWeight w x * u x * u x| = |configurationPairWeight w x| * u x ^ 2
  rw [mul_assoc, abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg (u x))]

/-- The exact perturbed form with a mass shift has energy equivalent to the
complete physical oscillator graph energy. The bound is valid for each real coupling. -/
theorem exists_shiftedPhysicalEnergy_comparison {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ shift > (0 : ℝ), ∃ c > (0 : ℝ), ∀ z ∈ oscillatorGraph (N := N) (M := M) ωx ωy,
      (1 / 2) * oscillatorGraphEnergy z ≤ shiftedPhysicalEnergy ωx ωy g w shift z.1 ∧
      shiftedPhysicalEnergy ωx ωy g w shift z.1 ≤ c * oscillatorGraphEnergy z := by
  let ε : ℝ := 1 / (2 * (|g| + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : |g| * ε ≤ 1 / 2 := by
    unfold ε
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨C, hC₀, hC⟩ := hrel ε hε
  let shift := |g| * C + 1
  let c := 2 * |g| * C + 2
  have hsign : 0 ≤ |g| * C := mul_nonneg (abs_nonneg _) hC₀.le
  refine ⟨shift, by unfold shift; linarith, c, by unfold c; nlinarith, fun z hz ↦ ?_⟩
  let kin := (1 / 2) * ∑ i, ‖z.2.1 i‖ ^ 2
  let pair := ∫ x, configurationPairWeight w x * z.1 x * z.1 x
  have hkin : 0 ≤ kin := by
    unfold kin
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hK : physicalKinetic z.1 = kin := physicalKinetic_eq_graph hz
  have hD : HasL2WeakPartials z.1 := ⟨_, hz.1, fun i ↦ Lp.memLp (z.2.1 i)⟩
  have hbound : |pair| ≤ ε * kin + C * ‖z.1‖ ^ 2 := by
    rw [← hK]
    exact abs_pair_integral_le_absolute.trans (hC z.1 hD).2
  have hscaled : |g * pair| ≤ (1 / 2) * kin + (|g| * C) * ‖z.1‖ ^ 2 := by
    rw [abs_mul]
    calc
      _ ≤ |g| * (ε * kin + C * ‖z.1‖ ^ 2) := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
      _ = (|g| * ε) * kin + (|g| * C) * ‖z.1‖ ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right he hkin) le_rfl
  obtain ⟨hlo, hhi⟩ := abs_le.mp hscaled
  have htrap := oscillatorWeight_integral_eq_graph hz
  have hphysical : shiftedPhysicalEnergy ωx ωy g w shift z.1 =
      kin + ‖z.2.2‖ ^ 2 + g * pair + shift * ‖z.1‖ ^ 2 := by
    change physicalKinetic z.1 + (∫ x, oscillatorWeight ωx ωy x * z.1 x * z.1 x) +
      g * pair + shift * ‖z.1‖ ^ 2 = _
    rw [hK, htrap]
  have hosc : oscillatorGraphEnergy z = ‖z.1‖ ^ 2 + kin + ‖z.2.2‖ ^ 2 := rfl
  have hcK : (3 / 2 : ℝ) ≤ c := by unfold c; nlinarith
  have hcU : (1 : ℝ) ≤ c := hcK.trans' (by norm_num)
  have hcM : 2 * |g| * C + 1 ≤ c := by unfold c; linarith
  rw [hphysical, hosc]
  constructor
  · unfold shift
    nlinarith only [hlo, hkin, sq_nonneg ‖z.1‖, sq_nonneg ‖z.2.2‖]
  · calc
      _ ≤ (3 / 2) * kin + ‖z.2.2‖ ^ 2 + (2 * |g| * C + 1) * ‖z.1‖ ^ 2 := by
        unfold shift
        nlinarith only [hhi]
      _ ≤ c * (‖z.1‖ ^ 2 + kin + ‖z.2.2‖ ^ 2) := by
        nlinarith only [mul_le_mul_of_nonneg_right hcK hkin,
          mul_le_mul_of_nonneg_right hcU (sq_nonneg ‖z.2.2‖),
          mul_le_mul_of_nonneg_right hcM (sq_nonneg ‖z.1‖)]

/-- Closedness of the exact physical Schrödinger form in its real antisymmetric
sector. Every Cauchy sequence for the shifted form energy has a physical-domain
limit, both in L² and in that shifted energy. -/
theorem physicalForm_closed_of_relativePairBound {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ shift > (0 : ℝ),
      (∀ u ∈ physicalFormDomain (N := N) (M := M) ωx ωy w,
        (1 / 4) * ‖u‖ ^ 2 ≤ shiftedPhysicalEnergy ωx ωy g w shift u) ∧
      ∀ u : ℕ → ConfigurationL2 N M,
        (∀ n, u n ∈ physicalFormDomain ωx ωy w) →
        (∀ ε > (0 : ℝ), ∃ k, ∀ a ≥ k, ∀ b ≥ k,
          shiftedPhysicalEnergy ωx ωy g w shift (u a - u b) < ε) →
        ∃ U ∈ physicalFormDomain ωx ωy w, Tendsto u atTop (𝓝 U) ∧
          Tendsto (fun n ↦ shiftedPhysicalEnergy ωx ωy g w shift (u n - U)) atTop (𝓝 0) := by
  obtain ⟨shift, hs, c, _, hc⟩ := exists_shiftedPhysicalEnergy_comparison hrel ωx ωy g
  have hdom := physicalFormDomain_eq_oscillatorFormDomain hrel ωx ωy
  have hle (z : OscillatorGraphSpace N M) (hz : z ∈ oscillatorGraph ωx ωy) :
      ‖z‖ ^ 2 ≤ 4 * shiftedPhysicalEnergy ωx ωy g w shift z.1 := by
    linarith only [norm_sq_le_two_oscillatorGraphEnergy z, (hc z hz).1]
  refine ⟨shift, hs, ?_, ?_⟩
  · intro u hu
    rw [hdom] at hu
    obtain ⟨z, hz, rfl⟩ := mem_oscillatorFormDomain_iff.mp hu
    have hm := (sq_le_sq₀ (norm_nonneg z.1) (norm_nonneg z)).2 (norm_fst_le z)
    linarith only [hle z hz, hm]
  · intro u hu hCauchy
    have hg n := mem_oscillatorFormDomain_iff.mp (hdom ▸ hu n)
    choose z hz hproj using hg
    have hgc : CauchySeq z := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨k, hk⟩ := hCauchy (ε ^ 2 / 4) (by positivity)
      refine ⟨k, fun a ha b hb ↦ ?_⟩
      have hd := hle (z a - z b) (sub_mem_oscillatorGraph (hz a) (hz b))
      have hclose := hk a ha b hb
      change ‖z a - z b‖ ^ 2 ≤ 4 * shiftedPhysicalEnergy ωx ωy g w shift
        ((z a).1 - (z b).1) at hd
      rw [hproj a, hproj b] at hd
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith only [hd, hclose])
    obtain ⟨Z, hZ, hzlim⟩ := cauchySeq_tendsto_of_isComplete (isComplete_oscillatorGraph ωx ωy)
        hz hgc
    refine ⟨Z.1, hdom.symm ▸ mem_oscillatorFormDomain_iff.mpr ⟨Z, hZ, rfl⟩, ?_, ?_⟩
    · exact (continuous_fst.continuousAt.tendsto.comp hzlim).congr hproj
    · have hglim : Tendsto (fun n ↦ oscillatorGraphEnergy (z n - Z)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self, oscillatorGraphEnergy_zero] using
          (continuous_oscillatorGraphEnergy.continuousAt.tendsto.comp
            (hzlim.sub (tendsto_const_nhds (x := Z))))
      have hlo n : 0 ≤ shiftedPhysicalEnergy ωx ωy g w shift (u n - Z.1) := by
        have hh := hle (z n - Z) (sub_mem_oscillatorGraph (hz n) hZ)
        change ‖z n - Z‖ ^ 2 ≤ 4 * shiftedPhysicalEnergy ωx ωy g w shift ((z n).1 - Z.1) at hh
        rw [hproj n] at hh
        linarith only [hh, sq_nonneg ‖z n - Z‖]
      have hhi n : shiftedPhysicalEnergy ωx ωy g w shift (u n - Z.1) ≤
          c * oscillatorGraphEnergy (z n - Z) := by
        have hh := (hc (z n - Z) (sub_mem_oscillatorGraph (hz n) hZ)).2
        change shiftedPhysicalEnergy ωx ωy g w shift ((z n).1 - Z.1) ≤ _ at hh
        rwa [hproj n] at hh
      exact squeeze_zero hlo hhi (by simpa only [mul_zero] using hglim.const_mul c)

end C187.PassB

end
