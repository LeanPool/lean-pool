/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.Rellich
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents

/-! # Zero Limits: Strong Values -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:zero-limits#strong-values`.
On the compactness subsequence, the subcritical bounds give strong convergence of the values
at every subcritical exponent. -/
theorem lem_zero_limits.strong_values {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (U : ℕ → (Fin n → ℝ) → ℝ) (DU : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (W : (Fin n → ℝ) → ℝ)
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      Tendsto (fun j => U j x) atTop (𝓝 (W x)))
    (_hL1 : Tendsto (fun j => eLpNorm (fun x => U j x - W x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hb : ∀ (r : ℝ) (hr : 1 ≤ r), r < sStar n p hp hpn →
      ∃ C : NNReal, ∀ j, MemSobolev Ω r hr (U j) (DU j) ∧
        eLpNorm (U j) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) +
          eLpNorm (DU j) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
          (C : ENNReal)) :
    ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      MemLp W (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Tendsto (fun j => eLpNorm (fun x => U j x - W x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
  intro s hs hsStar
  obtain ⟨r, hsr, hrStar⟩ := exists_between hsStar
  obtain ⟨C, hC⟩ := hb r (hs.trans hsr.le) hrStar
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩb.measure_lt_top (μ := volume)⟩
  let V : ℕ → Lp ℝ (ENNReal.ofReal r) μ := fun j => (hC j).1.1.toLp (U j)
  have heq : ∀ j, (V j : (Fin n → ℝ) → ℝ) =ᵐ[μ] U j :=
    fun j => (hC j).1.1.coeFn_toLp
  have hVr : ∀ j, eLpNorm (V j : (Fin n → ℝ) → ℝ) (ENNReal.ofReal r) μ ≤ (C : ENNReal) :=
    fun j => (eLpNorm_congr_ae (heq j)).trans_le
      ((le_self_add (α := ENNReal)).trans (hC j).2)
  have hVs : ∀ j, MemLp (V j : (Fin n → ℝ) → ℝ) (ENNReal.ofReal s) μ :=
    fun j => (Lp.memLp (V j)).mono_exponent (ENNReal.ofReal_le_ofReal hsr.le)
  have hVae : ∀ᵐ x ∂μ, Tendsto (fun j => V j x) atTop (𝓝 (W x)) := by
    filter_upwards [ae_all_iff.2 heq, hae] with x hx hWx
    simpa only [hx] using hWx
  have hUI : UnifIntegrable (fun j x => V j x) (ENNReal.ofReal s) μ :=
    DC2_unifIntegrable hs hsr (fun j => Lp.stronglyMeasurable (V j)) C.2
      (by simpa using hVr)
  have hc : TendstoInMeasure μ (fun j x => V j x) atTop W :=
    tendstoInMeasure_of_tendsto_ae (fun j => (hVs j).aestronglyMeasurable) hVae
  have hD (j : ℕ) :
      eLpNorm (V j : (Fin n → ℝ) → ℝ) (ENNReal.ofReal s) μ ≤
        (C : ENNReal) * μ Set.univ ^ ((ENNReal.ofReal s).toReal⁻¹ -
          (ENNReal.ofReal r).toReal⁻¹) := by
    simpa only [one_div] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hsr.le)
      (hVs j).aestronglyMeasurable).trans (mul_le_mul' (hVr j) le_rfl)
  have hDfin : (C : ENNReal) * μ Set.univ ^ ((ENNReal.ofReal s).toReal⁻¹ -
      (ENNReal.ofReal r).toReal⁻¹) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg ?_
        (measure_ne_top μ _))
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ s),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ r)]
    exact sub_nonneg.2 (inv_anti₀ (by linarith) hsr.le)
  have hW : MemLp W (ENNReal.ofReal s) μ :=
    UniformIntegrable.memLp_of_tendstoInMeasure
      ⟨hUI, ((C : ENNReal) * μ Set.univ ^ ((ENNReal.ofReal s).toReal⁻¹ -
        (ENNReal.ofReal r).toReal⁻¹)).toNNReal, fun j => by
          rw [ENNReal.coe_toNNReal hDfin]
          exact hD j⟩ hc
  refine ⟨hW, (tendsto_Lp_finite_of_tendstoInMeasure
    (by simpa using ENNReal.ofReal_le_ofReal hs) ENNReal.ofReal_ne_top
    (fun j => (hVs j).aestronglyMeasurable) hW hUI hc).congr fun j => ?_⟩
  exact eLpNorm_congr_ae ((heq j).sub (EventuallyEq.refl _ _))

end PLaplace.Paper

end
