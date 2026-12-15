/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.LinearNormalCrop
public import LeanPool.C182DirectionalRank.C182Rank.FourierRepresentative

/-! A clipped normal mode has an actual L¹∩L² density, supported
pointwise in its exact cyclic band, whose inverse represents the mode. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set FourierTransform
open scoped FourierTransform ENNReal
theorem cycleBand_measure_lt_top (p L : ℝ) : volume (cycleBand p L)<⊤ := by
  let D := Icc ((p-L)/(2*Real.pi)) ((p+L)/(2*Real.pi))
  have pos : 0<2*Real.pi := by positivity
  have sub : cycleBand p L ⊆ D := by
    intro x hx; change -L < 2*Real.pi*x-p ∧ 2*Real.pi*x-p≤L at hx
    constructor
    · apply (div_le_iff₀ pos).mpr; linarith only [hx.1, mul_comm (2*Real.pi) x]
    · apply (le_div_iff₀ pos).mpr; linarith only [hx.2, mul_comm (2*Real.pi) x]
  exact (measure_mono sub).trans_lt isCompact_Icc.measure_lt_top

theorem compact_density_of_band {p L : ℝ} (v : NormalL2) (g : ℝ → ℂ)
    (spec : ⇑(𝓕 v : NormalL2) =ᵐ[volume] (cycleBand p L).indicator g) :
    ∃ q : ℝ → ℂ, Integrable q ∧ MemLp q 2 ∧ (∀ x, x∉cycleBand p L → q x=0) ∧
      ⇑v =ᵐ[volume] (𝓕⁻ q : ℝ → ℂ) := by
  let S := cycleBand p L
  let f := S.indicator g
  have hS := cycleBand_measurable p L
  have h2 : MemLp f 2 := (memLp_congr_ae spec).mp (Lp.memLp _)
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
      (cycleBand_measure_lt_top p L).ne
  have hf : S.indicator f=f := by ext x; by_cases hx : x∈S <;> simp [f,hx]
  have h1 : Integrable f := by
    rw [←hf,integrable_indicator_iff hS]; exact (h2.restrict S).integrable (by norm_num)
  refine ⟨f,h1,h2,fun x hx => indicator_of_notMem hx _,?_⟩
  have eq' : h2.toLp f = 𝓕 v := Lp.ext (h2.coeFn_toLp.trans spec.symm)
  have inv := C182Rank.unitary_eq_classical_inverse_ae h1 h2
  rwa [eq',fourierInv_fourier_eq] at inv

end U22P
