/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Compact
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Quotient

/-! # Sc R: Trace Removal -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem tendsto_smaller_seminorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {s p : ℝ} (hs : 1 ≤ s) (hsp : s ≤ p)
    {f : ℕ → α → E} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (ht : Tendsto (fun j => eLpNorm (f j) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hp₀ : 0 < p := hs₀.trans_le hsp
  have hK : μ Set.univ ^ (1 / (ENNReal.ofReal s).toReal - 1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top μ _)
    rw [ENNReal.toReal_ofReal hs₀.le, ENNReal.toReal_ofReal hp₀.le]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hs₀ hsp)
  have htK := ENNReal.Tendsto.mul_const ht (Or.inr hK)
  rw [zero_mul] at htK
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htK (fun _ => zero_le)
    fun j => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hsp) (hf j)

private theorem tendsto_seminorm_sub {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {s : ℝ≥0∞} (hs : 1 ≤ s) {f g : ℕ → α → E}
    (hft : Tendsto (fun j => eLpNorm (f j) s μ) atTop (𝓝 0))
    (hgt : Tendsto (fun j => eLpNorm (g j) s μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j - g j) s μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hft.add hgt) (fun _ => zero_le) fun j => ?_
  simpa only [sub_eq_add_neg, eLpNorm_neg] using
    (eLpNorm_add_le (f := f j) (g := -g j) hs)

private theorem shifted_convergence {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) (U Gs : ℕ → SobolevSpace Ω p) (G : SobolevSpace Ω p)
    (u : (Fin n → ℝ) → ℝ) (Du : (Fin n → ℝ) → (Fin n → ℝ))
    (hGs : Tendsto Gs atTop (𝓝 G))
    (hU : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs u Du ∧
      Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - Du x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs (fun x => u x - G.value x) (fun x => Du x - WithLp.ofLp (G.grad x)) ∧
      Tendsto (fun j => eLpNorm (fun x => (U j - Gs j).value x - (u x - G.value x))
        (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm
        (fun x => WithLp.ofLp ((U j - Gs j).grad x) - (Du x - WithLp.ofLp (G.grad x)))
        (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  intro s hs hsStar
  have hsp := hsStar.le.trans (sStar_spec n p hp hpn).2.le
  have hexp : ENNReal.ofReal s ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hsp
  have hs₁ : 1 ≤ ENNReal.ofReal s := ENNReal.one_le_ofReal.mpr hs
  obtain ⟨hu, huv, hug⟩ := hU s hs hsStar
  have hG := memSobolev_of_sobolevSpace G
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  have grad_mem (W : SobolevSpace Ω p) := (memSobolev_of_sobolevSpace W).2.1
  refine ⟨⟨hu.1.sub (hG.1.mono_exponent hexp), hu.2.1.sub (hG.2.1.mono_exponent hexp),
    hasWeakGradient_sub hu.2.2 hG.2.2⟩, ?_, ?_⟩
  · have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (continuous_sobolev_value.continuousAt.tendsto.comp hGs)
    have hsmall := tendsto_smaller_seminorm hs hsp
      (fun j => (Lp.aestronglyMeasurable (Gs j).value).sub (Lp.aestronglyMeasurable G.value)) hh
    refine (tendsto_seminorm_sub hs₁
      huv hsmall).congr fun j => ?_
    apply eLpNorm_congr_ae
    have hsub : (U j - Gs j).value = (U j).value - (Gs j).value := rfl
    filter_upwards [Lp.coeFn_sub (U j).value (Gs j).value] with x hx
    simp only [hsub, hx, Pi.sub_apply]
    abel
  · let Q := fun j x => WithLp.ofLp ((Gs j).grad x) - WithLp.ofLp (G.grad x)
    have hgrad := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (continuous_sobolev_grad.continuousAt.tendsto.comp hGs)
    have hbound (j : ℕ) :
        eLpNorm (Q j) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal ‖e‖ *
            eLpNorm (fun x => (Gs j).grad x - G.grad x) (ENNReal.ofReal p) μ := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (((grad_mem (Gs j)).sub (grad_mem G)).aestronglyMeasurable) (ae_of_all _ fun x => ?_) _
      change ‖e ((Gs j).grad x) - e (G.grad x)‖ ≤ ‖e‖ * ‖(Gs j).grad x - G.grad x‖
      rw [← map_sub]
      exact e.le_opNorm _
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖e‖) hgrad
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    have hQm (j : ℕ) := ((grad_mem (Gs j)).sub (grad_mem G)).aestronglyMeasurable
    have hsmall := tendsto_smaller_seminorm hs hsp hQm
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hbound)
    refine (tendsto_seminorm_sub hs₁
      hug hsmall).congr fun j => ?_
    apply eLpNorm_congr_ae
    have hsub : (U j - Gs j).grad = (U j).grad - (Gs j).grad := rfl
    filter_upwards [Lp.coeFn_sub (U j).grad (Gs j).grad] with x hx
    simp only [hsub, hx, Pi.sub_apply, WithLp.ofLp_sub]
    abel

/-- `eq:sc-R#trace-removal`. Remove the traces along one further
subsequence, with a common integrable gradient majorant. In Neumann the lifts are zero and
the majorant is one, so the normalized sequence itself is retained. -/
theorem eq_sc_R.trace_removal {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (U : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ)
    (Du : (Fin n → ℝ) → (Fin n → ℝ)) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    (∀ᵐ x ∂μ, Tendsto (fun j => (U j).value x) atTop (𝓝 (u x))) →
    (∀ᵐ x ∂μ, Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (Du x))) →
    (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolev Ω s hs u Du ∧
      Tendsto (fun j =>
        eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s) μ +
          eLpNorm (fun x => len (WithLp.ofLp ((U j).grad x) - Du x))
            (ENNReal.ofReal s) μ) atTop (𝓝 0)) →
    let removed (τ : ℕ → ℕ) (G : SobolevSpace Ω p) (Gs : ℕ → SobolevSpace Ω p)
        (H : (Fin n → ℝ) → ℝ) :=
      let v := fun j => U (τ j) - Gs (τ j)
      let v₀ := fun x => u x - G.value x
      let Dv₀ := fun x => Du x - WithLp.ofLp (G.grad x)
      MemLp H (ENNReal.ofReal p) μ ∧
      (∀ j, v j ∈ P.testSubmodule Ω p) ∧
      (∀ᵐ x ∂μ, 1 ≤ H x ∧ len (WithLp.ofLp (G.grad x)) ≤ H x ∧
        (∀ j, len (WithLp.ofLp ((Gs (τ j)).grad x)) ≤ H x) ∧
        Tendsto (fun j => WithLp.ofLp ((Gs (τ j)).grad x)) atTop (𝓝 (WithLp.ofLp (G.grad x)))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j => (v j).value x) atTop (𝓝 (v₀ x))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j => WithLp.ofLp ((v j).grad x)) atTop (𝓝 (Dv₀ x))) ∧
      ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        MemSobolev Ω s hs v₀ Dv₀ ∧
        Tendsto (fun j => eLpNorm (fun x => (v j).value x - v₀ x) (ENNReal.ofReal s) μ)
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((v j).grad x) - Dv₀ x)
          (ENNReal.ofReal s) μ) atTop (𝓝 0)
    match P with
    | .dirichlet =>
      ∀ (g : TraceSpace Ω hΩb hΩL p) (gs : ℕ → TraceSpace Ω hΩb hΩL p),
        (∀ j, Submodule.Quotient.mk (U j) = gs j) → Tendsto gs atTop (𝓝 g) →
        ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
        ∃ Gs : ℕ → SobolevSpace Ω p,
          (∀ j, Submodule.Quotient.mk (Gs j) = gs j ∧ ‖Gs j - G‖ ≤ 2 * ‖gs j - g‖) ∧
          Tendsto Gs atTop (𝓝 G) ∧
          ∃ (τ : ℕ → ℕ) (H : (Fin n → ℝ) → ℝ), StrictMono τ ∧ removed τ G Gs H
    | .neumann =>
      (∀ j, ∫ x, (U j).value x ∂μ = 0) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ removed τ 0 (fun _ => 0) (fun _ => 1) ∧
        (∀ j, ∫ x, (U (τ j) - 0).value x ∂μ = 0) ∧
        ∫ x, u x - (0 : SobolevSpace Ω p).value x ∂μ = 0 := by
  dsimp only
  intro hv hd hnorm
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hs (s : ℝ) (hs₁ : 1 ≤ s) (hlt : s < sStar n p hp hpn) :
      MemSobolev Ω s hs₁ u Du ∧
      Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s) μ)
        atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - Du x)
        (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
    obtain ⟨hu, ht⟩ := hnorm s hs₁ hlt
    refine ⟨hu, ?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) (fun _ => le_self_add)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) fun j => ?_
      have h :=
        eLpNorm_mono_ae_real (p := ENNReal.ofReal s)
          (((memSobolev_of_sobolevSpace (U j)).2.1).aestronglyMeasurable.sub
              hu.2.1.aestronglyMeasurable)
          (ae_of_all μ fun x => norm_le_len (WithLp.ofLp ((U j).grad x) - Du x))
      exact h.trans le_add_self
  have all_shifts (τ : ℕ → ℕ) (hτ : StrictMono τ) (G : SobolevSpace Ω p)
      (Gs : ℕ → SobolevSpace Ω p) (hGs : Tendsto Gs atTop (𝓝 G))
      (hGv : ∀ᵐ x ∂μ, Tendsto (fun j => (Gs (τ j)).value x) atTop (𝓝 (G.value x)))
      (hGd : ∀ᵐ x ∂μ, Tendsto (fun j => WithLp.ofLp ((Gs (τ j)).grad x)) atTop
        (𝓝 (WithLp.ofLp (G.grad x)))) :
      let v := fun j => U (τ j) - Gs (τ j)
      (∀ᵐ x ∂μ, Tendsto (fun j => (v j).value x) atTop (𝓝 (u x - G.value x))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j => WithLp.ofLp ((v j).grad x)) atTop
        (𝓝 (Du x - WithLp.ofLp (G.grad x)))) ∧
      (∀ (s : ℝ) (hs₁ : 1 ≤ s), s < sStar n p hp hpn →
        MemSobolev Ω s hs₁ (fun x => u x - G.value x)
          (fun x => Du x - WithLp.ofLp (G.grad x)) ∧
        Tendsto (fun j => eLpNorm (fun x => (v j).value x - (u x - G.value x)) (ENNReal.ofReal s) μ)
          atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun x => WithLp.ofLp ((v j).grad x) - (Du x - WithLp.ofLp (G.grad x)))
          (ENNReal.ofReal s) μ) atTop (𝓝 0)) := by
    have hshift := shifted_convergence Ω hΩb p hp hpn (U ∘ τ) (Gs ∘ τ) G u Du
      (hGs.comp hτ.tendsto_atTop)
      (fun s hs₁ hlt => let h := hs s hs₁ hlt
        ⟨h.1, h.2.1.comp hτ.tendsto_atTop, h.2.2.comp hτ.tendsto_atTop⟩)
    refine ⟨?_, ?_, hshift⟩
    · have hsub : ∀ᵐ x ∂μ, ∀ j, (U (τ j) - Gs (τ j)).value x =
          (U (τ j)).value x - (Gs (τ j)).value x := by
        rw [ae_all_iff]
        intro j
        exact Lp.coeFn_sub _ _
      filter_upwards [hv, hGv, hsub] with x hx hGx he
      simp only [he]
      exact (hx.comp hτ.tendsto_atTop).sub hGx
    · have hsub : ∀ᵐ x ∂μ, ∀ j, (U (τ j) - Gs (τ j)).grad x =
          (U (τ j)).grad x - (Gs (τ j)).grad x := by
        rw [ae_all_iff]
        intro j
        exact Lp.coeFn_sub _ _
      filter_upwards [hd, hGd, hsub] with x hx hGx he
      simp only [he, WithLp.ofLp_sub]
      exact (hx.comp hτ.tendsto_atTop).sub hGx
  cases P with
  | dirichlet =>
    intro g gs hU hgs G hG
    have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
    obtain ⟨Gs, hGs, hGt⟩ := exists_lifts_tendsto hn Ω hΩb hΩL p (by linarith) g gs hgs G hG
    obtain ⟨σ, _, hσ, hσv, _⟩ := exists_dominated_subsubsequence
      (fun j => (Gs j).value) G.value (continuous_sobolev_value.continuousAt.tendsto.comp hGt)
      id strictMono_id
    obtain ⟨τ, H, hτ, hae, hH⟩ := exists_dominated_subsubsequence
      (fun j => (Gs j).grad) G.grad (continuous_sobolev_grad.continuousAt.tendsto.comp hGt)
      σ hσ
    have hmajor : ∀ᵐ x ∂μ, 1 ≤ H x ∧ len (WithLp.ofLp (G.grad x)) ≤ H x ∧
        (∀ j, len (WithLp.ofLp ((Gs (σ (τ j))).grad x)) ≤ H x) ∧
        Tendsto (fun j => WithLp.ofLp ((Gs (σ (τ j))).grad x)) atTop (𝓝 (WithLp.ofLp (G.grad
            x))) := by
      filter_upwards [hae, hH (measure_lt_top μ _)] with x hx h1
      refine ⟨h1, ?_, ?_, (PiLp.continuous_ofLp 2 _).continuousAt.tendsto.comp hx.2.2.2⟩
      · simpa only [← norm_toLp_eq_len, WithLp.toLp_ofLp] using hx.2.1
      · intro j
        simpa only [← norm_toLp_eq_len, WithLp.toLp_ofLp] using hx.2.2.1 j
    have hGv : ∀ᵐ x ∂μ, Tendsto (fun j => (Gs (σ (τ j))).value x) atTop (𝓝 (G.value x)) :=
      hσv.mono fun _ hx => hx.2.2.2.comp hτ.tendsto_atTop
    refine ⟨Gs, hGs, hGt, σ ∘ τ, H, hσ.comp hτ, Lp.memLp H, ?_, hmajor,
      all_shifts (σ ∘ τ) (hσ.comp hτ) G Gs hGt hGv (hmajor.mono fun _ hx => hx.2.2.2)⟩
    intro j
    exact (Submodule.Quotient.eq _).mp ((hU _).trans (hGs _).1.symm)
  | neumann =>
    intro hmean
    have hmajor : ∀ᵐ x ∂μ, 1 ≤ (1 : ℝ) ∧
        len (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)) ≤ 1 ∧
        (∀ _j : ℕ, len (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)) ≤ 1) ∧
        Tendsto (fun _ : ℕ => WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)) atTop
          (𝓝 (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x))) := by
      have hg : (0 : SobolevSpace Ω p).grad = 0 := rfl
      rw [hg]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ] with x hx
      change (0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) μ) x = 0 at hx
      simp only [hx, WithLp.ofLp_zero, len_zero, zero_le_one, le_refl, implies_true,
        tendsto_const_nhds, and_self]
    have hshift := all_shifts id strictMono_id 0 (fun _ => 0) tendsto_const_nhds
      (ae_of_all _ fun _ => tendsto_const_nhds) (hmajor.mono fun _ hx => hx.2.2.2)
    refine ⟨id, strictMono_id, ⟨memLp_const _, fun _ => Submodule.mem_top, hmajor, hshift⟩,
      by simpa using hmean, ?_⟩
    have hsStar : 1 < sStar n p hp hpn := (by linarith : 1 < p - 1).trans
      (sStar_spec n p hp hpn).1
    have h := hs 1 le_rfl hsStar
    have hconv : Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) 1 μ)
        atTop (𝓝 0) := by simpa only [ENNReal.ofReal_one] using h.2.1
    have hlim := tendsto_integral_of_L1' (F := fun j x => (U j).value x) u
      (Eventually.of_forall fun j => (Lp.memLp (U j).value).integrable
        (ENNReal.one_le_ofReal.mpr (Fact.out : 1 ≤ p)))
      (hconv.congr fun j => congrArg (fun f => eLpNorm f 1 μ) (funext fun x =>
        (Pi.sub_apply (fun x => (U j).value x) u x).symm))
    have hv0 : (0 : SobolevSpace Ω p).value = 0 := rfl
    rw [integral_congr_ae (show (fun x => u x - (0 : SobolevSpace Ω p).value x) =ᵐ[μ] u by
      rw [hv0]
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal p) μ] with x hx
      exact sub_eq_self.mpr hx)]
    exact tendsto_nhds_unique hlim (by simpa only [hmean] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

end PLaplace.Paper

end
