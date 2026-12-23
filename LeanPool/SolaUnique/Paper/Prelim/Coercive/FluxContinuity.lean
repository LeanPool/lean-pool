/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Coercive: Flux Continuity -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem memLp_growth_majorant {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {r s : ℝ} (hs : 0 < s) (Λ : ℝ)
    {G : X → E} (hG : MemLp G (ENNReal.ofReal r) μ) :
    MemLp (fun x => Λ * (1 + ‖G x‖ ^ s)) (ENNReal.ofReal (r / s)) μ := by
  have hpow := hG.norm_rpow_div (ENNReal.ofReal s)
  rw [ENNReal.toReal_ofReal hs.le, ← ENNReal.ofReal_div_of_pos hs] at hpow
  exact ((memLp_const (1 : ℝ)).add hpow).const_mul Λ

/-- `lem:coercive#flux-continuity`: on a measurable
finite-volume subset of `Q`, strong `Lʳ` convergence implies strong flux convergence in
`L^{r/(p-1)}`. The Euclidean norm is used via `WithLp.toLp 2` on coordinate vectors. -/
theorem lem_coercive.flux_continuity {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Q a) (hgrowth : SatisfiesGrowth Q p hp hpn ν Λ hν hνΛ a)
    (r : ℝ) (hr : p - 1 ≤ r)
    (D : Set (Fin n → ℝ)) (hD : D ⊆ Q) (hDm : NullMeasurableSet D volume) (hDfin : volume D < ⊤)
    (ξj : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (ξ : (Fin n → ℝ) → (Fin n → ℝ)) :
    let μ := volume.restrict D
    let V (u : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun x => WithLp.toLp 2 (u x)
    let A (u : (Fin n → ℝ) → (Fin n → ℝ)) := V (fun x => a x (u x))
    (∀ j, MemLp (V (ξj j)) (ENNReal.ofReal r) μ) →
    MemLp (V ξ) (ENNReal.ofReal r) μ →
    Tendsto (fun j => eLpNorm (V (ξj j) - V ξ) (ENNReal.ofReal r) μ) atTop (𝓝 0) →
    (∀ j, MemLp (A (ξj j)) (ENNReal.ofReal (r / (p - 1))) μ) ∧
    MemLp (A ξ) (ENNReal.ofReal (r / (p - 1))) μ ∧
    Tendsto (fun j => eLpNorm (A (ξj j) - A ξ) (ENNReal.ofReal (r / (p - 1))) μ) atTop
      (𝓝 0) := by
  intro μ V A hξj hξ hconv
  have hμ : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hD le_rfl
  have hμfin : μ Set.univ < ⊤ := by
    simpa only [μ, Measure.restrict_apply₀' hDm, Set.univ_inter] using hDfin
  let : IsFiniteMeasure μ := ⟨hμfin⟩
  have hs : 0 < p - 1 := by linarith
  have hΛ : 0 ≤ Λ := hν.le.trans hνΛ.le
  let : Fact (1 ≤ r) := ⟨by linarith⟩
  let : Fact (1 ≤ r / (p - 1)) := ⟨(one_le_div hs).2 hr⟩
  have hac : ∀ᵐ x ∂μ, Continuous (a x) := ae_mono hμ ha.2
  have hbound : ∀ᵐ x ∂μ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [ae_mono hμ hgrowth] with x hx z
    exact (hx z z z).1
  have hnorm (u : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
      ‖V u x‖ = len (u x) := norm_toLp_eq_len _
  have hfluxNorm : ∀ᵐ x ∂μ, ∀ u, ‖A u x‖ ≤ Λ * (1 + ‖V u x‖ ^ (p - 1)) := by
    filter_upwards [hbound] with x hx u
    rw [show ‖A u x‖ = len (a x (u x)) from norm_toLp_eq_len _, hnorm]
    exact hx (u x)
  have hmem (u : (Fin n → ℝ) → (Fin n → ℝ))
      (hu : MemLp (V u) (ENNReal.ofReal r) μ) :
      MemLp (A u) (ENNReal.ofReal (r / (p - 1))) μ := by
    have humeas : AEStronglyMeasurable u μ :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hu.aestronglyMeasurable
    have hameas := aestronglyMeasurable_comp_of_caratheodory
      (fun z => (ha.1 z).mono_measure hμ) hac humeas
    apply (memLp_growth_majorant hs Λ hu).of_le
      ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hameas)
    filter_upwards [hfluxNorm] with x hx
    exact (hx u).trans (Real.le_norm_self _)
  have hAj := fun j => hmem (ξj j) (hξj j)
  have hA := hmem ξ hξ
  refine ⟨hAj, hA, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hAj _ hA).1 ?_⟩
  have hZ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hξj _ hξ).2 hconv
  refine Filter.tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ, H, _, hH, _⟩ :=
    exists_dominated_subsubsequence _ _ (hZ.comp hσ) id strictMono_id
  have hξjeq : ∀ᵐ x ∂μ, ∀ j, (hξj j).toLp (V (ξj j)) x = V (ξj j) x :=
    ae_all_iff.2 fun j => (hξj j).coeFn_toLp
  have hAjeq : ∀ᵐ x ∂μ, ∀ j, (hAj j).toLp (A (ξj j)) x = A (ξj j) x :=
    ae_all_iff.2 fun j => (hAj j).coeFn_toLp
  have hB := memLp_growth_majorant hs Λ (Lp.memLp H)
  refine ⟨τ, tendsto_Lp_of_dominated _ _ (hB.toLp _) ?_ ?_⟩
  · filter_upwards [hH, hξjeq, hξ.coeFn_toLp, hAjeq, hA.coeFn_toLp, hB.coeFn_toLp, hfluxNorm]
      with x hHx hξjx hξx hAjx hAx hBx hflux
    have bound (u : (Fin n → ℝ) → (Fin n → ℝ)) (hu : ‖V u x‖ ≤ H x) :
        ‖A u x‖ ≤ Λ * (1 + ‖H x‖ ^ (p - 1)) :=
      (hflux u).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _)
          (hu.trans (Real.le_norm_self _)) hs.le)) hΛ)
    refine ⟨fun k => ?_, ?_⟩
    · rw [hAjx, hBx]
      exact bound _ (by simpa only [Function.comp_apply, id_eq, hξjx] using hHx.2.2.1 k)
    · rw [hAx, hBx]
      exact bound _ (by simpa only [hξx] using hHx.2.1)
  · filter_upwards [hH, hξjeq, hξ.coeFn_toLp, hAjeq, hA.coeFn_toLp, hac]
      with x hHx hξjx hξx hAjx hAx hax
    have hpoint : Tendsto (fun k => V (ξj (σ (τ k))) x) atTop (𝓝 (V ξ x)) := by
      simpa only [Function.comp_apply, id_eq, hξjx, hξx] using hHx.2.2.2
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) =>
        WithLp.toLp 2 (a x (WithLp.ofLp z)) :=
      (PiLp.continuous_toLp 2 _).comp (hax.comp (PiLp.continuous_ofLp 2 _))
    rw [hAx]
    exact ((hcont.tendsto _).comp hpoint).congr fun k => (hAjx _).symm

end PLaplace.Paper

end
