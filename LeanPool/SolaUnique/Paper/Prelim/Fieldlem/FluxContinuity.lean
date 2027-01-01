/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanPool.SolaUnique.Library.Classical.DominatedSubsequence
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Fieldlem: Flux Continuity -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem memLp_centered_majorant {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {r s : ℝ} (hs : 0 < s) (Λ : ℝ) {G : X → E}
    (hG : MemLp G (ENNReal.ofReal r) μ) :
    MemLp (fun x => Λ * ‖G x‖ ^ s) (ENNReal.ofReal (r / s)) μ := by
  have hpow := hG.norm_rpow_div (q := ENNReal.ofReal s)
    (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hs.le, ← ENNReal.ofReal_div_of_pos hs] at hpow
  exact hpow.const_mul Λ

/-- `fieldlem#flux-continuity`: a centered field takes strong
`Lʳ` convergence on a measurable subset of `Q` to strong `L^{r/(p-1)}` convergence.
The Euclidean norm on coordinate vectors is represented by `WithLp.toLp 2`. -/
theorem fieldlem.flux_continuity {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (hb : IsCenteredField Q p hp hpn b)
    (r : ℝ) (hr : p - 1 ≤ r)
    (D : Set (Fin n → ℝ)) (hD : D ⊆ Q) (_hDm : NullMeasurableSet D volume)
    (ξj : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (ξ : (Fin n → ℝ) → (Fin n → ℝ)) :
    let μ := volume.restrict D
    let V (u : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
      fun x => WithLp.toLp 2 (u x)
    let B (u : (Fin n → ℝ) → (Fin n → ℝ)) := V (fun x => b x (u x))
    (∀ j, MemLp (V (ξj j)) (ENNReal.ofReal r) μ) →
    MemLp (V ξ) (ENNReal.ofReal r) μ →
    Tendsto (fun j => eLpNorm (V (ξj j) - V ξ) (ENNReal.ofReal r) μ) atTop (𝓝 0) →
    (∀ j, MemLp (B (ξj j)) (ENNReal.ofReal (r / (p - 1))) μ) ∧
    MemLp (B ξ) (ENNReal.ofReal (r / (p - 1))) μ ∧
    Tendsto (fun j => eLpNorm (B (ξj j) - B ξ) (ENNReal.ofReal (r / (p - 1))) μ) atTop (𝓝 0) := by
  intro μ V B hξj hξ hconv
  obtain ⟨ν, Λ, hcar, _, _, hΛ, hgrowth⟩ := hb
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hμ : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) := Measure.restrict_mono hD le_rfl
  have hs : 0 < p - 1 := by linarith
  let : Fact (1 ≤ r) := ⟨by linarith⟩
  let : Fact (1 ≤ r / (p - 1)) := ⟨(one_le_div hs).2 hr⟩
  have hcont : ∀ᵐ x ∂μ, Continuous (b x) := ae_mono hμ hcar.2
  have hbound : ∀ᵐ x ∂μ, ∀ u, ‖B u x‖ ≤ Λ * ‖V u x‖ ^ (p - 1) := by
    filter_upwards [ae_mono hμ hgrowth] with x hx u
    simpa only [B, V, norm_toLp_eq_len] using (hx (u x) 0 0).1
  have hmem (u : (Fin n → ℝ) → (Fin n → ℝ)) (hu : MemLp (V u) (ENNReal.ofReal r) μ) :
      MemLp (B u) (ENNReal.ofReal (r / (p - 1))) μ := by
    have hu_meas : AEStronglyMeasurable u μ :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable hu.aestronglyMeasurable
    have hb_meas := aestronglyMeasurable_comp_of_caratheodory
      (fun z => (hcar.1 z).mono_measure hμ) hcont hu_meas
    apply (memLp_centered_majorant hs Λ hu).of_le
      ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable hb_meas)
    filter_upwards [hbound] with x hx
    exact (hx u).trans (Real.le_norm_self _)
  have hBj := fun j => hmem (ξj j) (hξj j)
  have hB := hmem ξ hξ
  refine ⟨hBj, hB, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hBj _ hB).1 ?_⟩
  have hZ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hξj _ hξ).2 hconv
  refine Filter.tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ, H, -, hH, -⟩ :=
    exists_dominated_subsubsequence _ _ (hZ.comp hσ) id strictMono_id
  have hξjeq : ∀ᵐ x ∂μ, ∀ j, (hξj j).toLp (V (ξj j)) x = V (ξj j) x :=
    ae_all_iff.2 fun j => (hξj j).coeFn_toLp
  have hBjeq : ∀ᵐ x ∂μ, ∀ j, (hBj j).toLp (B (ξj j)) x = B (ξj j) x :=
    ae_all_iff.2 fun j => (hBj j).coeFn_toLp
  have hmajorant := memLp_centered_majorant hs Λ (Lp.memLp H)
  refine ⟨τ, tendsto_Lp_of_dominated _ _ (hmajorant.toLp _) ?_ ?_⟩
  · filter_upwards [hH, hξjeq, hξ.coeFn_toLp, hBjeq, hB.coeFn_toLp, hmajorant.coeFn_toLp, hbound]
      with x hHx hξjx hξx hBjx hBx hmajorantx hbx
    have bound (u : (Fin n → ℝ) → (Fin n → ℝ)) (hu : ‖V u x‖ ≤ H x) :
        ‖B u x‖ ≤ Λ * ‖H x‖ ^ (p - 1) :=
      (hbx u).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hu.trans (Real.le_norm_self _)) hs.le) hΛ₀)
    refine ⟨fun k => ?_, ?_⟩
    · rw [hBjx, hmajorantx]
      exact bound _ (by simpa only [Function.comp_apply, id_eq, hξjx] using hHx.2.2.1 k)
    · rw [hBx, hmajorantx]
      exact bound _ (by simpa only [hξx] using hHx.2.1)
  · filter_upwards [hH, hξjeq, hξ.coeFn_toLp, hBjeq, hB.coeFn_toLp, hcont]
      with x hHx hξjx hξx hBjx hBx hbx
    have hpoint : Tendsto (fun k => V (ξj (σ (τ k))) x) atTop (𝓝 (V ξ x)) := by
      simpa only [Function.comp_apply, id_eq, hξjx, hξx] using hHx.2.2.2
    have hflux : Continuous fun z : EuclideanSpace ℝ (Fin n) =>
        WithLp.toLp 2 (b x (WithLp.ofLp z)) :=
      (PiLp.continuous_toLp 2 _).comp (hbx.comp (PiLp.continuous_ofLp 2 _))
    rw [hBx]
    exact ((hflux.tendsto _).comp hpoint).congr fun k => (hBjx _).symm

end PLaplace.Paper

end
