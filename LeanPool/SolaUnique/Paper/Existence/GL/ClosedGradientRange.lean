/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SobolevDual.Gradient
public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Dual
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Paper.Prelim.Poincare
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! # GL: Closed Gradient Range -/

public section

open MeasureTheory

namespace PLaplace.Paper

private theorem norm_le_gradient {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (n : ℝ)) :
    ∃ K : NNReal, ∀ φ : zeroTraceSubspace Ω p,
      ‖φ‖ ≤ (K : ℝ) * ‖(φ : SobolevSpace Ω p).grad‖ := by
  obtain ⟨c, hc, hpoincare⟩ := eq_poincare Ω hΩb hΩc hΩL p
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  let K : NNReal := ⟨c + 1, by linarith⟩
  refine ⟨K, fun φ => ?_⟩
  let w : SobolevSpace Ω p := φ
  change ‖w‖ ≤ (K : ℝ) * ‖w.grad‖
  have hfinite : ENNReal.ofReal c *
      eLpNorm (⇑w.grad) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top w.grad)
  have hvalue : ‖w.value‖ ≤ c * ‖w.grad‖ := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ← Lp.norm_def] using
      ENNReal.toReal_mono hfinite ((hpoincare p hp hpn le_rfl).1 w φ.property)
  calc
    ‖w‖ ≤ ‖w.value‖ + ‖w.grad‖ := N2_norm_le_value_add_grad w
    _ ≤ c * ‖w.grad‖ + ‖w.grad‖ := add_le_add hvalue le_rfl
    _ = (K : ℝ) * ‖w.grad‖ := by
      change _ = (c + 1) * ‖w.grad‖
      rw [add_mul, one_mul]

private theorem closed_range_and_transport {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [Module ℝ X] [Module ℝ Y] [CompleteSpace X]
    (D : X →L[ℝ] Y) (K : NNReal)
    (hlower : ∀ x, ‖x‖ ≤ (K : ℝ) * ‖D x‖) (hupper : ∀ x, ‖D x‖ ≤ ‖x‖) :
    IsClosed (Set.range D) ∧
      ∃ e : X ≃L[ℝ] D.range,
        (∀ x, (e x).val = D x) ∧
        ∀ ℒ : StrongDual ℝ X, ∃ F : StrongDual ℝ D.range, ∀ x, F (e x) = ℒ x := by
  have hanti : AntilipschitzWith K D := D.antilipschitz_of_bound hlower
  let e := LinearEquiv.ofInjective D.toLinearMap hanti.injective
  have he (x : X) : (e x).val = D x := LinearEquiv.ofInjective_apply D.toLinearMap x
  let E := e.toContinuousLinearEquivOfBounds 1 K
    (fun x => by
      change ‖(e x).val‖ ≤ 1 * ‖x‖
      rw [he, one_mul]
      exact hupper x)
    (fun y => by
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply]
      change ‖x‖ ≤ (K : ℝ) * ‖(e x).val‖
      rw [he]
      exact hlower x)
  refine ⟨hanti.isClosed_range D.uniformContinuous, E, he, fun ℒ => ?_⟩
  exact ⟨ℒ.comp E.symm.toContinuousLinearMap, fun x => by simp⟩

/-- `eq:GL#closed-gradient-range`: the gradient is a continuous linear
isomorphism from `W^{1,p}_0(Ω)` onto its closed range in `Lᵖ(Ω; ℝⁿ)`. A Dirichlet load induces a
continuous linear functional on that range by composition with the inverse. -/
theorem eq_GL.closed_gradient_range {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (lt_trans (by norm_num) hp)⟩
    let D := (DMOP.DL2_gradCLM Ω p).comp (zeroTraceSubspace Ω p).subtypeL
    IsClosed (Set.range D) ∧
      ∃ e : zeroTraceSubspace Ω p ≃L[ℝ] D.range,
        (∀ φ, (e φ).val = (φ : SobolevSpace Ω p).grad) ∧
        ∀ ℒ : StrongDual ℝ (zeroTraceSubspace Ω p),
          ∃ F : StrongDual ℝ D.range, ∀ φ, F (e φ) = ℒ φ := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (lt_trans (by norm_num) hp)⟩
  intro D
  let bound := norm_le_gradient Ω hΩb hΩc hΩL p hp hpn
  apply closed_range_and_transport D bound.choose
  · exact bound.choose_spec
  · intro φ
    exact WithLp.norm_snd_le (x := (φ : SobolevSpace Ω p).val)

end PLaplace.Paper

end
