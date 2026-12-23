/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SobolevDual.LpDuality
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Bounds.Basic

/-!
# Gradient densities of loads on `W^{1,p}_0`

For a bounded open `Ω ⊆ ℝⁿ`, `n ≥ 1`, and `1 < p < ∞`, every continuous linear functional `L`
on `W^{1,p}_0(Ω)` is `v ↦ ∫_Ω ⟪G, Dv⟫` for one `G ∈ L^{p′}(Ω; ℝⁿ)`, `p′ = p / (p - 1)`, and
`‖G‖` is the least upper bound of `|L v|` over `‖Dv‖ₚ ≤ 1`
`PLaplace.exists_gradient_density_norm_eq`.

Proof. The gradient map `D v = Dv` (`N2_gradMap`) is linear, and the bounded-domain Poincaré
inequality gives `‖v‖ ≤ (C + 1) ‖Dv‖ₚ` (`N2_norm_le_grad`), so `D` is injective. In an abstract
normed setting (`N2_exists_extension_isLUB`), the functional `Dv ↦ L v` on the range of `D` is
bounded by `(C + 1) ‖L‖`; Hahn–Banach extends it to `Lᵖ(Ω; ℝⁿ)` with the same norm, and that norm
is the least upper bound of `|L v|` over `‖Dv‖ₚ ≤ 1` (by scaling). `Lᵖ`–`Lᵖ′` duality on the
finite measure `volume.restrict Ω` represents the extension by `G` with `‖G‖` equal to its norm.
The operator norms on `W^{1,p}_0(Ω)` use the inherited `Submodule.normedSpace`, passed explicitly.
-/

public section

open MeasureTheory

namespace PLaplace

section N2Helpers

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

/-- The `p`-product norm of a Sobolev element is at most the sum of the norms of its value and
its gradient. -/
theorem N2_norm_le_value_add_grad (w : SobolevSpace Ω p) :
    ‖w‖ ≤ ‖w.value‖ + ‖w.grad‖ := by
  have hsplit : w.1 = WithLp.toLp (ENNReal.ofReal p) (w.value, 0) +
      WithLp.toLp (ENNReal.ofReal p) (0, w.grad) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  calc ‖w‖ = ‖w.1‖ := rfl
    _ ≤ ‖WithLp.toLp (ENNReal.ofReal p) (w.value, (0 : Lp (EuclideanSpace ℝ (Fin n))
          (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))))‖ +
        ‖WithLp.toLp (ENNReal.ofReal p) ((0 : Lp ℝ (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ)))), w.grad)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ = ‖w.value‖ + ‖w.grad‖ := by
      rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- On a bounded open set, the norm of `v ∈ W^{1,p}_0(Ω)` is controlled by its gradient norm. -/
theorem N2_norm_le_grad (hn : 1 ≤ n) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : zeroTraceSubspace Ω p,
      ‖v‖ ≤ C * ‖(v : SobolevSpace Ω p).grad‖ := by
  obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen hn p Ω hΩb
  refine ⟨C + 1, by positivity, fun v => ?_⟩
  have hval : ‖(v : SobolevSpace Ω p).value‖ ≤ C * ‖(v : SobolevSpace Ω p).grad‖ := by
    calc ‖(v : SobolevSpace Ω p).value‖
        = (eLpNorm (⇑(v : SobolevSpace Ω p).value) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal := Lp.norm_def _
      _ ≤ ((C : ENNReal) * eLpNorm (⇑(v : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
            (hC v)
      _ = C * ‖(v : SobolevSpace Ω p).grad‖ := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Lp.norm_def]
  calc ‖v‖ = ‖(v : SobolevSpace Ω p)‖ := rfl
    _ ≤ ‖(v : SobolevSpace Ω p).value‖ + ‖(v : SobolevSpace Ω p).grad‖ :=
      N2_norm_le_value_add_grad _
    _ ≤ C * ‖(v : SobolevSpace Ω p).grad‖ + ‖(v : SobolevSpace Ω p).grad‖ := by gcongr
    _ = ((C : ℝ) + 1) * ‖(v : SobolevSpace Ω p).grad‖ := by ring

/-- The gradient map `v ↦ Dv` from `W^{1,p}_0(Ω)` to `Lᵖ(Ω; ℝⁿ)`, as a linear map. -/
noncomputable def N2_gradMap :
    zeroTraceSubspace Ω p →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) where
  toFun v := (v : SobolevSpace Ω p).grad
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If a linear map `D : W → X` controls the norm, `‖v‖ ≤ C ‖D v‖`, then every continuous linear
functional `L` on `W` is `L = g ∘ D` for a continuous linear functional `g` on `X` whose norm is
the least upper bound of `|L v|` over `‖D v‖ ≤ 1`. -/
theorem N2_exists_extension_isLUB {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (D : W →ₗ[ℝ] X) (C : ℝ)
    (hC : ∀ v, ‖v‖ ≤ C * ‖D v‖) (L : StrongDual ℝ W) :
    ∃ g : StrongDual ℝ X, (∀ v, g (D v) = L v) ∧
      IsLUB ((fun v => |L v|) '' {v | ‖D v‖ ≤ 1}) ‖g‖ := by
  have hzero : ∀ v, D v = 0 → v = 0 := fun v hv => by
    have h := hC v
    rw [hv, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact hzero
  let e := LinearEquiv.ofInjective D hinj
  have he : ∀ v, ((e v : LinearMap.range D) : X) = D v := fun v =>
    LinearEquiv.ofInjective_apply D v
  have hen : ∀ v, ‖e v‖ = ‖D v‖ := fun v => by
    rw [← he v]
    rfl
  let ℓ₀ : LinearMap.range D →ₗ[ℝ] ℝ := (L : W →ₗ[ℝ] ℝ).comp e.symm.toLinearMap
  have hℓ₀ : ∀ v, ℓ₀ (e v) = L v := fun v => by simp [ℓ₀]
  let ℓ : StrongDual ℝ (LinearMap.range D) :=
    ℓ₀.mkContinuous (‖L‖ * C) (by
      intro f
      obtain ⟨v, rfl⟩ := e.surjective f
      rw [hℓ₀, hen, mul_assoc]
      calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
        _ ≤ ‖L‖ * (C * ‖D v‖) := by gcongr; exact hC v)
  have hℓ : ∀ v, ℓ (e v) = L v := fun v => by
    rw [LinearMap.mkContinuous_apply, hℓ₀]
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq _ ℓ
  refine ⟨g, fun v => ?_, ?_⟩
  · rw [← hℓ v, ← hg, he]
  rw [hgn]
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change |L v| ≤ ‖ℓ‖
    rw [← hℓ v, ← Real.norm_eq_abs]
    calc ‖ℓ (e v)‖ ≤ ‖ℓ‖ * ‖e v‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * 1 := by
        gcongr
        rw [hen]
        exact hv
      _ = ‖ℓ‖ := mul_one _
  have hb0 : 0 ≤ b := by
    have h0 := hb ⟨0, by simp, rfl⟩
    simpa using h0
  refine ContinuousLinearMap.opNorm_le_bound _ hb0 fun f => ?_
  obtain ⟨v, rfl⟩ := e.surjective f
  rw [hℓ, hen, Real.norm_eq_abs]
  rcases (norm_nonneg (D v)).eq_or_lt with h0 | hpos
  · rw [hzero v (norm_eq_zero.mp h0.symm), map_zero, abs_zero, map_zero, norm_zero, mul_zero]
  · have hw : (‖D v‖⁻¹ • v) ∈ {v | ‖D v‖ ≤ 1} := by
      change ‖D (‖D v‖⁻¹ • v)‖ ≤ 1
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
    have h1 := hb ⟨‖D v‖⁻¹ • v, hw, rfl⟩
    simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at h1
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hpos).mp h1

end N2Helpers

/-- Every continuous linear functional `L` on `W^{1,p}_0(Ω)`, `Ω` bounded open, `n ≥ 1`,
`1 < p < ∞`, is `v ↦ ∫_Ω G · Dv` for one `G ∈ L^{p'}(Ω; ℝⁿ)` whose norm is the operator norm of
`L` for the gradient norm `‖Dv‖ₚ`. -/
theorem exists_gradient_density_norm_eq {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (L : StrongDual ℝ (zeroTraceSubspace Ω p)) :
    ∃ G : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))),
      (∀ v : zeroTraceSubspace Ω p,
        L v = ∫ x, inner ℝ (G x) ((v : SobolevSpace Ω p).grad x)
          ∂volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      IsLUB ((fun v : zeroTraceSubspace Ω p => |L v|) ''
          {v | ‖(v : SobolevSpace Ω p).grad‖ ≤ 1}) ‖G‖ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩb.measure_lt_top⟩
  obtain ⟨C, -, hC⟩ :=
    N2_norm_le_grad (p := p) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) hΩb
  obtain ⟨g, hg, hlub⟩ := @N2_exists_extension_isLUB (zeroTraceSubspace Ω p)
    (Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))) _
    (@Submodule.normedSpace ℝ ℝ _ _ _ (SobolevSpace Ω p) _
      (Submodule.normedSpace (sobolevSubmodule Ω p)) _ _ (zeroTraceSubspace Ω p)) _ _
    (N2_gradMap (Ω := Ω) (p := p)) C hC L
  obtain ⟨G, hG, hGn⟩ := exists_lp_inner_density_norm_eq hp g
  refine ⟨G, fun v => ?_, ?_⟩
  · rw [← hg v, hG]
    rfl
  · rw [hGn]
    exact hlub

end PLaplace

end
