/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Construction.WeilOperators

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Tensor products of Heisenberg vacuum models; Wiener amalgam bound for coefficients. -/

@[expose] public section

namespace GRH

namespace Heisenberg

open MeasureTheory Heisenberg.Rep IsVacuum Measure ENNReal Set MultiplierAction
variable {W : Type _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ} {W₁ : Type _} [AddCommGroup W₁]
  [TopologicalSpace W₁] {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁]
  [BorelSpace W₁] [SecondCountableTopology W₁] [LocallyCompactSpace W₁] {μ₁ : Measure W₁}
  [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ} {W₂ : Type _} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] [LocallyCompactSpace W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure]
  {e₂ : W₂ → ℂ} {X : Type _} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- An isomorphism φ: W₁ × W₂ → W of topological groups under which the bicharacter of H and the
function e are the products of those of the factors (β₁β₂, e₁e₂). -/
structure OrthogonalSum H H₁ H₂ (e : W → ℂ) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] where
  /-- The topological additive equivalence identifying the product with the sum. -/
  equiv : W₁ × W₂ ≃ₜ+ W
  beta_equiv x y : β H (equiv x) (equiv y) = β H₁ x.1 y.1 * β H₂ x.2 y.2
  vac_equiv x : e (equiv x) = e₁ x.1 * e₂ x.2

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] (S : H.OrthogonalSum H₁ H₂ e)
  [he : H.IsVacuum μ e] (v : Heisenberg.IsVacuum.Model H₁) (w : Heisenberg.IsVacuum.Model H₂)
  (x : W) (f : X)
attribute [local simp] IsVacuum.ext_iff OrthogonalSum.beta_equiv weilRep
  integrated_apply_eq_integral

/-- Wiener-type bound: T bounded, κ: W₁ → W a continuous homomorphism, u(0) ≠ 0, ‖Tρ(z+κx)u‖ =
‖g(t(z)+x)‖, g integrable. Some compact B ⊆ W₁ and M give ∑_i ‖Tρ(κφ(i))v‖ ≤ #φ⁻¹(B)·M·‖v‖
for all homomorphisms φ: I → W₁ and all v. -/
lemma IsVacuum.wiener_bound [LocallyCompactSpace W]
    [T2Space W₁] (T : Model H →L[ℂ] X) {u} (hu : u 0 ≠ 0) (κ : _ →ₜ+ W) {g :
  _ → X} (hg : Integrable g μ₁) (t : W → _) (h : ∀ z x, ‖T (heisOp (z + κ x) u)‖ₑ = ‖g
  (t z + x)‖ₑ) : ∃ B, IsCompact B ∧ ∃ M : NNReal, ∀ {I} [AddGroup I] (φ : I →+ _) v,
  ∑' i, ‖T (heisOp (κ (φ i)) v)‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖v‖ₑ := by
  obtain ⟨m, K, k, o⟩ := (continuous u).eNorm.comp κ.continuous_toFun.neg,
      exists_compact_mem_nhds (0 : W₁)
  let ⟨r, hr⟩ := exists_nat_mul_gt ((setLIntegral_pos_iff m.measurable).2
    (μ₁.measure_pos_of_mem_nhds ((m.continuousAt.eventually_ne (by simpa)).and o))).ne' one_ne_top
  refine ⟨_, k.neg.add k, r * ‖hg.toL1‖₊ + 1, fun φ v ↦ ?_⟩
  cases e : encard _ <;> by_cases v = 0 <;> first
    | solve
      | simp [*]
    | simp only [ENat.toENNReal_coe, ENNReal.coe_add, coe_mul, coe_natCast, coe_one]
  have translatedIntegral (z : W) :
      (∫⁻ x, ‖T (heisOp (z + κ x) u)‖ₑ ∂μ₁) = ‖hg.toL1‖ₑ := by
    simp_rw [h]
    exact (lintegral_add_left_eq_self (‖g ·‖ₑ) (t z)).trans hg.eNorm_toL1.symm
  grw [← le_self_add, mul_assoc, mul_assoc, show _ * ‖v‖ₑ = ∫⁻ z, ∫⁻ x, ‖v z‖ₑ * ‖T (heisOp (z + κ
    x) u)‖ₑ ∂μ₁ ∂μ by
      have outer : (∫⁻ z : W, ‖v z‖ₑ ∂μ) = ‖v‖ₑ := v.property.1.eNorm_toL1.symm
      change ‖hg.toL1‖ₑ * ‖v‖ₑ = _
      rw [mul_comm, ← outer, ← lintegral_mul_const _ (by fun_prop)]
      refine lintegral_congr fun z ↦ ?_
      rw [lintegral_const_mul' _ _ (by simp [eNorm_eq_nnNorm]), translatedIntegral],
    lintegral_lintegral_swap (by fun_prop),
    ← nsmul_eq_mul,
    ← mul_smul_comm, ← μ₁.restrict_le_self, ← lintegral_smul_measure, ← sum_restrict_le (fun i ↦
    measurable_sub_const (φ i) k.measurableSet) fun _ ↦ e ▸ encard_le_encard_of_injOn (fun γ h ↦
    ⟨_, neg_mem_neg.2 h, _, (Classical.epsilon_spec_aux ⟨0⟩ _ ⟨_, h⟩ :), by simp; rfl⟩)
    sub_left_injective.injOn, lintegral_sum_measure, ← ENNReal.tsum_mul_left]; gcongr
  grw [← (measurePreserving_add_left ..).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft (φ i)), ← one_mul ‖_‖ₑ, hr, mul_assoc, lintegral_mul_const_le]
  gcongr
  · simp [preimage]
  · simpa [norm_smul, ← ofReal_norm, add_left_comm] using (heisRep.map_integrated_eq_integral
      (T ∘L heisOp ..) v (heisOp _ u) ▸ eNorm_integral_le_lintegral_eNorm _ :)

attribute [local simp ←] integral_smul map_add map_sub integral_prod_mul

/-- From a Heisenberg representation R of H and a decomposition φ, the representation of H₁ on
the same space sending x to R(φ(x,0)). -/
@[local simp] def Rep.left : H₁.Rep X := ⟨(R.ρ <| S.equiv ⟨·, 0⟩), by simp, by simp, by fun_prop⟩

/-- From a Heisenberg representation R of H and a decomposition φ, the representation of H₂ on
the same space sending x to R(φ(0,x)). -/
@[local simp] def Rep.right : H₂.Rep X := ⟨(R.ρ <| S.equiv ⟨0, ·⟩), by simp, by simp, by fun_prop⟩

/-- The bounded bilinear map between reproducing spaces sending (v₁, v₂) to ∫ v₁(x) ϱ(φ(x,0)) (∫
v₂(y) ϱ(φ(0,y))vac dy) dx, ϱ the Heisenberg representation of the sum. -/
noncomputable def OrthogonalSum.tmul : Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H :=
  ((heisRep.left S).integrated.flip ∘L (heisRep.right S).integrated.flip vacElem).flip

lemma OrthogonalSum.isVacuum : H.IsVacuum ((μ₁.prod μ₂).map S.equiv) e := by
  unhygienic cases_type* IsVacuum OrthogonalSum; cases (equiv.eq_comp_symm ..).2 (funext ‹_›)
  use (by fun_prop) <;> simp (disch := fun_prop) [*, equiv.surjective.forall, integral_map,
    integrable_map_measure, Function.comp_def, Integrable.mul_prod]
  simp [← twisted_conv, ← twisted_conv_1, mul_mul_mul_comm]

lemma OrthogonalSum.measurePreserving_equiv [LocallyCompactSpace W] :
    MeasurePreserving S.equiv (μ₁.prod μ₂) μ :=
  ⟨by fun_prop,
  addHaar_eq_of_integral_eq_one he.integral_norm_sq_eq_one S.isVacuum.integral_norm_sq_eq_one⟩

omit [CompleteSpace X] in
lemma OrthogonalSum.integral_eq_integral_prod [LocallyCompactSpace W]
    (f : W → X) : ∫ x, f x ∂μ = ∫ x, f
  (S.equiv x) ∂μ₁.prod μ₂ := S.measurePreserving_equiv.map_eq ▸
      S.equiv.isClosedEmbedding.integral_map f

omit [LocallyCompactSpace W₁] [μ₁.IsAddHaarMeasure] [LocallyCompactSpace W₂]
  [μ₂.IsAddHaarMeasure] in
@[local simp] lemma OrthogonalSum.tmul_apply : S.tmul v w x =
  v (S.equiv.symm x).1 * w (S.equiv.symm x).2 := by
  erw [← valueAt_apply, ← v.property.2, ← w.property.2,
    map_integrated_eq_integral _ (modelEval _ ∘L integrated _ v)]
  revert x; simp [map_integrated_eq_integral, S.equiv.surjective.forall, ← integral_const_mul,
    ← integral_mul_const, S.vac_equiv]; grind

lemma OrthogonalSum.weilRep_tmul [LocallyCompactSpace W]
    {G G₁ G₂} [Group G] [TopologicalSpace G] [DistribMulAction G W]
  [ContinuousSMul G W] [Group G₁] [TopologicalSpace G₁] [DistribMulAction G₁ W₁] [ContinuousSMul G₁
  W₁] [Group G₂] [TopologicalSpace G₂] [DistribMulAction G₂ W₂] [ContinuousSMul G₂ W₂] A A₁ A₂ {g :
  G} {g₁ : G₁} {g₂ : G₂} (hΔ : Δ A g = Δ A₁ g₁ * Δ A₂ g₂) (ha : ∀ x, g • S.equiv x = S.equiv (g₁ •
  x.1, g₂ • x.2)) v w : weilRep A g (S.tmul v w) = S.tmul (weilRep A₁ g₁ v) (weilRep A₂ g₂ w) :=
  by simp_all [S.equiv.surjective.forall, S.integral_eq_integral_prod, S.vac_equiv]; grind

lemma Rep.integrated_tmul [LocallyCompactSpace W] : R.integrated (S.tmul v w) f =
  (R.left S).integrated v ((R.right S).integrated w f) :=
  by simp only [integrated_apply, OrthogonalSum.tmul_apply, S.integral_eq_integral_prod,
       ContinuousAddEquiv.symm_apply_apply, ↓map_integrated_eq_integral, left, right, mul,
       OrthogonalSum.beta_equiv, β_zero_right, β_zero_left, mul_one, ← map_add, Prod.mk_add_mk,
       add_zero, zero_add, one_smul, ← integral_smul, smul_smul, mul_comm]
     exact integral_prod_symm _ ((v.property.1.mul_prod w.property.1).smul_bdd ‖f‖ (by fun_prop) (by
         simp))

omit [LocallyCompactSpace W₁] [μ₁.IsAddHaarMeasure] [LocallyCompactSpace W₂]
  [μ₂.IsAddHaarMeasure] in
lemma OrthogonalSum.tmul_vacElem : S.tmul vacElem vacElem = vacElem := by simp [← S.vac_equiv]

omit [LocallyCompactSpace W₁] [LocallyCompactSpace W₂] in
lemma OrthogonalSum.heisOp_tmul : heisOp x (S.tmul v w) = S.tmul (heisOp (S.equiv.symm x).1 v)
  (heisOp (S.equiv.symm x).2 w) := by simp [map_sub, mul_mul_mul_comm, ← S.beta_equiv]

end Heisenberg

end GRH
