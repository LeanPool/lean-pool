/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import LeanPool.GeneralizedRiemannHypothesis.Lib.DiscreteSeries.Haar.HaarMass

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).
-- `IsProperMap.monoidHom_id` adapts `isProperMap_id` from
-- `Mathlib/Topology/Maps/Proper/Basic.lean`.

/-! Known result: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume
growth. Here J is any hermitian matrix with J² = 1, and the normalisation gives U(n) mass one. The
area formula is an inequality for every injective chart after almost every rotation by a unit
scalar, and the covering bound for norm balls holds for any group mapping to U(J), with an explicit
crude constant. Source: L. K. Hua, Harmonic Analysis of Functions of Several Complex Variables in
the Classical Domains (1963), ch. III; I. G. Macdonald, The volume of a compact Lie group, Invent.
Math. 56 (1980); B. Gross, On the motive of a reductive group, Invent. Math. 130 (1997).

This file: Polynomial volume growth of norm balls in closed subgroups; integrability of norm powers.
Right regular representation on L² of U(p,q) is continuous and unitary. -/

@[expose] public section

namespace GRH

open ENNReal Fintype MatMul MeasureTheory Matrix.Norms.L2Operator ContinuousLinearMap LinearIsometry
variable {n} [Fintype.{0} n] {J} [@IsHermInvolution n _ J] {S} [Group.{0} S] [MeasurableSpace S]
  (ν : Measure S)

omit [@IsHermInvolution n _ J] in
lemma IsProperMap.monoidHom_id : IsProperMap (MonoidHom.id (U J)) := by simp

noncomputable instance : MetricSpace (U J) := isClosedEmbedding_U.toIsEmbedding.comapMetricSpace _

instance :
    ProperSpace (U J) := ⟨(isClosedEmbedding_U.isCompact_preimage <|
        isCompact_closedBall ·.val.val ·)⟩

lemma isCompact_U_norm_le T : IsCompact {y : U J | ‖y.val.val‖ ≤ T} := by simpa only [←
    mem_closedBall_zero_iff] using! isClosedEmbedding_U.isCompact_preimage (isCompact_closedBall ..)

/-- Let ν be a measure on a group S with a topology, positive on nonempty open sets. If f : S →
ℝ is continuous and f(1) < r, the set {s | f(s) ≤ r} has nonzero measure. -/
lemma measure_sublevel_ne_zero [TopologicalSpace S] [ν.IsOpenPosMeasure] {f : S → ℝ} {r} (h :
  f 1 < r := by simp) (c : Continuous f := by fun_prop) :
  ν {s | f s ≤ r} ≠ 0 := (ν.measure_pos_of_mem_nhds (c.tendsto 1 (ge_mem_nhds h))).ne'

variable [MeasurableMul S] [ν.IsMulRightInvariant] (j : S →* U J)

/-- Covering bound: let j: S → U(J) be a group homomorphism, ν right invariant, y∈U(J), D, R ≥ 1,
K ≥ 3DR². Then ν{‖j(s)y‖ ≤ R} ≤ K^{2n²} ν{‖j(s)−1‖ ≤ 1/D} (operator norms). -/
lemma measure_ball_le_covering y {D R K} (h : 1 ≤ D) (hR : 1 ≤ R) (hK : 3 * D * R ^ 2 ≤ K) : ν
    {s | ‖(j s * y).val.val‖ ≤ R} ≤ .ofReal (K ^ (2 * card n ^ 2)) * ν {s | ‖(j s).val.val - 1‖ ≤
        D⁻¹} := by
  let f s := (j s * y).val.val
  have ⟨c, m⟩ := @maxChain_spec {s // ‖f s‖ ≤ R} (D⁻¹ / R ≤ ‖f · - f ·‖)
  have e := encard_le_of_separated (by bound) (by bound) (by
    simpa [IsChain, norm_sub_rev] using c :) fun i _ ↦ i.property
  have := (by simpa using e.trans_lt coe_lt_top :).fintype
  grw [← e.trans (ofReal_le_ofReal _), ← tsum_set_const, ← tsum_congr (measure_preimage_mul_right _
    ·.val⁻¹ _), ← measure_iUnion_le, measure_mono]
  focus
    simp_intro g b
    by_contra! H
    refine (H _ ⟨b, m (c.insert fun k a _ ↦ .inl ?_) (by simp) ▸ .inl rfl⟩).not_ge ?_
    focus
      grw [div_le_iff₀ (by bound), H _ ⟨k.property, a⟩, ← k.property, ← U.norm_inv (j k * y),
          ← norm_mul_le]
  repeat' simp +arith only [Subgroup.coe_mul, Units.val_mul, mul_inv_rev, InvMemClass.coe_inv,
    Matrix.coe_units_inv, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_inv_cancel_left_of_invertible,
    Matrix.mul_inv_of_invertible, Std.le_refl, f, sub_self, norm_zero, inv_nonneg, zero_le_one,
    h.trans', division_def, inv_inv, Module.finrank_matrix, ← sq,
    finrank_real_of_complex, Module.finrank_self, mul_one]
  gcongr; nlinarith

variable {j : S →* U J} [TopologicalSpace S] [IsFiniteMeasureOnCompacts ν] (hj : IsProperMap j)
  [BorelSpace S] [Nonempty n] {c} (hc : 8 * card n ^ 2 < c)

omit [MeasurableMul S] [ν.IsMulRightInvariant] [BorelSpace S] [Nonempty n] in
lemma measure_ball_ne_top_of_isProperMap (hj : IsProperMap j) R :
  ν {s | ‖(j s).val.val - 1‖ ≤ R} ≠ ⊤ := by
  simpa [← dist_eq_norm] using! (hj.isCompact_preimage (isCompact_closedBall 1 R)).measure_ne_top

include hj hc

/-- Let j : S → U(J) be a proper group homomorphism, J a hermitian involution of size n ≥ 1, ν right
invariant, finite on compacts, c > 8n² natural, y∈U(J). Then (2/‖j(s)y‖)^c is ν-integrable with
integral ≤ 16^c·ν{‖j(s)−1‖ ≤ 1} (operator norms). -/
lemma integral_decay_le y : letI f s := (2 / ‖(j s * y).val.val‖) ^ c
  Integrable f ν ∧ ∫ s, f s ∂ν ≤ 16 ^ c * ν.real {s | ‖(j s).val.val - 1‖ ≤ 1} := by
  have := integral_rpow_neg_le_of_layers c (fun _ ↦ U.one_le_norm _) (fun R ↦
    (measure_ball_le_covering ν j y le_rfl ·
    le_rfl)) 3 (measure_ball_ne_top_of_isProperMap ν hj _) (Continuous.measurable (by fun_prop))
  simp_all only [Subgroup.coe_mul, Units.val_mul, Real.rpow_neg_natCast, zpow_neg, zpow_natCast,
    mul_one, inv_one, division_def, mul_pow, inv_pow, Integrable.const_mul, integral_const_mul,
    true_and, ge_iff_le]
  grw [this.2, ← pow_succ, (_ : _ + 1 ≤ c), ← mul_assoc, ← mul_pow] <;> bound

lemma lintegral_decay_le y : ∫⁻ s, .ofReal ((2 / ‖(j s * y).val.val‖) ^ c) ∂ν ≤ .ofReal (16 ^ c) * ν
    {s | ‖(j s).val.val - 1‖ ≤ 1} := (integral_decay_le ν hj hc y).rec (by grw [←
 ofReal_integral_eq_lintegral_ofReal · (.of_forall
  _), ·] <;> simp [measure_ball_ne_top_of_isProperMap, *, field])

omit hj hc

/-- The action of U(diag ε) by right translation on the space of complex-valued L² functions on
U(diag ε), as a homomorphism to bounded operators. -/
noncomputable def rightRegularL2 {n} [Fintype n] {ε : n → _} :
  USign ε →* (USign ε →₂[volume] ℂ) →L[ℂ] USign ε
  →₂[volume] ℂ := ⟨⟨((DomMulAct.mk ∘ MulOpposite.op) · • 1), by simp⟩, fun x y ↦
    ContinuousLinearMap.ext fun f ↦
    (inferInstance : MulAction (USign ε)ᵐᵒᵖᵈᵐᵃ _).mul_smul ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ f⟩

lemma isUnitaryRep_rightRegularL2 {n} [Fintype n] {ε : n → _} : IsUnitaryRep 0 (rightRegularL2 (ε :=
  ε)) (innerSL ℂ) := by use fun _ ↦ continuous_const.compMeasurePreservingLp (Mul.mul
  ContinuousMap.snd .fst).curry.continuous_toFun _ ?_, (inner_map_map
  ⟨rightRegularL2 · |>.toLinearMap, ?_⟩), ?_, ?_, 1 <;> simp [rightRegularL2, sq, opNorm_le_iff]

end GRH
