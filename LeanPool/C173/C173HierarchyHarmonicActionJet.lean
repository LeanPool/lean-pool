/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HierarchyActionMoments

/-! # One-sided Lp Taylor error of the actual harmonic reference action -/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace C173

open Pathwise RootDensity

noncomputable section

variable {Ω : Type*} {ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω}

omit [DecidableEq ι] in
private theorem physical_actionA_congr_on {K : ι → ι → ℝ} {T H : ℝ} (hH : 0 ≤ H)
    {X Y : ℝ → ι → ℝ} (h : EqOn X Y (Icc 0 H)) :
    physicalActionA K T H X = physicalActionA K T H Y := by
  have h₀ := h (left_mem_Icc.mpr hH)
  have h₁ := h (right_mem_Icc.mpr hH)
  unfold physicalActionA
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hforce : (∫ s in 0..H, (X s i) ^ 3 * quarticForce K 0 0 (X s) i) =
      ∫ s in 0..H, (Y s i) ^ 3 * quarticForce K 0 0 (Y s) i :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [h (by simpa only [uIcc_of_le hH] using hs)]
  have hsq : (∫ s in 0..H, (X s i) ^ 2) = ∫ s in 0..H, (Y s i) ^ 2 :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [h (by simpa only [uIcc_of_le hH] using hs)]
  rw [h₀, h₁, hforce, hsq]

/-- The physical graph's unnormalized exponential action has a uniform
one-sided Taylor error of order `m + 1` in every positive integer `Lp`.
Both action variables and the reference measure are the actual path model. -/
theorem hierarchy_harmonic_action_jet_error [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (m p : ℕ) (hp : p ≠ 0) :
    let Q := P.map (path.stateSegment H)
    let A := fun x : StatePath ι H ↦ physicalActionA (harmonicGraphMatrix G α κ) T H
      (extendPath H.coe_nonneg x)
    let B := fun x : StatePath ι H ↦ physicalActionB T H (extendPath H.coe_nonneg x)
    ∃ E : ℝ≥0∞, E < ∞ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      MemLp (fun x ↦ Real.exp (-u * A x-u ^ 2 * B x)) p Q ∧
      MemLp (fun x ↦ physicalActionJet m (A x) (B x) u) p Q ∧
      eLpNorm (fun x ↦ Real.exp (-u * A x-u ^ 2 * B x) - physicalActionJet m (A x) (B x) u) p Q ≤
        ENNReal.ofReal (u ^ (m + 1)) * E := by
  dsimp only
  let Q := P.map (path.stateSegment H)
  let A := fun x : StatePath ι H ↦ physicalActionA (harmonicGraphMatrix G α κ) T H
    (extendPath H.coe_nonneg x)
  let B := fun x : StatePath ι H ↦ physicalActionB T H (extendPath H.coe_nonneg x)
  let C := 9 * (Fintype.card ι : ℝ) * T / (8 * α) * H
  have hHp : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  have hPath := path.stateSegment_aemeasurable hHp
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hPath).2 inferInstance
  let n := p * (m + 1)
  have hn : n ≠ 0 := Nat.mul_ne_zero hp (Nat.succ_ne_zero m)
  have hM : MemLp A n Q ∧ MemLp B n Q :=
    Hierarchy.native_homogeneous_action_moments G hα hκ hT path hind hH n hn
  have hMA := hM.1.aestronglyMeasurable.aemeasurable
  have hMB := hM.2.aestronglyMeasurable.aemeasurable
  have hB (x : StatePath ι H) : 0 ≤ B x := physicalActionB_nonneg hT H.coe_nonneg _
  have hSym (i j : ι) : G.adjMatrix ℝ i j = G.adjMatrix ℝ j i :=
    (G.isSymm_adjMatrix (α := ℝ)).apply j i
  have hPos (i j : ι) : 0 ≤ G.adjMatrix ℝ i j := by
    by_cases hij : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, hij]
  have hA : ∀ᵐ x ∂Q, -C ≤ A x := by
    let A₀ := hMA.mk A
    have heq : A =ᵐ[Q] A₀ := hMA.ae_eq_mk
    have hA₀ : ∀ᵐ x ∂Q, -C ≤ A₀ x := by
      refine (ae_map_iff hPath (measurableSet_le measurable_const hMA.measurable_mk)).2 ?_
      filter_upwards [path.stateSegment_ae_extend hHp, ae_of_ae_map hPath heq] with w hw he
      have hcont : ContinuousOn (fun s ↦ path.state s w) (Icc 0 (H : ℝ)) := by
        exact ((path.stateSegment H w).continuous.comp continuous_projIcc).continuousOn.congr
          (fun _ hs ↦ (hw _ hs).symm)
      have hLower := native_physicalActionA_lower path hSym hPos hα hκ hT
        (harmonicGraphForce_eq G α κ) H.coe_nonneg w hcont
      change -C ≤ A₀ (path.stateSegment H w)
      calc
        -C ≤ physicalActionA _ T H (fun s ↦ path.state s w) := hLower
        _ = A (path.stateSegment H w) := (physical_actionA_congr_on H.coe_nonneg hw).symm
        _ = A₀ (path.stateSegment H w) := he
    filter_upwards [heq, hA₀] with x hxA hxbound
    rwa [hxA]
  let Z := fun x : StatePath ι H ↦ 1 + |A x| + B x
  have hZ : MemLp Z n Q := by
    have h : MemLp ((fun _ : StatePath ι H ↦ (1 : ℝ)) + (fun x ↦ ‖A x‖) + B) n Q :=
      ((memLp_const 1).add hM.1.norm).add hM.2
    have heq : ((fun _ : StatePath ι H ↦ (1 : ℝ)) + (fun x ↦ ‖A x‖) + B) = Z := by
      funext x
      simp only [Pi.add_apply, Z, Real.norm_eq_abs]
    rwa [heq] at h
  have hZ₀ (x : StatePath ι H) : 0 ≤ Z x := by
    exact add_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (hB x)
  have hLp : MemLp (fun x ↦ (Z x) ^ (m + 1)) p Q := by
    have hm : (m + 1 : ℝ≥0∞) ≠ 0 := by positivity
    have hdiv : (n : ℝ≥0∞) / (m + 1 : ℝ≥0∞) = p := by
      push_cast [n]
      rw [ENNReal.mul_div_cancel_right hm (by simp)]
    have hdiv' : (n : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) = p := by
      simpa only [Nat.cast_add, Nat.cast_one] using hdiv
    have h := hZ.norm_rpow_div (q := ((m + 1 : ℕ) : ℝ≥0∞))
      (Or.inr (by simp)) (by simp)
    simpa only [hdiv', ENNReal.toReal_natCast, Real.rpow_natCast,
      Real.norm_eq_abs, abs_of_nonneg (hZ₀ _)] using h
  have hConst : 0 ≤ actionJetEnvelopeConstant m C := by
    unfold actionJetEnvelopeConstant
    positivity
  refine ⟨ENNReal.ofReal (actionJetEnvelopeConstant m C) * eLpNorm (fun x ↦ (Z x) ^ (m + 1)) p Q,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLp.eLpNorm_lt_top, ?_⟩
  intro u hu hu₁
  let F := fun x : StatePath ι H ↦ Real.exp (-u * A x-u ^ 2 * B x)
  let J := fun x : StatePath ι H ↦ physicalActionJet m (A x) (B x) u
  have hFM : AEMeasurable F Q := Real.continuous_exp.measurable.comp_aemeasurable
    ((aemeasurable_const.mul hMA).sub (aemeasurable_const.mul hMB))
  have hF : MemLp F p Q := by
    refine (memLp_const (Real.exp C)).mono hFM.aestronglyMeasurable ?_
    filter_upwards [hA] with x hx
    change ‖Real.exp (-u * A x-u ^ 2 * B x)‖ ≤ ‖Real.exp C‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos
      (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ u * C := by nlinarith only [mul_nonneg (sq_nonneg u) (hB x),
        mul_le_mul_of_nonneg_right hx hu]
      _ ≤ C := mul_le_of_le_one_left (by positivity) hu₁
  have h := physicalActionJet_eLpNorm_error m (p := p) hMA hMB (show 0 ≤ C by positivity)
    hA (Eventually.of_forall hB) hu hu₁
  have hE : MemLp (F-J) p Q := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hp)]
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLp.eLpNorm_lt_top)
  have hJ : MemLp J p Q := by
    have he : F - (F - J) = J := sub_sub_cancel _ _
    simpa only [he] using hF.sub hE
  rw [ENNReal.ofReal_mul (pow_nonneg hu _), mul_assoc] at h
  exact ⟨hF, hJ, h⟩

end
end C173
