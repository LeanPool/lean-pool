/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedWeakRisk
public import LeanPool.NoisyCubicShell.U1.CubicVerifiedStrongPrediction
public import LeanPool.NoisyCubicShell.U1.CubicJointWeakExact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Asymptotics.Defs

/-! # Cubic Selected Threshold -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Heat marginal on the actual center and all distinct sites read from the shell. -/
def selectedJointHeat (r : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) :=
  selectedThermalAtom u hu hs (fun p : ↥(cubicPredictionPacket (r + 1)) => p.val)

/-- The finite physical conditional-marked Pearson statement on the selected Gibbs marginal.
-/
theorem selectedJointPearson_weak_limit (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℕ → ℝ)
    (hd : ∀ᶠ r in atTop, |δ r| ≤ 1) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ < 1)
    (ha : ∀ᶠ r in atTop, biasScale r ((δ r) ^ 2) ≤ a₀) :
    Tendsto
      (fun r =>
        pearson
          (cubeJoint r (selectedJointHeat r u hu hs) (δ r)
            (fun τ p => decide (τ (cubicPacketShell (r + 1) p) ≠ 0))
            (fun τ => decide (τ (cubicPacketCenter (r + 1)) ≠ 0)))
          (cubeJointReference r (selectedJointHeat r u hu hs)))
      atTop (𝓝 0) :=
  by
  apply
    cubeJoint_weak_bias_tendsto_exact (H := fun r => ↥(cubicPredictionPacket (r + 1)) → Bit)
      (fun r => selectedJointHeat r u hu hs) _ δ hd _ _ ha₀ ha₁ ha
  intro r
  unfold Valid selectedJointHeat
  constructor
  · exact fun v => selectedThermalAtom_nonneg u hu hs _ v
  · refine
      Eq.trans ?_
        (selectedThermalAtom_total u hu hs
          (fun p : ↥(cubicPredictionPacket (r + 1)) => p.val))
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext τ
    simp only [Finset.mem_univ]

/-- Physical squared detector biases permitting the requested shell-only prediction error. -/
def admissibleSquaredBias (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (e : ℝ) :
    Set ℝ :=
  (fun δ : ℝ => δ ^ 2) '' (Set.Icc 0 1 ∩ {δ | cubicSelectedHaarRisk R u hu hs δ ≤ e})

/-- A fixed deterministic rule has continuous physical risk as detector bias varies. -/
theorem continuous_cubicHaarDecisionRisk (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (D : CubeOutput R → Bit) : Continuous (fun δ => cubicHaarDecisionRisk R u hu hs δ D) :=
  by
  unfold cubicHaarDecisionRisk selectedPhysicalRisk bitRisk finiteEventMass
  apply continuous_finsetSum
  intro p _
  split
  · unfold spinDataProduct physicalDetectorMass
    apply Continuous.const_mul
    apply Continuous.const_mul
    apply continuous_finsetProd
    intro i _
    unfold bsc
    fun_prop
  · exact continuous_const

/-- The allowed squared biases form a compact set, including all of its extremizers. -/
theorem isCompact_admissibleSquaredBias (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (e : ℝ) : IsCompact (admissibleSquaredBias R u hu hs e) := by
  classical
  have eq :
    {δ | cubicSelectedHaarRisk R u hu hs δ ≤ e} =
      ⋃ D : CubeOutput R → Bit, {δ | cubicHaarDecisionRisk R u hu hs δ D ≤ e} :=
    by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨_, h⟩
    · rintro ⟨D, h⟩
      exact le_trans (selectedBestRule_min _ _ _ _ _ _ _ _ _ D) h
  unfold admissibleSquaredBias
  rw [eq]
  apply IsCompact.image _ (continuous_pow 2)
  apply isCompact_Icc.inter_right
  exact
    isClosed_iUnion_of_finite fun D =>
      isClosed_le (continuous_cubicHaarDecisionRisk R u hu hs D) continuous_const

/-- At large radii weak-scale biases cannot attain a fixed sub-chance error. -/
private theorem weak_excludes_tol (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) {e : ℝ}
    (he : e < 1 / 2) :
    ∀ᶠ r : ℕ in atTop,
      ∀ δ : ℝ,
        0 ≤ δ →
          δ ≤ 1 →
            cubicSelectedHaarRisk (r + 1) u hu hs δ ≤ e →
              (1 / (1152 * Real.exp 1)) / ((r : ℝ) + 1) ≤ δ ^ 2 :=
  by
  let E (r : ℕ) := Real.sqrt (16 / sideLength r * ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2)) / 2
  have hi := (tendsto_inv_atTop_zero.comp cubeside_atTop).const_mul (16 : ℝ)
  have h0 :
    Tendsto (fun r => 16 / sideLength r * ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2)) atTop (𝓝 0) := by
    convert hi.mul_const (2 : ℝ) using 1 <;> norm_num [Function.comp_apply, div_eq_mul_inv]
  have he0 : Tendsto E atTop (𝓝 0) := by
    simpa only [E, Real.sqrt_zero, zero_div, Function.comp_apply] using
      ((Real.continuous_sqrt.tendsto (0 : ℝ)).comp h0).div_const 2
  filter_upwards [he0.eventually_lt_const (show (0 : ℝ) < 1 / 2 - e by linarith)] with r hx
  intro δ hd0 hd1 hgood
  by_contra! hsmall
  have hp : 0 < Real.exp 1 := Real.exp_pos _
  have hr : 0 < (r : ℝ) + 1 := by positivity
  have hprod : (δ ^ 2 * ((r : ℝ) + 1)) * (1152 * Real.exp 1) < 1 :=
    (lt_div_iff₀ (show (0 : ℝ) < 1152 * Real.exp 1 by positivity)).mp
      ((lt_div_iff₀ hr).mp hsmall)
  have hL : sideLength r ≤ 3 * ((r : ℝ) + 1) := by
    unfold sideLength
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have ha : biasScale r (δ ^ 2) ≤ 1 / 2 :=
    by
    unfold biasScale
    nlinarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ Real.exp 1 * δ ^ 2 by positivity),
      hprod]
  have hh := (cubicSelectedHaarRisk_weak r u hu hs δ hd0 hd1 ha (by norm_num)).2
  change E r < _ at hx
  change _ ≤ E r at hh
  linarith

/-- At all sufficiently large radii one actually admissible bias costs exactly K/R. -/
private theorem upper_tol (u B : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) {e : ℝ}
    (he : (1 - selectedMagnetization u hu hs) / 2 < e) :
    ∀ᶠ R : ℕ in atTop, (52428800 : ℝ) / (R : ℝ) ∈ admissibleSquaredBias R u hu hs e :=
  by
  let D (R : ℕ) : ℝ := min 1 (Real.sqrt (52428800 / (R : ℝ)))
  have hD0 (R : ℕ) : 0 ≤ D R := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hD1 (R : ℕ) : D R ≤ 1 := min_le_left _ _
  have hcut : ∀ᶠ R : ℕ in atTop, 52428800 ≤ R := eventually_ge_atTop _
  have heq : ∀ᶠ R : ℕ in atTop, (D R) ^ 2 = 52428800 / (R : ℝ) ∧ 0 < (R : ℝ) :=
    by
    filter_upwards [hcut] with R hR
    have hr : (52428800 : ℝ) ≤ R := by exact_mod_cast hR
    have hp : (0 : ℝ) < R := by linarith
    have hrat : (52428800 : ℝ) / (R : ℝ) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
    have hroot : Real.sqrt (52428800 / (R : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by simpa using hrat⟩
    exact
      ⟨by
        simp only [D, min_eq_right hroot,
          Real.sq_sqrt (show (0 : ℝ) ≤ 52428800 / (R : ℝ) by positivity)],
        hp⟩
  have hscale : ∀ᶠ R : ℕ in atTop, 52428800 ≤ (D R) ^ 2 * (R : ℝ) :=
    by
    filter_upwards [heq] with R h
    rw [h.1, div_mul_cancel₀ _ h.2.ne']
  have hlim := cubicSelectedHaarRisk_strong_verified u B hu hs hAct hB D hD0 hD1 hscale
  filter_upwards [hlim.eventually_lt_const he, heq] with R h hsq
  exact ⟨D R, ⟨⟨hD0 R, hD1 R⟩, le_of_lt h⟩, hsq.1⟩

/-- Printed matching-scale synthesis: the *attained* smallest physical squared bias
for tolerance q<e<1/2 lies between two positive multiples of inverse radius. -/
theorem cubicSelected_minSquaredBias_bounds (u B : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) {e : ℝ}
    (heq : (1 - selectedMagnetization u hu hs) / 2 < e) (he : e < 1 / 2) :
    ∀ᶠ r : ℕ in atTop,
      ∃ α : ℝ,
        IsLeast (admissibleSquaredBias (r + 1) u hu hs e) α ∧
          (1 / (1152 * Real.exp 1)) / ((r : ℝ) + 1) ≤ α ∧ α ≤ 52428800 / ((r : ℝ) + 1) :=
  by
  have hup := (tendsto_add_atTop_nat 1).eventually (upper_tol u B hu hs hAct hB heq)
  filter_upwards [hup, weak_excludes_tol u hu hs he] with r hu' hl
  have hmem : 52428800 / ((r : ℝ) + 1) ∈ admissibleSquaredBias (r + 1) u hu hs e := by
    simpa only [Nat.cast_add, Nat.cast_one] using hu'
  obtain ⟨α, hm⟩ :=
    (isCompact_admissibleSquaredBias (r + 1) u hu hs e).exists_isLeast ⟨_, hmem⟩
  refine ⟨α, hm, ?_, hm.2 hmem⟩
  obtain ⟨δ, ⟨⟨hd0, hd1⟩, hgood⟩, hα⟩ := hm.1
  exact hα ▸ hl δ hd0 hd1 hgood

/-- Least squared physical detector bias at the prescribed tolerance; the admissible
set is nonempty at all sufficiently large radii and its infimum is attained. -/
def minimumSquaredBias (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (e : ℝ) : ℝ :=
  sInf (admissibleSquaredBias R u hu hs e)

/-- Literal Θ(1/R) for the least squared detector bias, along every positive integer radius.
-/
theorem cubicSelected_minSquaredBias_isTheta (u B : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (hB : 131072 ≤ B) {e : ℝ}
    (heq : (1 - selectedMagnetization u hu hs) / 2 < e) (he : e < 1 / 2) :
    (fun r : ℕ => minimumSquaredBias (r + 1) u hu hs e) =Θ[atTop]
      (fun r : ℕ => 1 / ((r : ℝ) + 1)) :=
  by
  have h := cubicSelected_minSquaredBias_bounds u B hu hs hAct hB heq he
  have hh :
    ∀ᶠ r : ℕ in atTop,
      0 ≤ minimumSquaredBias (r + 1) u hu hs e ∧
        (1 / (1152 * Real.exp 1)) / ((r : ℝ) + 1) ≤ minimumSquaredBias (r + 1) u hu hs e ∧
          minimumSquaredBias (r + 1) u hu hs e ≤ 52428800 / ((r : ℝ) + 1) :=
    by
    filter_upwards [h] with r hr
    obtain ⟨α, hα, hl, hu'⟩ := hr
    unfold minimumSquaredBias
    rw [hα.csInf_eq]
    exact ⟨le_trans (by positivity) hl, hl, hu'⟩
  constructor
  · refine Asymptotics.isBigO_iff.mpr ⟨52428800, ?_⟩
    filter_upwards [hh] with r hr
    rw [Real.norm_of_nonneg hr.1,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) by positivity)]
    simpa only [div_eq_mul_inv, one_mul] using hr.2.2
  · refine Asymptotics.isBigO_iff.mpr ⟨1152 * Real.exp 1, ?_⟩
    filter_upwards [hh] with r hr
    rw [Real.norm_of_nonneg hr.1,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / ((r : ℝ) + 1) by positivity)]
    have hpos : 0 < 1152 * Real.exp 1 := by positivity
    have hr' :
      (1 / ((r : ℝ) + 1)) / (1152 * Real.exp 1) ≤ minimumSquaredBias (r + 1) u hu hs e := by
      convert hr.2.1 using 1; ring
    exact (div_le_iff₀ hpos).mp hr' |>.trans (le_of_eq (mul_comm _ _))

end
end U1.Chi
