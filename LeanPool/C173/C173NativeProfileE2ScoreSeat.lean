/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1ScoreSeat
public import LeanPool.C173.C173NativeProfileE2GibbsMean
public import LeanPool.C173.C173NativeProfileE2QuadraticFubini
import Mathlib.Tactic.Ring

/-! # Exact B5 mixed slope and partition derivative in the trap direction -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory Set
open scoped NNReal ENNReal
namespace C173.Call47
open Pathwise RootDensity Call38 Call40 Call44 Call46 StaticEq30

private theorem trap_stiffness (G : SimpleGraph Site) [DecidableRel G.Adj] :
    harmonicGraphMatrix G 1 0 = 1 := by
  simp [harmonicGraphMatrix]

private theorem trap_unit_potential (G : SimpleGraph Site) [DecidableRel G.Adj]
    (x : Site → ℝ) :
    quarticPotential 0 0 (harmonicGraphMatrix G 1 0) x = (∑ i, x i^2)/2 := by
  rw [trap_stiffness]
  simp only [quarticPotential,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_div,add_zero,
    Matrix.one_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

/-- Original first trap coefficient of the signed path action, before
Gibbs normalization. Both endpoints are negative, the trace term is
positive, and the transformed force integral keeps its negative sign. -/
def nativeProfileTrapAction {H : ℝ≥0} (K : Matrix Site Site ℝ) (T : ℝ)
    (x : StatePath Site H) : ℝ :=
  let z := extendPath H.coe_nonneg x;
  -((∑ i, (z 0 i)^2)+(∑ i, (z H i)^2))/(4*T) +
    16*(H:ℝ)/2 -
    (∫ t in 0..(H:ℝ), ∑ i, z t i*(K *ᵥ z t) i)/(2*T)

/-- The original B5 trap-direction slope at a harmonic chart point is
exactly the signed quadratic path action in physical units. -/
theorem nativeProfile_trap_slope_eq_action (G : PairGraph) (α k T : ℝ)
    {H : ℝ≥0} (x : StatePath Site H) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α k
    nativeGraphActionSlope Γ H.coe_nonneg x K T (α,k,0) (1,0,0) =
      nativeProfileTrapAction K T x := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α k
  let z := extendPath H.coe_nonneg x
  change mixedActionLinearScore K K (harmonicGraphMatrix Γ 1 0) T 0 0 H z =
    nativeProfileTrapAction K T x
  unfold mixedActionLinearScore
  rw [show (fun _ : Site ↦ (0:ℝ)) = 0 from rfl,trap_unit_potential,trap_unit_potential]
  have hd (i : Site) : harmonicGraphMatrix Γ 1 0 i i = 1 := by
    simp [trap_stiffness]
  have hf (t : ℝ) (i : Site) :
      mixedDirectionalForce (harmonicGraphMatrix Γ 1 0) 0 (z t) i = z t i := by
    change ((harmonicGraphMatrix Γ 1 0) *ᵥ z t) i + 0*(z t i)^3 = _
    simp [trap_stiffness]
  have he (t : ℝ) (i : Site) : extraForce K K 0 (z t) i = 0 := by
    simp [extraForce,Call33.deltaForce]
  have hg (t : ℝ) (i : Site) : quarticForce K 0 0 (z t) i = (K *ᵥ z t) i := by
    simp [quarticForce,Matrix.mulVec,dotProduct]
  simp only [hd,hf,he,hg,add_zero,mul_zero,zero_div,zero_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one]
  unfold nativeProfileTrapAction
  norm_num [Site]
  ring

/-- The normalized Gibbs singleton in the true trap direction is minus the
original harmonic mean of the trace cost. -/
theorem nativeProfile_trap_partition_ratio_eq (G : PairGraph) {α k T : ℝ}
    (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T) :
    nativeGraphPartitionRatio (pairSimpleGraph G) T [(1,0,0)] (α,k,0) =
      -(∫ x, nativeProfileInitialTrapCost T x ∂initialReference G α k T) := by
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α k
  let Z := gibbsNormalizer 0 0 K T
  let f := nativeProfileInitialTrapCost T
  have hZ : 0 < Z := by
    have hh := nativeGraphMixedPartitionJet_nil_pos Γ hT (α,k,0) hα hk le_rfl
    rw [nativeGraphMixedPartitionJet_nil] at hh
    exact hh
  have hf (x : Site → ℝ) : nativeGraphPartitionMultiplier Γ T [(1,0,0)] x = -f x := by
    simp only [nativeGraphPartitionMultiplier,nativeGraphPotential,mul_one]
    change -quarticPotential 0 0 (harmonicGraphMatrix Γ 1 0) x/T = -f x
    rw [trap_unit_potential]
    unfold f nativeProfileInitialTrapCost
    ring
  unfold nativeGraphPartitionRatio
  rw [nativeGraphMixedPartitionJet_nil]
  change nativeGraphMixedPartitionJet Γ T [(1,0,0)] (α,k,0) / Z =
    -(∫ x, f x ∂initialReference G α k T)
  unfold nativeGraphMixedPartitionJet
  simp only [hf]
  have hQ : initialReference G α k T = gibbsMeasure 0 0 K T := by
    unfold initialReference
    rw [pairStiffness_eq_harmonicGraphMatrix]
  have hm : Measurable (fun x ↦ gibbsWeight 0 0 K T x / Z) :=
    ((continuous_gibbsWeight 0 0 K T).div_const _).measurable
  rw [hQ,gibbsMeasure,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_div, ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    have hp : 0 ≤ gibbsWeight 0 0 K T x / Z :=
      div_nonneg (Real.exp_pos _).le hZ.le
    change -f x * gibbsWeight 0 0 K T x / Z =
      -((ENNReal.ofReal (gibbsWeight 0 0 K T x / Z)).toReal • f x)
    rw [ENNReal.toReal_ofReal hp,smul_eq_mul]
    ring

end C173.Call47
