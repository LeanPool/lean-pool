/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.DifferentialTopology.Handles.Annuli
public import LeanPool.ExoticFourSphere.DifferentialTopology.OrientedSphereCharts
public import LeanPool.ExoticFourSphere.DifferentialTopology.GluedOrientation

/-! Scaled circles in ℂ. -/

namespace ExoticFourSphere

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
noncomputable section
namespace DifferentialTopology.Handles

/-- A placement in ℂ. -/
@[ext] structure ScaledDisk where
  /-- Center of `ScaledDisk`, of type `ℂ`. -/
  center : ℂ
  /-- Radius of `ScaledDisk`, of type `ℝ`. -/
  radius : ℝ
  radius_pos : 0 < radius

namespace ScaledDisk
variable (p q : ScaledDisk)

/-- Parametrize defined by `p.center + p.radius • u`. -/
def parametrize (u : ℂ) : ℂ := p.center + p.radius • u
@[fun_prop] lemma continuous_parametrize : Continuous p.parametrize
  := by unfold parametrize; fun_prop
@[fun_prop] lemma smoothAt_parametrize (u : ℂ) : SmoothAt p.parametrize u
  := by unfold parametrize; fun_prop

@[tangent_differential] lemma smoothAt_parametrize.differentialRule (p : ScaledDisk) (u v : ℂ)
  : differential p.parametrize u v = p.radius • v := by
 unfold parametrize; simp [differentialProc, tangentProjection_eq_id]

/-- Inverse defined by `⟨-p.radius⁻¹ • p.center, p.radius⁻¹, inv_pos.mpr p.radius_pos⟩`. -/
def inverse : ScaledDisk := ⟨-p.radius⁻¹ • p.center, p.radius⁻¹, inv_pos.mpr p.radius_pos⟩
@[simp] lemma op_parametrize (z : ℂ) : p.inverse.parametrize (p.parametrize z) = z := by
 simp only [parametrize, inverse, smul_add, inv_smul_smul₀ p.radius_pos.ne', neg_smul]; abel

@[simp] lemma parametrize_op (z : ℂ) : p.parametrize (p.inverse.parametrize z) = z := by
 simp only [parametrize, inverse, smul_add, smul_inv_smul₀ p.radius_pos.ne', smul_neg,
   neg_smul]; abel

lemma injective_parametrize : Injective p.parametrize :=
    (show LeftInverse p.inverse.parametrize p.parametrize from p.op_parametrize).injective
@[simp] lemma parametrize_zero : p.parametrize 0 = p.center := by simp [parametrize]

lemma inverseGerms (z) : InverseGerms p.parametrize p.inverse.parametrize z :=
 ⟨⟨smoothAt_parametrize .., smoothAt_parametrize .., Eventually.of_forall p.op_parametrize⟩,
   Eventually.of_forall p.parametrize_op⟩

lemma diffeo : IsDiffeomorphism p.parametrize :=
    ⟨fun _ => (p.inverseGerms _).localDiffeoAt, p.injective_parametrize, fun _ => ⟨_,
      parametrize_op ..⟩⟩
lemma diffeoOn (K) : DiffeoOn p.parametrize K :=
    ⟨fun _ _ => p.diffeo.localDiffeoAt _, p.injective_parametrize.injOn⟩

@[simp] lemma parametrize_orientationSign (x) : orientationSign (.std ℂ) (.std ℂ) p.parametrize
  x = 1 := by
 rw[orientationSign_flat (p.diffeo.localDiffeoAt _), show differential p.parametrize x = p.radius
   • (1:ℂ→L[ℝ] ℂ)
    from ContinuousLinearMap.ext (smoothAt_parametrize.differentialRule p x),
      detSign_scale p.radius_pos]

/--
Compose the affine parametrizations by translating their centers and multiplying their radii.
-/
def compose : ScaledDisk :=
   ⟨p.parametrize q.center, p.radius*q.radius, mul_pos p.radius_pos q.radius_pos⟩
@[simp] lemma compose_parametrize : (p.compose q).parametrize = p.parametrize ∘ q.parametrize := by
 funext u; rw [comp_apply]
 simp only [compose, parametrize, smul_add, smul_smul, add_assoc]

/-- Unit defined by `⟨0, 1, one_pos⟩`. -/
def unit : ScaledDisk := ⟨0, 1, one_pos⟩
@[simp] lemma unit_parametrize : unit.parametrize = id := funext fun _ => by simp [unit,
  parametrize]

lemma eq_of_parametrize {p q : ScaledDisk} (e : p.parametrize = q.parametrize) : p = q := by
 have a : p.center = q.center := by rw [←parametrize_zero,←parametrize_zero, e]
 apply ScaledDisk.ext a
 have h := congrFun e 1
 simpa [parametrize, a] using h

@[simp] lemma compose_op : p.compose (p.inverse.compose q) = q :=
  eq_of_parametrize (funext fun _ => by simp)

@[simp] lemma op_compose : p.inverse.compose (p.compose q) = q :=
  eq_of_parametrize (funext fun _ => by simp)
lemma injective_compose : Injective p.compose :=
  (show LeftInverse p.inverse.compose p.compose from p.op_compose).injective

lemma mem_image_iff {p : ScaledDisk} {K : Set ℂ} {z} :
    z ∈ p.parametrize '' K ↔ p.inverse.parametrize z ∈ K := by
  constructor
  · rintro ⟨y, i, rfl⟩; rwa [op_parametrize]
  intro h; exact ⟨_, h, parametrize_op ..⟩

/-- Closed disk of twice the placement radius. -/
def doubleDisk : Set ℂ := p.parametrize '' closedDisk 2
lemma isCompact_doubleDisk : IsCompact p.doubleDisk :=
    (isCompact_closedDisk _).image p.continuous_parametrize
@[simp] lemma doubleDisk_compose : (p.compose q).doubleDisk = p.parametrize '' q.doubleDisk
  := by rw[doubleDisk, doubleDisk, compose_parametrize, image_comp]

lemma center_mem_doubleDisk : p.center ∈ p.doubleDisk := ⟨0, by simp, parametrize_zero p⟩
lemma parametrize_mem_doubleDisk {z : ℂ} (h : ‖z‖ ≤ 2) : p.parametrize z ∈ p.doubleDisk :=
    mem_image_of_mem _ (closedDisk_mem.mpr h)

/-- Open disk defined by `p.parametrize '' ball 0 1`. -/
def openDisk : Set ℂ := p.parametrize '' ball 0 1
/-- Closed disk defined by `p.parametrize '' closedUnitDisk`. -/
def closedDisk : Set ℂ := p.parametrize '' closedUnitDisk
lemma closedDisk_shell : p.closedDisk = p.openDisk ∪ p.parametrize '' unitCircleSet := by
 have h : closedUnitDisk = ball 0 1 ∪ unitCircleSet := by
    ext; rw[mem_union, mem_unitCircleSet, mem_ball_zero_iff, mem_closedUnitDisk_iff]
    exact le_iff_lt_or_eq
 rw[openDisk, closedDisk, h, image_union]

lemma closedDisk_doubleDisk : p.closedDisk ⊆ p.doubleDisk :=
    image_mono (fun _ h => closedDisk_mem.mpr ((mem_closedUnitDisk_iff.mp h).trans one_le_two))
end ScaledDisk

end DifferentialTopology.Handles

end

end

end ExoticFourSphere
