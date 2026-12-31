/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCore
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqSphere

/-!
# From the square to the two-cell sphere

The linear change of coordinates identifies the cube with the closed disk
in the sup norm. It induces a homeomorphism of their boundary quotients.
This makes the second homotopy group a direct test of the map assertion.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace WhiteheadDirect
universe u

namespace TwoSphere

section Coordinates

/-- The coordinate cube with one unit interval per axis. -/
abbrev Square (n : ℕ) := I^(Fin n)

variable {n : ℕ}

theorem pack_mem (x : Square n) :
    (fun i => 2 * (x i : ℝ) - 1) ∈ closedBall (0 : Fin n → ℝ) 1 := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(x i).property.1], by linarith [(x i).property.2]⟩

theorem continuous_pack :
    Continuous fun x : Square n => (⟨fun i => 2 * (x i : ℝ) - 1, pack_mem x⟩ : Disk n) := by
  fun_prop

/-- Rescale each cubical coordinate from the unit interval to the closed disk coordinate range. -/
def pack : C(Square n, Disk n) where
  toFun x := ⟨fun i => 2 * (x i : ℝ) - 1, pack_mem x⟩
  continuous_toFun := continuous_pack

theorem coordinate_bound (x : Disk n) (i : Fin n) : -1 ≤ x.val i ∧ x.val i ≤ 1 := by
  have hx := x.property
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hx
  simpa only [Real.norm_eq_abs, abs_le] using hx i

/-- Rescale each disk coordinate back to the unit interval. -/
def unpack : C(Disk n, Square n) where
  toFun x i := ⟨(x.val i + 1) / 2, by
    obtain ⟨h₁,h₂⟩ := coordinate_bound x i
    exact ⟨by linarith, by linarith⟩⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have hv : Continuous (fun x : Disk n => x.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    exact (hv.add (continuous_const (y := (1 : ℝ)))).div_const (2 : ℝ)

theorem pack_unpack (x : Disk n) : pack (unpack x) = x := by
  apply Subtype.ext
  funext i
  change 2 * ((x.val i + 1) / 2) - 1 = x.val i
  ring

theorem unpack_pack (x : Square n) : unpack (pack x) = x := by
  funext i
  apply Subtype.ext
  change (2 * (x i : ℝ) - 1 + 1) / 2 = (x i : ℝ)
  ring

theorem pack_rim {x : Square n} (hx : x ∈ Cube.boundary (Fin n)) : (pack x).val ∈ sphere 0 1 := by
  have h := (pack x).property
  rw [mem_closedBall, dist_zero_right] at h
  rw [mem_sphere, dist_zero_right]
  apply h.eq_of_not_lt
  intro hl
  obtain ⟨i, hi⟩ := hx
  have hi' := (pi_norm_lt_iff zero_lt_one).mp hl i
  change ‖2 * (x i : ℝ) - 1‖ < 1 at hi'
  rcases hi with hi | hi <;> norm_num [hi] at hi'

theorem unpack_rim {x : Disk n} (hx : x.val ∈ sphere 0 1) : unpack x ∈ Cube.boundary (Fin n) := by
  rw [mem_sphere, dist_zero_right] at hx
  by_contra hn
  have h : ‖x.val‖ < 1 := by
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro i
    obtain ⟨h₁,h₂⟩ := coordinate_bound x i
    rw [Real.norm_eq_abs, abs_lt]
    constructor
    · apply lt_of_le_of_ne h₁
      intro hi
      apply hn
      refine ⟨i, Or.inl (Subtype.ext ?_)⟩
      change (x.val i + 1) / 2 = (0 : ℝ)
      linarith
    · apply lt_of_le_of_ne h₂
      intro hi
      apply hn
      refine ⟨i, Or.inr (Subtype.ext ?_)⟩
      change (x.val i + 1) / 2 = (1 : ℝ)
      linarith
  exact h.ne hx

end Coordinates

/-- Descend the folded disk chart through the cubical sphere quotient. -/
def fromCube : C(CubeSphere (Fin 2), stage.{u}.carrier) :=
  ⟨Quot.lift (quotient.comp pack) (fun _ _ h => Subtype.ext
    ((fold_boundary (pack_rim h.1)).trans (fold_boundary (pack_rim h.2)).symm)),
    continuous_quot_lift _ (quotient.comp pack).continuous⟩

/-- Map a coordinate disk point to its class in the cubical sphere. -/
def toCubeData : C(Disk 2, CubeSphere (Fin 2)) :=
  ⟨fun x => quotientPoint (unpack x), continuous_quotientPoint.comp unpack.continuous⟩

theorem toCube_factors : Function.FactorsThrough toCubeData quotient.{u} := by
  intro x y he
  rcases same_fiber he with he | ⟨hx,hy⟩
  · exact congrArg toCubeData he
  · exact boundary_eq (unpack_rim hx) (unpack_rim hy)

/-- Descend the coordinate sphere map through the folded disk presentation. -/
def toCube : C(stage.{u}.carrier, CubeSphere (Fin 2)) :=
  quotient_map.lift toCubeData toCube_factors

theorem toCube_quotient (x : Disk 2) :
    toCube (quotient.{u} x) = quotientPoint (unpack x) :=
  DFunLike.congr_fun (quotient_map.lift_comp toCubeData toCube_factors) x

theorem toCube_fromCube (x : CubeSphere (Fin 2)) : toCube (fromCube.{u} x) = x := by
  obtain ⟨x⟩ := x
  change toCube (quotient.{u} (pack x)) = quotientPoint x
  rw [toCube_quotient, unpack_pack]

/-- Identify the cubical sphere with the two-cell CW model. -/
def homeomorph : CubeSphere (Fin 2) ≃ₜ stage.{u}.carrier where
  toFun := fromCube
  invFun := toCube
  left_inv := toCube_fromCube
  right_inv := by
    intro y
    obtain ⟨x, rfl⟩ := quotient_map.surjective y
    rw [toCube_quotient]
    change quotient (pack (unpack x)) = _
    rw [pack_unpack]
  continuous_toFun := fromCube.continuous
  continuous_invFun := toCube.continuous

end TwoSphere

theorem NullMaps.sphere {B : Stage.{u}} (h : NullMaps B)
    (f : C(CubeSphere (Fin 2), B.carrier)) : f.Nullhomotopic := by
  open TwoSphere in
    let a := quotient.{u} (diskCenter 2)
    have hn := h stage finite connected a (no_epi a) (f.comp toCube)
    have he : (f.comp toCube).comp fromCube.{u} = f :=
      ContinuousMap.ext fun x => congrArg f (toCube_fromCube x)
    exact he ▸ hn.comp_left fromCube

theorem NullMaps.piTwo {B : Stage} (h : NullMaps B) (x : B.carrier) :
    Subsingleton (π_ 2 B.carrier x) :=
  homotopyGroup_subsingleton_of_null x h.sphere

end WhiteheadDirect
