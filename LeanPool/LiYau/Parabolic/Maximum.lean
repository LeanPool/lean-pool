/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Parabolic.PoleFlat
public import LeanPool.LiYau.Vector.StepCompact

/-! # A spatial maximum principle for a local smooth germ -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold Distributions
namespace LiYau.VectorForm.Parabolic
noncomputable section
open Subelliptic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => ℝ × X
local notation "J" => 𝓘(ℝ,X)
local notation "S" => 𝓘(ℝ,ℝ)
local notation "Q" => ModelWithCorners.prod S J
variable {Y : ι → Field 𝓘(ℝ, X) X} {K : TopologicalSpace.Compacts (ℝ × X)}
  [FiniteDimensional ℝ X] [Fintype ι]
local notation "F" => 𝓓_{K}(ℝ × X, ℝ)
local notation "δ" => Subelliptic.diff
variable {O : Set (ℝ × X)} {w : ℝ → X → ℝ}
variable {A : ι → X → ℝ} {a t M : ℝ} {U : Set X} {x : X}

theorem local_maximum {f : X → ℝ} (Y : ι → Field J X)
    (c : ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) (l : IsLocalMax f x) (p : 0 ≤ f x) :
    laplace Y (euclideanCorrection Y) f x ≤ 0 := by
  let _ := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let ν : Measure X := Measure.addHaar
  have v : VolumeCoordinates J ν ν (Homeomorph.refl X) :=
    ⟨contMDiff_id,contMDiff_id,Measure.map_id⟩
  obtain ⟨U,u,o,i⟩ := _root_.mem_nhds_iff.mp
    (c.and (show ∀ᶠ y in 𝓝 x, f y ≤ f x from l))
  obtain ⟨χ,d,_,b,r,j⟩ := bump J isCompact_singleton o (singleton_subset_iff.mpr i)
  have g : CMDiff ∞ (χ * f) := by
    intro y
    by_cases h : y ∈ tsupport χ
    · exact (d y).mul (u (b h)).1
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
    simp [show χ z = 0 from hz]
  have e : χ * f =ᶠ[𝓝 x] f := by
    filter_upwards [j x rfl] with y hy
    simp [show χ y = 1 from hy]
  have m (y) : (χ * f) y ≤ (χ * f) x := by
    rw [e.self_of_nhds,Pi.mul_apply]
    by_cases h : y ∈ tsupport χ
    · exact (mul_le_mul_of_nonneg_left (u (b h)).2 (r y).1).trans
        (mul_le_of_le_one_left p (r y).2)
    rwa [image_eq_zero_of_notMem_tsupport h,zero_mul]
  have q := ((squares Y).maximum v.density g g m).1
  rw [squares_operator v.density g (fun i =>
    ⟨(euclideanCorrection_smooth Y i).contMDiff,euclideanCorrection_adjoint ν Y i⟩),
    laplace_congr _ _ e] at q
  exact q

end
end LiYau.VectorForm.Parabolic
