/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.Cuts
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Prism.Beacon

/-! # Interior tips of sectors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

namespace Mist
variable (k : Sector ι) (d : ℝ)

open scoped Classical in
/-- The point `d • dir k.solid.choose`, a scaling by `d` of a chosen direction in the solid part of
the sector `k`. -/
def tip := d • dir k.solid.choose

open scoped Classical in
@[simp] lemma tip_none : tip k d none = d := by simp [tip]

open scoped Classical in
@[simp] lemma tip_zero : tip k 0 = 0 := by simp [tip]

open scoped Classical in
@[fun_prop] lemma tip_continuous : Continuous (tip k) := by unfold tip; fun_prop

open scoped Classical in
/-- Enlarge the cone by translation; use open cells in the spectral arguments. -/
def halo : Set (Space ι) := {p | tip k d + mom ι p ∈ interior k.cone}

variable {d} (hd : 0 < d)
include hd

open scoped Classical in
lemma tip_inside : tip k d ∈ interior k.cone :=
  Sector.smul_interior hd ((Sector.dir_mem_interior_cone _).mpr k.solid.choose_spec)

open scoped Classical in
lemma halo_cover : mom ι ⁻¹' k.cone ⊆ halo k d :=
  fun _ hp => Sector.interior_add (tip_inside _ hd) hp

open scoped Classical in
lemma halo_cell : IsCell (halo k d) := by
  have h := Cell.univ.inside k (-tip k d) (by simp [tip_inside k hd])
  simp only [Cell,univ_inter,sub_neg_eq_add] at h
  convert h using 1
  ext p; simp [halo,add_comm]

omit hd

open scoped Classical in
lemma halo_settles (p) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), p ∈ halo k e ↔ mom ι p ∈ k.cone := by
  by_cases h : mom ι p ∈ k.cone
  · filter_upwards [self_mem_nhdsWithin] with d hd using iff_of_true (halo_cover _ hd h) h
  · have e : ∀ᶠ d in 𝓝 (0:ℝ), tip k d + mom ι p ∉ k.cone :=
      (k.cone_closed.isOpen_compl.preimage
        ((tip_continuous k).add continuous_const)).mem_nhds (by simp [h])
    exact (e.mono fun _ hh => iff_of_false
      (fun hp => hh (interior_subset hp)) h).filter_mono nhdsWithin_le_nhds

variable (d)

open scoped Classical in
/-- Wall displacement, nonpositive on the cone and cutting out a halo face at log 2. -/
def dab (f : Face ι) := (Real.log 2 / -(f (tip k d))) • f

variable {d}
include hd

open scoped Classical in
lemma halo_iff (p) :
    p ∈ halo k d ↔ ∀ f ∈ k.faces, dab k d f (mom ι p) < Real.log 2 := by
  rw [halo,mem_ofPred_eq,Sector.interior_cone_faces]
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  have hp := neg_pos.mpr (Sector.interior_cone_faces.mp (tip_inside k hd) _ hf)
  rw [map_add,dab,smul_apply,smul_eq_mul,div_mul_eq_mul_div,
    div_lt_iff₀ hp,mul_lt_mul_iff_right₀ (by positivity)]
  constructor <;> intro <;> linarith

open scoped Classical in
lemma dab_low {f} (hf : f ∈ k.faces) (x : Slope ι) (hx : x ∈ k) :
    dab k d f (dir x) ≤ 0 := by
  have hp := neg_pos.mpr (Sector.interior_cone_faces.mp (tip_inside k hd) _ hf)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Sector.mem_iff_faces.mp hx _ hf)

end Mist
end OAI.NumberTheory.EllipticRank.Apex
