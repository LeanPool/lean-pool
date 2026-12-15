/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exterior orthants of normalized convex apertures

Each exterior point is the root of a signed coordinate box of uniform side length. -/

@[expose] public section
noncomputable section

open Set Function
open scoped Pointwise

namespace C181Broader

-- Use the ordinary default heartbeat budget.
/-- The actual closed exterior of the normalized physical aperture contains a
uniform signed coordinate box rooted at each exterior point. The side is
1/16 in unit-period coordinates (angular side π/8), independent of the
point, degree, or polynomial. The printed small-cell condition suffices;
there is no additional smoothness or strict convexity assumption. -/
theorem fixedCell_exterior_contains_rooted_orthant {d : ℕ} {L : ℝ} (hL : 0 < L)
    (H : Set (PhysicalSpace d)) (hH : Convex ℝ H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8) :
    let E := (interior (fixedCellAngularWindow (inv_pos.mpr hL) H))ᶜ
    ∀ z ∈ E, ∃ σ : Fin d → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ t : Fin d → ℝ, (∀ i, t i ∈ Icc (0 : ℝ) (1 / 16)) →
      z + (fun i => ((σ i * t i : ℝ) : UnitAddCircle)) ∈ E := by
  classical
  dsimp only
  let hh := inv_pos.mpr hL
  let U := fixedCellAngularWindow hh H
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun y i => (y i : UnitAddCircle)
  let lin : PhysicalSpace d →ₗ[ℝ] (Fin d → ℝ) :=
    L⁻¹ • (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  let B := lin '' H
  let C := (univ : Set (Fin d)).pi (fun _ => Ioc (-(1 / 2 : ℝ)) (1 / 2))
  let J := (univ : Set (Fin d)).pi (fun _ => Ioo (-(1 / 2 : ℝ)) (1 / 2))
  have inside : H ⊆ centralSpatialCell hh := by
    intro x hx
    apply (centralSpatialCell_inv_iff hL x).mpr
    intro i
    have h := abs_le.mp (hSmall x hx i)
    exact ⟨by linarith only [h.1, hL], by linarith only [h.2, hL]⟩
  have eqU : U = q '' B := by
    dsimp [U, B]
    rw [fixedCellAngularWindow_eq_image hh H inside, Set.image_image]
    rfl
  have Bconvex : Convex ℝ B := hH.linear_image lin
  have Bsmall (x : Fin d → ℝ) (hx : x ∈ B) (i : Fin d) : |x i| ≤ 1 / 8 := by
    obtain ⟨y, hy, rfl⟩ := hx
    change |L⁻¹ * y.ofLp i| ≤ (1 : ℝ) / 8
    rw [abs_mul, abs_of_nonneg hh.le, inv_mul_eq_div]
    apply (div_le_iff₀ hL).2
    linarith only [hSmall y hy i]
  have BsubC : B ⊆ C := by
    intro x hx
    apply Set.mem_univ_pi.mpr
    intro i
    have hi := abs_le.mp (Bsmall x hx i)
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  have hJC : J ⊆ C := by
    intro x hx
    exact Set.mem_univ_pi.mpr (fun i => Ioo_subset_Ioc_self (Set.mem_univ_pi.mp hx i))
  have hJ : IsOpen J := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have qmap : IsOpenQuotientMap q := by
    change IsOpenQuotientMap (Pi.map (fun _ : Fin d => ((↑) : ℝ → UnitAddCircle)))
    refine IsOpenQuotientMap.piMap fun _ => ?_
    exact QuotientAddGroup.isOpenQuotientMap_mk
  have qinj : Set.InjOn q C := by
    intro x hx y hy ex
    funext i
    have hxi : x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
      convert Set.mem_univ_pi.mp hx i using 1; norm_num
    have hyi : y i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
      convert Set.mem_univ_pi.mp hy i using 1; norm_num
    have exi : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun ex i
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hxi hyi).1 exi
  have iq : q '' interior B ⊆ interior U := by
    apply interior_maximal _ (qmap.isOpenMap _ isOpen_interior)
    rw [eqU]
    exact image_mono interior_subset
  have back (x : Fin d → ℝ) (hx : x ∈ J) (hu : q x ∈ interior U) : x ∈ interior B := by
    have hs : q ⁻¹' interior U ∩ J ⊆ B := by
      intro v hv
      have hq : q v ∈ U := interior_subset hv.1
      rw [eqU] at hq
      obtain ⟨w, hw, hwv⟩ := hq
      have e := qinj (BsubC hw) (hJC hv.2) hwv
      simpa only [e] using hw
    exact interior_maximal hs ((isOpen_interior.preimage qmap.continuous).inter hJ) ⟨hu, hx⟩
  have far (x : Fin d → ℝ) (hC : x ∈ C) (hB : x ∉ B) : q x ∉ interior U := by
    intro hu
    have hq := interior_subset hu
    rw [eqU] at hq
    obtain ⟨w, hw, e⟩ := hq
    have ex := qinj (BsubC hw) hC e
    exact hB (ex ▸ hw)
  intro z hz
  change z ∉ interior U at hz
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))
  let y := (e z).val
  have qy : q y = z := e.symm_apply_apply z
  have yC : y ∈ C := by
    apply Set.mem_univ_pi.mpr
    intro i
    have h := (e z).property i
    convert h using 1; norm_num
  have move (v : Fin d → ℝ) :
      q (y + v) = z + (fun i => ((v i : ℝ) : UnitAddCircle)) := by
    rw [← qy]
    funext i
    exact AddCircle.coe_add (1 : ℝ) (y i) (v i)
  by_cases hfar : ∃ i, (1 / 4 : ℝ) ≤ |y i|
  · obtain ⟨j, hj⟩ := hfar
    let σ : Fin d → ℝ := fun i => if 0 ≤ y i then -1 else 1
    refine ⟨σ, fun i => ?_, fun t ht => ?_⟩
    · by_cases hi : 0 ≤ y i <;> simp [σ, hi]
    · let v : Fin d → ℝ := fun i => σ i * t i
      change z + (fun i => ((v i : ℝ) : UnitAddCircle)) ∉ interior U
      rw [← move]
      apply far
      · apply Set.mem_univ_pi.mpr
        intro i
        have yi := Set.mem_univ_pi.mp yC i
        have ti := ht i
        change y i + σ i * t i ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)
        by_cases hi : 0 ≤ y i
        · simp only [σ, ite_eq_left hi, neg_one_mul, Set.mem_Ioc]
          exact ⟨by linarith only [hi, ti.2], by linarith only [yi.2, ti.1]⟩
        · simp only [σ, ite_eq_right hi, one_mul, Set.mem_Ioc]
          exact ⟨by linarith only [yi.1, ti.1], by linarith only [lt_of_not_ge hi, ti.2]⟩
      · intro hb
        have small := abs_le.mp (Bsmall (y + v) hb j)
        have tj := ht j
        by_cases hi : 0 ≤ y j
        · have out : (1 / 4 : ℝ) ≤ y j := by simpa only [abs_of_nonneg hi] using hj
          have h := small.2
          change y j + σ j * t j ≤ (1 : ℝ) / 8 at h
          rw [show σ j = -1 by simp [σ, hi], neg_one_mul] at h
          linarith only [h, out, tj.2]
        · have out : (1 / 4 : ℝ) ≤ -y j := by simpa only [abs_of_neg (lt_of_not_ge hi)] using hj
          have h := small.1
          change -(1 / 8 : ℝ) ≤ y j + σ j * t j at h
          rw [show σ j = 1 by simp [σ, hi], one_mul] at h
          linarith only [h, out, tj.2]
  · have yout : y ∉ interior B := by
      intro hb
      have hu : q y ∈ interior U := iq (mem_image_of_mem q hb)
      rw [qy] at hu
      exact hz hu
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point Bconvex.interior isOpen_interior yout
    let σ : Fin d → ℝ := fun i => if 0 ≤ f (Pi.single i (1 : ℝ)) then 1 else -1
    refine ⟨σ, fun i => ?_, fun t ht => ?_⟩
    · by_cases hi : 0 ≤ f (Pi.single i (1 : ℝ)) <;> simp [σ, hi]
    · let v : Fin d → ℝ := fun i => σ i * t i
      have vJ : y + v ∈ J := by
        apply Set.mem_univ_pi.mpr
        intro i
        have ay : |y i| < (1 : ℝ) / 4 := lt_of_not_ge (fun h => hfar ⟨i, h⟩)
        have yi := abs_lt.mp ay
        have ti := ht i
        change y i + σ i * t i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
        by_cases hi : 0 ≤ f (Pi.single i (1 : ℝ))
        · simp only [σ, ite_eq_left hi, one_mul, Set.mem_Ioo]
          exact ⟨by linarith only [yi.1, ti.1], by linarith only [yi.2, ti.2]⟩
        · simp only [σ, ite_eq_right hi, neg_one_mul, Set.mem_Ioo]
          exact ⟨by linarith only [yi.1, ti.2], by linarith only [yi.2, ti.1]⟩
      have nonneg : 0 ≤ f v := by
        have e : v = ∑ i : Fin d, Pi.single i (v i) := (Finset.univ_sum_single v).symm
        rw [e, map_sum]
        apply Finset.sum_nonneg
        intro i hi
        have w : Pi.single i (v i) = (v i) • Pi.single i (1 : ℝ) := by
          funext j
          by_cases hji : j = i
          · subst j
            simp
          · simp [hji]
        rw [w, map_smul]
        change 0 ≤ (σ i * t i) * f (Pi.single i (1 : ℝ))
        by_cases hi' : 0 ≤ f (Pi.single i (1 : ℝ))
        · rw [show σ i = 1 by simp [σ, hi'], one_mul]
          exact mul_nonneg (ht i).1 hi'
        · rw [show σ i = -1 by simp [σ, hi'], neg_one_mul]
          exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (ht i).1) (le_of_not_ge hi')
      change z + (fun i => ((v i : ℝ) : UnitAddCircle)) ∉ interior U
      rw [← move]
      intro hu
      have h := hf (y + v) (back (y + v) vJ hu)
      rw [map_add] at h
      linarith only [h, nonneg]

end C181Broader
