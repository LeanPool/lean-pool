/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneHardLimit
public import LeanPool.FermiWindowDepletion.C181Broader.HardRoofConcavity
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10FixedBody
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import all LeanPool.FermiWindowDepletion.C181Broader.HardRoofDirectionAdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hard Roof Mesh Witness -/

public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Pointwise Topology
namespace C181Broader

/-- The hard torus limit fixes its value regardless of choice of grade
enumeration, finite spectrum or ambient aperture Hilbert basis. -/
theorem hardRoof_torus_limit_unique {d : ℕ} {A F : Set (PhysicalSpace d)} {s a b : ℝ}
    (ha : IsFixedBodyHardTorusLimit A F s a) (hb : IsFixedBodyHardTorusLimit A F s b) : a = b := by
  classical
  obtain ⟨K, act, hK, hact, hlim⟩ := ha
  obtain ⟨K', act', hK', hact', hlim'⟩ := hb
  have eqK : K' = K := funext fun n => Finset.ext fun k => (hK' n k).trans (hK n k).symm
  subst K'
  have coinc : ∀ᶠ n : ℕ in atTop, act n = act' n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨hl, I, h⟩ := hact n hn
    obtain ⟨hl', I', h'⟩ := hact' n hn
    obtain ⟨V, v, _⟩ := exists_hilbertBasis
      (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict ((s * (n : ℝ)) • A)))
    exact tendsto_nhds_unique (h v) (h' v)
  apply tendsto_nhds_unique hlim
  apply hlim'.congr'
  filter_upwards [coinc] with n hn
  rw [hn]

/-- Unweighted native mesh profile, its true pre-log all-grade floor and
every directional limit. The physical hard mesh value is twice the roof
integral divided by s^(d+1). -/
@[expose] def IsProfiledHardMesh {d : ℕ} (A F : Set (PhysicalSpace d)) (s T : ℝ) : Prop :=
  let B := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' F
  let E := (interior ((fun x : PhysicalSpace d => fun i =>
      ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ
  E.Nonempty ∧ HardPositive B E ∧ ∃ (C : ℝ) (g : (Fin d → ℝ) → ℝ),
    Integrable g volume ∧ (∀ x, g x ∈ Icc 0 C) ∧ (∀ x ∉ interior B, g x = 0) ∧
    (∀ x ∈ interior B, HardDir B E x (g x)) ∧ (2 : ℝ) * (∫ x, g x) / s^(d + 1) = T

/-- Hard-only restoration of the interior profile which the original
printed action theorem discards after using its integral. -/
theorem small_hard_mesh_has_profile {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (f0 : (0 : PhysicalSpace d) ∈ interior F) :
    ∃ S > 0, ∀ s : ℝ, 0 < s → s < S → ∀ β : ℝ, 0 < β → β ≤ 2 →
      ∀ T : ℝ, IsFixedBodyHardTorusLimit A (β • F) s T → IsProfiledHardMesh A (β • F) s T := by
  classical
  obtain ⟨MA, ba⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  obtain ⟨MF, bf⟩ := hF.isBounded.subset_closedBall (0 : PhysicalSpace d)
  let Amax := max 1 MA
  let J := max 1 MF
  let B := closedBall (0 : PhysicalSpace d) (2 * J + 1)
  let M := max 1 ((2 * J + 1) / (2 * Real.pi))
  let K₀ := C182LargeR.shiftRate M Amax + Real.log (8 * ((64 / Real.pi) * (d : ℝ))^2)
  let C := Real.pi * Real.log 4 / 16
  have p₂ : 0 < 2 * Real.pi := by positivity
  have Apos : 0 < Amax := zero_lt_one.trans_le (le_max_left _ _)
  have Jpos : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  have Cpos : 0 < C := div_pos (mul_pos Real.pi_pos (Real.log_pos (by norm_num))) (by norm_num)
  let κ := max (32 / Real.pi) (K₀ / C)
  have κpos : 0 < κ := (div_pos (by norm_num : (0 : ℝ) < 32) Real.pi_pos).trans_le (le_max_left _
    _)
  have rate : K₀ ≤ (Real.pi * Real.log 4) * κ / 16 := by
    calc
      _ ≤ κ * C := (div_le_iff₀ Cpos).mp (le_max_right _ _)
      _ = _ := by dsimp only [C]; ring
  have ap (x) (hx : x ∈ A) : ‖x‖ ≤ Amax :=
    (by simpa only [mem_closedBall, dist_eq_norm, sub_zero] using ba hx : ‖x‖ ≤ MA).trans
      (le_max_right _ _)
  have fp (x) (hx : x ∈ F) : ‖x‖ ≤ J :=
    (by simpa only [mem_closedBall, dist_eq_norm, sub_zero] using bf hx : ‖x‖ ≤ MF).trans
      (le_max_right _ _)
  have freq (x) (hx : x ∈ eq10CycleBand B) : ‖x‖ ≤ M := by
    have h : ‖(2 * Real.pi) • x‖ ≤ 2 * J + 1 := by
      simpa only [B, mem_closedBall, dist_eq_norm, sub_zero] using (show (2 * Real.pi) • x ∈ B
        from hx)
    rw [norm_smul, Real.norm_of_nonneg p₂.le] at h
    exact ((le_div_iff₀ p₂).2 (by linarith only [h])).trans (le_max_right _ _)
  let S := min (Real.pi / (4 * Amax)) (1 / (κ * (1 + Real.sqrt (d : ℝ))))
  have Spos : 0 < S := lt_min (div_pos Real.pi_pos (mul_pos (by norm_num) Apos))
    (div_pos zero_lt_one (mul_pos κpos (by positivity)))
  have small (s : ℝ) (_ : 0 < s) (hs : s < S) : s * Amax ≤ Real.pi / 4 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<4) Apos)).mp (hs.trans_le (min_le_left _
      _))
    linarith only [h]
  refine ⟨S, Spos, ?_⟩
  intro s hs hS β hb hβ T hT
  have squeeze : Real.sqrt (d : ℝ) * (κ * s) ≤ 1 := by
    have hp : 0 < κ * (1 + Real.sqrt (d : ℝ)) := mul_pos κpos (by positivity)
    have h := (lt_div_iff₀ hp).mp (hS.trans_le (min_le_right _ _))
    nlinarith only [h, mul_nonneg κpos.le hs.le]
  let N := ⌈1 / s⌉₊
  have Nr : 1 ≤ s * (N : ℝ) := by
    have h := (div_le_iff₀ hs).mp (Nat.le_ceil (1 / s))
    simpa only [N, mul_comm s] using h
  have Nd : 1 ≤ (κ * s) * (2 * Real.pi * (N : ℝ)) / 64 := by
    have hκ : (32 : ℝ) ≤ κ * Real.pi := (div_le_iff₀ Real.pi_pos).mp (le_max_left _ _)
    have hN := mul_le_mul_of_nonneg_left Nr (show 0 ≤ 2 * Real.pi * κ by positivity)
    exact (le_div_iff₀ (by norm_num : (0 : ℝ)<64)).mpr (by nlinarith only [hκ, hN])
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let E := e '' (β • F)
  have eback : e.symm '' E = β • F := by
    rw [show E = e '' (β • F) from rfl, Set.image_image]
    simp only [LinearEquiv.symm_apply_apply, Set.image_id']
  have ht : IsCompact E :=
    (hF.smul _).image (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).continuous
  have ct : Convex ℝ E := (cF.smul β).linear_image e.toLinearMap
  have it : (0 : Fin d → ℝ) ∈ interior E := by
    rw [← show (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) '' interior (β • F) = interior E
      from (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).image_interior _]
    have o : (0 : PhysicalSpace d) ∈ interior (β • F) := by
      rw [interior_smul₀ hb.ne']
      exact ⟨0, f0, smul_zero _⟩
    exact ⟨0, o, rfl⟩
  have betaBound (u) (hu : u ∈ β • F) : ‖u‖ ≤ 2 * J := by
    obtain ⟨v, hv, rfl⟩ := mem_smul_set.mp hu
    rw [norm_smul, Real.norm_of_nonneg hb.le]
    exact mul_le_mul hβ (fp v hv) (norm_nonneg _) (by norm_num)
  have pad : ∀ u ∈ e.symm '' E, ∀ x : PhysicalSpace d,
      (∀ i, |x.ofLp i| ≤ κ * s) → u + x ∈ B := by
    intro u hu x hx
    rw [eback] at hu
    have hX := (eq10BoxNorm x (mul_nonneg κpos.le hs.le) hx).trans squeeze
    apply mem_closedBall.mpr
    rw [dist_eq_norm, sub_zero]
    exact (norm_add_le _ _).trans (add_le_add (betaBound u hu) hX)
  have coord : ∀ u ∈ E, ∀ i, |u i| ≤ 2 * J := by
    rintro u ⟨v, hv, rfl⟩ i
    have q := (PiLp.norm_apply_le v i).trans (betaBound v hv)
    change |v.ofLp i| ≤ 2 * J
    simpa only [Real.norm_eq_abs] using q
  obtain ⟨K, g, act, kg, gi, gb, off, hdirection, hact, limit⟩ :=
    fixedCell_printed_hard_spatial_limit hd E ht ct (interior_subset it) A hA cA
      hs κpos (le_max_left _ _) Apos.le (by positivity : 0 ≤ 2 * J) ap (small s hs hS)
      Nr Nd rate B isClosed_closedBall.measurableSet pad freq coord
  obtain ⟨_, nonempty, all⟩ := fixedCell_printed_physical_all_grade_floor hd E ct (interior_subset
    it) A hA cA
      hs κpos (le_max_left _ _) Apos.le ap (small s hs hS) Nr Nd rate B
        isClosed_closedBall.measurableSet
      pad freq coord
  have other : IsFixedBodyHardTorusLimit A (β • F) s ((2 : ℝ) * (∫ x, g x) / s^(d + 1)) :=
    ⟨K, act, kg, hact, limit⟩
  exact ⟨nonempty, (fun n hn k hk => (all n hn k hk).1), _, g, gi, gb, off, hdirection,
    hardRoof_torus_limit_unique other hT⟩

end C181Broader
