/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedBodyHardMeshBounds
public import LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneHardLimit
public import LeanPool.FermiWindowDepletion.C181Broader.HardRoofConcavity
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
  obtain ⟨Amax, Apos, S, Spos, ap, small, geometry⟩ := fixedBody_hard_mesh_bounds A F hA hF cF f0
  refine ⟨S, Spos, ?_⟩
  intro s hs hS β hb hβ T hT
  obtain ⟨κ, N, bound, M, B, κpos, hM, bound_nonneg, ht, ct, it, Nr, Nd, rate,
    measurableB, pad, freq, coord⟩ := geometry s hs hS β hb hβ
  let E := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' (β • F)
  obtain ⟨K, g, act, kg, gi, gb, off, hdirection, hact, limit⟩ :=
    fixedCell_printed_hard_spatial_limit hd E ht ct (interior_subset it) A hA cA
      hs κpos hM Apos.le bound_nonneg ap (small s hs hS)
      Nr Nd rate B measurableB pad freq coord
  obtain ⟨_, nonempty, all⟩ := fixedCell_printed_physical_all_grade_floor hd E ct (interior_subset
    it) A hA cA
      hs κpos hM Apos.le ap (small s hs hS) Nr Nd rate B measurableB pad freq coord
  have other : IsFixedBodyHardTorusLimit A (β • F) s ((2 : ℝ) * (∫ x, g x) / s^(d + 1)) :=
    ⟨K, act, kg, hact, limit⟩
  exact ⟨nonempty, (fun n hn k hk => (all n hn k hk).1), _, g, gi, gb, off, hdirection,
    hardRoof_torus_limit_unique other hT⟩

end C181Broader
