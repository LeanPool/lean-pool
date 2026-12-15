/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.CWComplexProperties
public import LeanPool.TopologyByExample.Theorems.SingularHomologyMayerVietoris

/-!
# Foundational theorems for compact CW-complexes

This file proves four foundational algebraic-topological theorems for compact CW-complexes across
arbitrary universes `u`:

1. `TopologyByExample.CWComplexes.cw_compact_finitelyGeneratedHomology`:
   Every compact CW-complex has finitely generated integral singular homology in every degree and
   vanishing integral singular homology in sufficiently high degrees.
2. `TopologyByExample.CWComplexes.cw_compact_dimAtMostOne_torsionFreeHomology`:
   Every compact CW-complex of covering dimension at most `1` has torsion-free integral singular
   homology in every degree (`H_0` is torsion-free for every space, `H_1` is torsion-free by cell
   induction, and `H_n = 0` for `n ≥ 2`).
3. `TopologyByExample.CWComplexes.cw_compact_finitelyGeneratedFundamentalGroup`:
   Every compact CW-complex has finitely generated fundamental group at every basepoint (via
   cell-by-cell Seifert–van Kampen factorization using the Lebesgue number lemma).
4. `TopologyByExample.CWComplexes.cw_compact_contractible_admitsHSpaceStructure`:
   Every compact contractible CW-complex admits an H-space structure (via the homotopy extension
   property for a `0`-cell, yielding a pointed contraction).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology Metric
open Convexity
open scoped unitInterval HSpaces

namespace TopologyByExample.CWComplexes

universe u v

/-! ### Part 0: Cell-attachment geometry and cell-peeling infrastructure -/

section CellAttachment

/-- Data of a compact Hausdorff space `Y` obtained from a closed subspace `A` by attaching a single
`d`-cell via a continuous characteristic map `φ : closedBall 0 1 → Y` mapping the open unit ball
homeomorphically onto `Aᶜ` and the unit sphere into `A`. -/
structure CellAttach (Y : Type u) [TopologicalSpace Y] (A : Set Y) (d : ℕ) where
  /-- `A` is closed in `Y`. -/
  isClosed_A : IsClosed A
  /-- Characteristic map from the closed unit `d`-ball into `Y`. -/
  φ : C(Metric.closedBall (0 : Fin d → ℝ) 1, Y)
  /-- Homeomorphism from the open unit `d`-ball onto `Aᶜ`. -/
  eBall : Metric.ball (0 : Fin d → ℝ) 1 ≃ₜ (Aᶜ : Set Y)
  /-- `eBall` agrees with `φ` on the open ball. -/
  eBall_eq : ∀ v : Metric.ball (0 : Fin d → ℝ) 1,
    (eBall v).val = φ ⟨v.val, Metric.ball_subset_closedBall v.property⟩
  /-- The boundary sphere maps into `A`. -/
  sphere_subset : ∀ v : Metric.closedBall (0 : Fin d → ℝ) 1,
    v.val ∈ Metric.sphere (0 : Fin d → ℝ) 1 → φ v ∈ A

/-- Gluing continuity on a product `W × Y` (with `W` compact) for `CellAttach Y A d`:
a function `f : W × Y → Z` is continuous if its restriction to `W × A` and its pullback along
`id × φ` on `W × closedBall 0 1` are both continuous. -/
theorem continuous_prod_of_cellAttach {W : Type*} {Y : Type u} {Z : Type*}
    [TopologicalSpace W] [CompactSpace W] [T2Space W]
    [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z]
    {A : Set Y} {d : ℕ} (ca : CellAttach Y A d) {f : W × Y → Z}
    (hfA : Continuous fun p : W × A ↦ f (p.1, p.2.val))
    (hfB : Continuous fun p : W × Metric.closedBall (0 : Fin d → ℝ) 1 ↦ f (p.1, ca.φ p.2)) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro F hFc
  let inclA : W × A → W × Y := fun p ↦ (p.1, p.2.val)
  let inclB : W × Metric.closedBall (0 : Fin d → ℝ) 1 → W × Y := fun p ↦ (p.1, ca.φ p.2)
  have hEq : f ⁻¹' F =
      (inclA '' ((fun p : W × A ↦ f (p.1, p.2.val)) ⁻¹' F)) ∪
      (inclB '' ((fun p : W × Metric.closedBall (0 : Fin d → ℝ) 1 ↦ f (p.1, ca.φ p.2)) ⁻¹' F)) := by
    ext ⟨w, y⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, inclA, inclB]
    constructor
    · intro hfy
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨(w, ⟨y, hyA⟩), hfy, rfl⟩
      · right
        let v := ca.eBall.symm ⟨y, hyA⟩
        have hv : ca.φ ⟨v.val, Metric.ball_subset_closedBall v.property⟩ = y := by
          rw [← ca.eBall_eq v]
          exact congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨y, hyA⟩)
        exact ⟨(w, ⟨v.val, Metric.ball_subset_closedBall v.property⟩), by simpa [hv] using hfy,
          Prod.ext rfl hv⟩
    · rintro (⟨⟨w', a⟩, hfa, hEq'⟩ | ⟨⟨w', v⟩, hfv, hEq'⟩)
      · rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩; exact hfa
      · rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩; exact hfv
  rw [hEq]
  refine IsClosed.union ?_ ?_
  · have hclA : IsClosed ((fun p : W × A ↦ f (p.1, p.2.val)) ⁻¹' F) := hFc.preimage hfA
    have hmapA : IsClosedMap inclA :=
      (Topology.IsClosedEmbedding.id.prodMap ca.isClosed_A.isClosedEmbedding_subtypeVal).isClosedMap
    exact hmapA _ hclA
  · have hclB : IsClosed ((fun p : W × Metric.closedBall (0 : Fin d → ℝ) 1 ↦
        f (p.1, ca.φ p.2)) ⁻¹' F) := hFc.preimage hfB
    have hcontB : Continuous inclB := continuous_fst.prodMk (ca.φ.continuous.comp continuous_snd)
    exact (hclB.isCompact.image hcontB).isClosed

/-- The unit sphere in `Fin (k + 1) → ℝ` (max norm) is homeomorphic to the Euclidean `k`-sphere
`EuclSphere k`. -/
def piSphereHomeomorphEuclSphere (k : ℕ) :
    Metric.sphere (0 : Fin (k + 1) → ℝ) 1 ≃ₜ EuclSphere k := by
  have hpi_ne : ∀ v : Metric.sphere (0 : Fin (k + 1) → ℝ) 1,
      WithLp.toLp 2 v.val ≠ (0 : EuclideanSpace ℝ (Fin (k + 1))) := by
    intro v h0
    have hv0 : v.val = 0 := by
      ext i
      exact congrArg (fun w : EuclideanSpace ℝ (Fin (k + 1)) ↦ w i) h0
    have h1 : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    rw [hv0, norm_zero] at h1
    exact zero_ne_one h1
  have heucl_ne : ∀ w : EuclSphere k, (WithLp.ofLp w.val : Fin (k + 1) → ℝ) ≠ 0 := by
    intro w h0
    have hw0 : w.val = 0 := by
      ext i
      exact congrFun h0 i
    have h1 : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    rw [hw0, norm_zero] at h1
    exact zero_ne_one h1
  have hto_mem : ∀ v : Metric.sphere (0 : Fin (k + 1) → ℝ) 1,
      ‖WithLp.toLp 2 v.val‖⁻¹ • WithLp.toLp 2 v.val ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    intro v
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hpi_ne v))]
  have hinv_mem : ∀ w : EuclSphere k,
      ‖(WithLp.ofLp w.val : Fin (k + 1) → ℝ)‖⁻¹ • (WithLp.ofLp w.val : Fin (k + 1) → ℝ) ∈
        Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
    intro w
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (heucl_ne w))]
  refine
    { toFun := fun v ↦ ⟨‖WithLp.toLp 2 v.val‖⁻¹ • WithLp.toLp 2 v.val, hto_mem v⟩
      invFun := fun w ↦ ⟨‖(WithLp.ofLp w.val : Fin (k + 1) → ℝ)‖⁻¹ •
        (WithLp.ofLp w.val : Fin (k + 1) → ℝ), hinv_mem w⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        set c : ℝ := ‖WithLp.toLp 2 v.val‖⁻¹
        have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr (hpi_ne v))
        have hv1 : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
        have hof : (WithLp.ofLp (c • WithLp.toLp 2 v.val) : Fin (k + 1) → ℝ) = c • v.val := rfl
        change ‖(WithLp.ofLp (c • WithLp.toLp 2 v.val) : Fin (k + 1) → ℝ)‖⁻¹ •
          (WithLp.ofLp (c • WithLp.toLp 2 v.val) : Fin (k + 1) → ℝ) = v.val
        rw [hof, norm_smul, Real.norm_of_nonneg hc.le, hv1, mul_one, smul_smul,
          inv_mul_cancel₀ hc.ne', one_smul]
      right_inv := fun w ↦ by
        apply Subtype.ext
        set c : ℝ := ‖(WithLp.ofLp w.val : Fin (k + 1) → ℝ)‖⁻¹
        have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr (heucl_ne w))
        have hw1 : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
        have hto : WithLp.toLp 2 (c • (WithLp.ofLp w.val : Fin (k + 1) → ℝ)) = c • w.val := rfl
        change ‖WithLp.toLp 2 (c • (WithLp.ofLp w.val : Fin (k + 1) → ℝ))‖⁻¹ •
          WithLp.toLp 2 (c • (WithLp.ofLp w.val : Fin (k + 1) → ℝ)) = w.val
        rw [hto, norm_smul, Real.norm_of_nonneg hc.le, hw1, mul_one, smul_smul,
          inv_mul_cancel₀ hc.ne', one_smul]
      continuous_toFun := by
        have h1 : Continuous (fun v : Metric.sphere (0 : Fin (k + 1) → ℝ) 1 ↦
            WithLp.toLp 2 v.val) :=
          (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
        exact Continuous.subtype_mk
          ((h1.norm.inv₀ fun v ↦ norm_ne_zero_iff.mpr (hpi_ne v)).smul h1) _
      continuous_invFun := by
        have h1 : Continuous (fun w : EuclSphere k ↦ (WithLp.ofLp w.val : Fin (k + 1) → ℝ)) :=
          (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
        exact Continuous.subtype_mk
          ((h1.norm.inv₀ fun w ↦ norm_ne_zero_iff.mpr (heucl_ne w)).smul h1) _ }

/-- The punctured open unit ball `{v ∈ ball 0 1 | v ≠ 0}` in `Fin (k + 1) → ℝ` is homotopy
equivalent to the unit sphere `Metric.sphere (0 : Fin (k + 1) → ℝ) 1`. -/
def puncturedBallHomotopyEquivSphere (k : ℕ) :
    ContinuousMap.HomotopyEquiv
      {v : Metric.ball (0 : Fin (k + 1) → ℝ) 1 // v.val ≠ 0}
      (Metric.sphere (0 : Fin (k + 1) → ℝ) 1) := by
  let P := {v : Metric.ball (0 : Fin (k + 1) → ℝ) 1 // v.val ≠ 0}
  let S := Metric.sphere (0 : Fin (k + 1) → ℝ) 1
  have hto_mem : ∀ v : P, ‖v.val.val‖⁻¹ • v.val.val ∈ S := fun v ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)]
  have hinv_ball : ∀ w : S,
      ((1 / 2 : ℝ) • w.val) ∈ Metric.ball (0 : Fin (k + 1) → ℝ) 1 := fun w ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mem_sphere_zero_iff_norm.mp w.property]
    norm_num
  have hinv_ne : ∀ w : S, (1 / 2 : ℝ) • w.val ≠ 0 := fun w h ↦ by
    have hnorm := congrArg norm h
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp w.property,
      norm_zero] at hnorm
    norm_num at hnorm
  let toFun : C(P, S) :=
    ⟨fun v ↦ ⟨‖v.val.val‖⁻¹ • v.val.val, hto_mem v⟩,
      Continuous.subtype_mk
        (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
          fun v ↦ norm_ne_zero_iff.mpr v.property).smul
          (continuous_subtype_val.comp continuous_subtype_val)) _⟩
  let invFun : C(S, P) :=
    ⟨fun w ↦ ⟨⟨(1 / 2 : ℝ) • w.val, hinv_ball w⟩, hinv_ne w⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_subtype_val) _) _⟩
  have hright : toFun.comp invFun = ContinuousMap.id S := by
    ext w i
    have hw : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    change (‖(1 / 2 : ℝ) • w.val‖⁻¹ • ((1 / 2 : ℝ) • w.val)) i = w.val i
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hw, mul_one, smul_smul]
    norm_num
  -- Radial homotopy from `invFun ∘ toFun` to `id` inside `P`.
  let scale : unitInterval × P → ℝ :=
    fun p ↦ (1 - (p.1 : ℝ)) * (1 / 2) * ‖p.2.val.val‖⁻¹ + (p.1 : ℝ)
  have hscale_pos : ∀ p : unitInterval × P, 0 < scale p := by
    rintro ⟨⟨t, ht0, ht1⟩, v⟩
    have hv : 0 < ‖v.val.val‖ := norm_pos_iff.mpr v.property
    have h1 : 0 < ‖v.val.val‖⁻¹ := inv_pos.mpr hv
    dsimp only [scale]
    by_cases ht : t = 0
    · subst ht; positivity
    · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have : 0 ≤ (1 - t) * (1 / 2) * ‖v.val.val‖⁻¹ := by positivity
      linarith
  have hscale_ball : ∀ p : unitInterval × P,
      scale p • p.2.val.val ∈ Metric.ball (0 : Fin (k + 1) → ℝ) 1 := by
    rintro ⟨⟨t, ht0, ht1⟩, v⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hscale_pos _).le]
    have hv1 : ‖v.val.val‖ < 1 := mem_ball_zero_iff.mp v.val.property
    have hv0 : 0 < ‖v.val.val‖ := norm_pos_iff.mpr v.property
    have hcalc : scale (⟨t, ht0, ht1⟩, v) * ‖v.val.val‖ =
        (1 - t) * (1 / 2) + t * ‖v.val.val‖ := by
      dsimp only [scale]
      field_simp [hv0.ne']
    rw [hcalc]
    nlinarith
  have hscale_ne : ∀ p : unitInterval × P, scale p • p.2.val.val ≠ 0 := fun p h ↦ by
    rcases smul_eq_zero.mp h with h1 | h2
    · exact (hscale_pos p).ne' h1
    · exact p.2.property h2
  have hscale_cont : Continuous scale := by
    have ht : Continuous (fun p : unitInterval × P ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun p : unitInterval × P ↦ ‖p.2.val.val‖⁻¹) :=
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).norm).inv₀
        fun p ↦ norm_ne_zero_iff.mpr p.2.property
    exact (((continuous_const.sub ht).mul continuous_const).mul hv).add ht
  let HL : ContinuousMap.Homotopy (invFun.comp toFun) (ContinuousMap.id P) :=
    { toFun := fun p ↦ ⟨⟨scale p • p.2.val.val, hscale_ball p⟩, hscale_ne p⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        (hscale_cont.smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        _) _
      map_zero_left := fun v ↦ by
        apply Subtype.ext; apply Subtype.ext
        change scale (0, v) • v.val.val = (1 / 2 : ℝ) • (‖v.val.val‖⁻¹ • v.val.val)
        simp [scale, smul_smul]
      map_one_left := fun v ↦ by
        apply Subtype.ext; apply Subtype.ext
        change scale (1, v) • v.val.val = v.val.val
        simp [scale] }
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := ⟨HL⟩
      right_inv := by rw [hright] }

/-- Every open unit ball `Metric.ball (0 : Fin d → ℝ) 1` is contractible. -/
theorem ball_fin_contractibleSpace (d : ℕ) :
    ContractibleSpace (Metric.ball (0 : Fin d → ℝ) 1) := by
  let z : Metric.ball (0 : Fin d → ℝ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hmem : ∀ p : unitInterval × Metric.ball (0 : Fin d → ℝ) 1,
      (p.1 : ℝ) • p.2.val ∈ Metric.ball (0 : Fin d → ℝ) 1 := by
    rintro ⟨⟨t, ht0, ht1⟩, v⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0]
    have hv : ‖v.val‖ < 1 := mem_ball_zero_iff.mp v.property
    nlinarith [norm_nonneg v.val]
  refine ⟨⟨{
    toFun := ContinuousMap.const _ ()
    invFun := ContinuousMap.const _ z
    left_inv := ⟨{
      toFun := fun p ↦ ⟨(p.1 : ℝ) • p.2.val, hmem p⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd)) _
      map_zero_left := fun v ↦ by apply Subtype.ext; simp [z]
      map_one_left := fun v ↦ by apply Subtype.ext; simp }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

/-- In a cell attachment `ca : CellAttach Y A d`, the open cell `Aᶜ` is contractible. -/
theorem CellAttach.openCell_contractible {Y : Type u} [TopologicalSpace Y] {A : Set Y} {d : ℕ}
    (ca : CellAttach Y A d) : ContractibleSpace (Aᶜ : Set Y) := by
  have : ContractibleSpace (Metric.ball (0 : Fin d → ℝ) 1) := ball_fin_contractibleSpace d
  exact ca.eBall.symm.contractibleSpace

/-- The center point of the attached `d`-cell in `Y`. -/
def CellAttach.center {Y : Type u} [TopologicalSpace Y] {A : Set Y} {d : ℕ}
    (ca : CellAttach Y A d) : Y :=
  ca.φ ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The center of the attached cell lies in `Aᶜ`. -/
theorem CellAttach.center_mem_compl {Y : Type u} [TopologicalSpace Y] {A : Set Y} {d : ℕ}
    (ca : CellAttach Y A d) : ca.center ∈ Aᶜ := by
  have h := ca.eBall_eq ⟨0, Metric.mem_ball_self zero_lt_one⟩
  dsimp only [CellAttach.center]
  rw [← h]
  exact (ca.eBall ⟨0, Metric.mem_ball_self zero_lt_one⟩).property

/-- A point `v ∈ closedBall 0 1` maps to `ca.center` iff `v = 0`. -/
theorem CellAttach.φ_eq_center_iff {Y : Type u} [TopologicalSpace Y] {A : Set Y} {d : ℕ}
    (ca : CellAttach Y A d) (v : Metric.closedBall (0 : Fin d → ℝ) 1) :
    ca.φ v = ca.center ↔ v.val = 0 := by
  constructor
  · intro h
    by_cases hv : v.val ∈ Metric.ball (0 : Fin d → ℝ) 1
    · have h1 : ca.eBall ⟨v.val, hv⟩ = ca.eBall ⟨0, Metric.mem_ball_self zero_lt_one⟩ := by
        apply Subtype.ext
        rw [ca.eBall_eq, ca.eBall_eq]
        exact h
      exact congrArg Subtype.val (ca.eBall.injective h1)
    · have hvs : v.val ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have hle : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
        have hge : 1 ≤ ‖v.val‖ := by
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hv; exact hv
        exact le_antisymm hle hge
      exact False.elim (ca.center_mem_compl (h ▸ ca.sphere_subset v hvs))
  · intro h
    have : v = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := Subtype.ext h
    rw [this]; rfl

/-- When `d = 0`, `Aᶜ` is the singleton `{ca.center}`, hence clopen in a `T2` space. -/
theorem CellAttach.compl_eq_singleton_zero {Y : Type u} [TopologicalSpace Y] {A : Set Y}
    (ca : CellAttach Y A 0) : Aᶜ = {ca.center} := by
  ext y
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hy
    let v := ca.eBall.symm ⟨y, hy⟩
    have hv0 : v.val = 0 := Subsingleton.elim v.val 0
    have h1 := ca.eBall_eq v
    have h2 : (ca.eBall v).val = y := congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨y, hy⟩)
    rw [h2] at h1
    rw [h1]
    exact (ca.φ_eq_center_iff ⟨v.val, Metric.ball_subset_closedBall v.property⟩).mpr hv0
  · rintro rfl
    exact ca.center_mem_compl

/-- In a `CellAttach Y A d` with `d = k + 1`, the intersection `({ca.center}ᶜ ∩ Aᶜ)` is
homeomorphic to the punctured open ball `{v ∈ ball 0 1 | v ≠ 0}`. -/
def CellAttach.interHomeomorphPuncturedBall {Y : Type u} [TopologicalSpace Y] {A : Set Y} {k : ℕ}
    (ca : CellAttach Y A (k + 1)) :
    (({ca.center}ᶜ ∩ Aᶜ : Set Y) : Type u) ≃ₜ
      {v : Metric.ball (0 : Fin (k + 1) → ℝ) 1 // v.val ≠ 0} where
  toFun y := ⟨ca.eBall.symm ⟨y.val, y.property.2⟩, fun h0 ↦ by
    have h1 := ca.eBall_eq (ca.eBall.symm ⟨y.val, y.property.2⟩)
    have h2 : (ca.eBall (ca.eBall.symm ⟨y.val, y.property.2⟩)).val = y.val :=
      congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨y.val, y.property.2⟩)
    rw [h2] at h1
    have hc : y.val = ca.center :=
      h1.trans ((ca.φ_eq_center_iff _).mpr h0)
    exact y.property.1 hc⟩
  invFun v := ⟨(ca.eBall v.val).val, fun hc ↦ by
    have h1 := ca.eBall_eq v.val
    rw [hc] at h1
    exact v.property ((ca.φ_eq_center_iff _).mp h1.symm), (ca.eBall v.val).property⟩
  left_inv y := by
    apply Subtype.ext
    change (ca.eBall (ca.eBall.symm ⟨y.val, y.property.2⟩)).val = y.val
    exact congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨y.val, y.property.2⟩)
  right_inv v := by
    apply Subtype.ext
    exact ca.eBall.symm_apply_apply v.val
  continuous_toFun := Continuous.subtype_mk
    (ca.eBall.symm.continuous.comp (continuous_subtype_val.subtype_mk fun y ↦ y.property.2)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (ca.eBall.continuous.comp continuous_subtype_val)) _

/-- Radial push on nonzero vectors in `closedBall (0 : Fin (k + 1) → ℝ) 1` towards the sphere. -/
def radialPush {k : ℕ} (p : unitInterval × (Fin (k + 1) → ℝ)) : Fin (k + 1) → ℝ :=
  ((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖p.2‖) • p.2

/-- Norm of `radialPush (t, v)` is `(1 - t) * ‖v‖ + t`. -/
theorem radialPush_norm {k : ℕ} (t : unitInterval) {v : Fin (k + 1) → ℝ} (hv : v ≠ 0) :
    ‖radialPush (t, v)‖ = (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) := by
  rcases t with ⟨t, ht0, ht1⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsc : 0 ≤ (1 - t) + t / ‖v‖ := by positivity
  change ‖((1 - t) + t / ‖v‖) • v‖ = (1 - t) * ‖v‖ + t
  rw [norm_smul, Real.norm_of_nonneg hsc]
  field_simp [hpos.ne']

/-- `radialPush` preserves `closedBall (0 : Fin (k + 1) → ℝ) 1`. -/
theorem radialPush_mem {k : ℕ} (t : unitInterval) {v : Fin (k + 1) → ℝ}
    (hv : v ∈ Metric.closedBall (0 : Fin (k + 1) → ℝ) 1) (hne : v ≠ 0) :
    radialPush (t, v) ∈ Metric.closedBall (0 : Fin (k + 1) → ℝ) 1 := by
  rcases t with ⟨t, ht0, ht1⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
  rw [radialPush_norm ⟨t, ht0, ht1⟩ hne]
  nlinarith

/-- `radialPush` sends nonzero vectors to nonzero vectors. -/
theorem radialPush_ne {k : ℕ} (t : unitInterval) {v : Fin (k + 1) → ℝ} (hne : v ≠ 0) :
    radialPush (t, v) ≠ 0 := by
  rcases t with ⟨t, ht0, ht1⟩
  intro h0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  have hnorm := radialPush_norm ⟨t, ht0, ht1⟩ hne
  rw [h0, norm_zero] at hnorm
  by_cases ht : t = 0
  · subst ht; linarith
  · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith

/-- At `t = 1`, `radialPush` lands on the unit sphere. -/
theorem radialPush_one_sphere {k : ℕ} {v : Fin (k + 1) → ℝ} (hne : v ≠ 0) :
    radialPush (1, v) ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, radialPush_norm 1 hne]
  simp

/-- `radialPush` fixes points of the unit sphere. -/
theorem radialPush_sphere_fix {k : ℕ} (t : unitInterval) {v : Fin (k + 1) → ℝ}
    (hv : v ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1) : radialPush (t, v) = v := by
  rcases t with ⟨t, ht0, ht1⟩
  have h1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  change ((1 - t) + t / ‖v‖) • v = v
  rw [h1, div_one, sub_add_cancel, one_smul]

/-- At `t = 0`, `radialPush` is the identity. -/
theorem radialPush_zero {k : ℕ} (v : Fin (k + 1) → ℝ) : radialPush (0, v) = v := by
  change ((1 - (0 : ℝ)) + (0 : ℝ) / ‖v‖) • v = v
  simp

/-- A point of `({ca.center}ᶜ \ A)` corresponds to a nonzero vector in the open ball. -/
theorem CellAttach.eBall_symm_ne_zero {Y : Type u} [TopologicalSpace Y] {A : Set Y}
    {k : ℕ} (ca : CellAttach Y A (k + 1)) (u : ({ca.center}ᶜ : Set Y)) (hA : u.val ∉ A) :
    (ca.eBall.symm ⟨u.val, hA⟩).val ≠ 0 := fun h0 ↦ by
  have h1 := ca.eBall_eq (ca.eBall.symm ⟨u.val, hA⟩)
  have h2 : (ca.eBall (ca.eBall.symm ⟨u.val, hA⟩)).val = u.val :=
    congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨u.val, hA⟩)
  rw [h2] at h1
  exact u.property (h1.trans ((ca.φ_eq_center_iff _).mpr h0))

open Classical in
/-- Underlying map of the strong deformation retraction of `U = {ca.center}ᶜ` onto `A`. -/
def CellAttach.puncturedDeformationFun {Y : Type u} [TopologicalSpace Y] {A : Set Y}
    {k : ℕ} (ca : CellAttach Y A (k + 1)) (p : unitInterval × ({ca.center}ᶜ : Set Y)) : Y :=
  if hA : p.2.val ∈ A then p.2.val
  else
    let v := ca.eBall.symm ⟨p.2.val, hA⟩
    ca.φ ⟨radialPush (p.1, v.val),
      radialPush_mem p.1 (Metric.ball_subset_closedBall v.property)
        (ca.eBall_symm_ne_zero p.2 hA)⟩

/-- Agreement of `ca.puncturedDeformationFun` with `ca.φ ∘ radialPush` on nonzero ball points. -/
theorem CellAttach.puncturedDeformationFun_φ {Y : Type u} [TopologicalSpace Y] {A : Set Y}
    {k : ℕ} (ca : CellAttach Y A (k + 1)) (t : unitInterval)
    (v : Metric.closedBall (0 : Fin (k + 1) → ℝ) 1) (hv : v.val ≠ 0) :
    ca.puncturedDeformationFun (t, ⟨ca.φ v, fun hc ↦ hv ((ca.φ_eq_center_iff v).mp hc)⟩) =
      ca.φ ⟨radialPush (t, v.val), radialPush_mem t v.property hv⟩ := by
  classical
  dsimp only [CellAttach.puncturedDeformationFun]
  split_ifs with hA
  · have hvs : v.val ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hle : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
      have hnotball : ¬ ‖v.val‖ < 1 := fun hlt ↦ by
        have hvball : v.val ∈ Metric.ball (0 : Fin (k + 1) → ℝ) 1 :=
          mem_ball_zero_iff.mpr hlt
        have h1 := ca.eBall_eq ⟨v.val, hvball⟩
        exact (ca.eBall ⟨v.val, hvball⟩).property (h1.symm ▸ hA)
      exact le_antisymm hle (not_lt.mp hnotball)
    congr 1
    apply Subtype.ext
    exact (radialPush_sphere_fix t hvs).symm
  · have hvball : v.val ∈ Metric.ball (0 : Fin (k + 1) → ℝ) 1 := by
      by_contra hnot
      have hvs : v.val ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have hle : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
        exact le_antisymm hle hnot
      exact hA (ca.sphere_subset v hvs)
    have heq : ca.eBall.symm ⟨ca.φ v, hA⟩ = ⟨v.val, hvball⟩ := by
      apply ca.eBall.injective
      rw [ca.eBall.apply_symm_apply]
      apply Subtype.ext
      exact (ca.eBall_eq ⟨v.val, hvball⟩).symm
    congr 1
    apply Subtype.ext
    simp only [heq]

/-- Continuity of `ca.puncturedDeformationFun` on `I × U₂` (outside the closed ball of radius
`1 / 2` in the attached cell), proved via a closed quotient cover by `I × A` and `I × Ann`. -/
theorem CellAttach.puncturedDeformationFun_continuousOn_outer {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] {A : Set Y} {k : ℕ} (ca : CellAttach Y A (k + 1)) :
    let U : Set Y := {ca.center}ᶜ
    let B_half : Set Y :=
      (fun v : Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 2) ↦
        ca.φ ⟨v.val, Metric.closedBall_subset_closedBall (by norm_num) v.property⟩) '' Set.univ
    ContinuousOn ca.puncturedDeformationFun (Set.univ ×ˢ {u : (U : Set Y) | u.val ∈ B_halfᶜ}) := by
  classical
  let U : Set Y := {ca.center}ᶜ
  let B_half : Set Y :=
    (fun v : Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 2) ↦
      ca.φ ⟨v.val, Metric.closedBall_subset_closedBall (by norm_num) v.property⟩) '' Set.univ
  let U₂ : Set (U : Set Y) := {u | u.val ∈ B_halfᶜ}
  let O_half : Set Y := Subtype.val '' (ca.eBall '' {v | ‖v.val‖ < (1 / 2 : ℝ)})
  have hO_open : IsOpen O_half := by
    have h1 : IsOpen ({v : Metric.ball (0 : Fin (k + 1) → ℝ) 1 | ‖v.val‖ < (1 / 2 : ℝ)}) :=
      isOpen_lt continuous_subtype_val.norm continuous_const
    exact ca.isClosed_A.isOpen_compl.isOpenMap_subtype_val _ (ca.eBall.isOpenMap _ h1)
  let K : Set Y := O_halfᶜ
  have hK_sub_U : K ⊆ U := fun y hyK hc ↦ hyK <| by
    have h0 : (⟨0, Metric.mem_ball_self zero_lt_one⟩ : Metric.ball (0 : Fin (k + 1) → ℝ) 1) ∈
        {v : Metric.ball (0 : Fin (k + 1) → ℝ) 1 | ‖v.val‖ < (1 / 2 : ℝ)} := by simp
    refine ⟨ca.eBall ⟨0, Metric.mem_ball_self zero_lt_one⟩, ⟨_, h0, rfl⟩, ?_⟩
    exact (ca.eBall_eq ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans hc.symm
  have hU₂_sub_K : ∀ u : (U : Set Y), u ∈ U₂ → u.val ∈ K := fun u hu hO ↦ by
    rcases hO with ⟨y, ⟨v, hv, rfl⟩, hyu⟩
    apply hu
    refine ⟨⟨v.val, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt hv⟩, trivial, ?_⟩
    exact (ca.eBall_eq v).symm.trans hyu
  let H_K : unitInterval × ↥K → Y :=
    fun p ↦ ca.puncturedDeformationFun (p.1, ⟨p.2.val, hK_sub_U p.2.property⟩)
  have hH_K_cont : Continuous H_K := by
    rw [continuous_iff_isClosed]
    intro F hFc
    let Ann := {v : Metric.closedBall (0 : Fin (k + 1) → ℝ) 1 // (1 / 2 : ℝ) ≤ ‖v.val‖}
    have hAnn_compact : CompactSpace Ann := by
      have hcl : IsClosed {v : Metric.closedBall (0 : Fin (k + 1) → ℝ) 1 |
          (1 / 2 : ℝ) ≤ ‖v.val‖} :=
        isClosed_le continuous_const continuous_subtype_val.norm
      exact isCompact_iff_compactSpace.mp hcl.isCompact
    have hA_sub_K : A ⊆ K := fun a ha hO ↦ by
      rcases hO with ⟨y, _, rfl⟩
      exact y.property ha
    let inclA : unitInterval × A → unitInterval × ↥K :=
      fun p ↦ (p.1, ⟨p.2.val, hA_sub_K p.2.property⟩)
    have hAnn_mem_K : ∀ v : Ann, ca.φ v.val ∈ K := fun v hO ↦ by
      rcases hO with ⟨y, ⟨w, hw, rfl⟩, hEq⟩
      have hw_eq : ca.φ ⟨w.val, Metric.ball_subset_closedBall w.property⟩ = ca.φ v.val := by
        rw [← ca.eBall_eq w, hEq]
      by_cases hvball : v.val.val ∈ Metric.ball (0 : Fin (k + 1) → ℝ) 1
      · have h1 : ca.eBall w = ca.eBall ⟨v.val.val, hvball⟩ := by
          apply Subtype.ext
          rw [ca.eBall_eq, ca.eBall_eq]
          exact hw_eq
        have h2 : w.val = v.val.val := congrArg Subtype.val (ca.eBall.injective h1)
        have : (1 / 2 : ℝ) ≤ ‖w.val‖ := h2 ▸ v.property
        linarith [show ‖w.val‖ < 1 / 2 from hw]
      · have hvs : v.val.val ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          have hle : ‖v.val.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.val.property
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hvball
          exact le_antisymm hle hvball
        exact (ca.eBall w).property (hEq.symm ▸ ca.sphere_subset v.val hvs)
    let inclB : unitInterval × Ann → unitInterval × ↥K :=
      fun p ↦ (p.1, ⟨ca.φ p.2.val, hAnn_mem_K p.2⟩)
    have hEq : H_K ⁻¹' F =
        (inclA '' ((H_K ∘ inclA) ⁻¹' F)) ∪ (inclB '' ((H_K ∘ inclB) ⁻¹' F)) := by
      ext ⟨t, y⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Function.comp_apply, inclA, inclB]
      constructor
      · intro hFy
        by_cases hyA : y.val ∈ A
        · exact Or.inl ⟨(t, ⟨y.val, hyA⟩), hFy, rfl⟩
        · right
          let v := ca.eBall.symm ⟨y.val, hyA⟩
          have hv_ge : (1 / 2 : ℝ) ≤ ‖v.val‖ := by
            by_contra hlt
            push Not at hlt
            apply y.property
            refine ⟨ca.eBall v, ⟨v, hlt, rfl⟩,
              congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨y.val, hyA⟩)⟩
          have hv_eq : ca.φ ⟨v.val, Metric.ball_subset_closedBall v.property⟩ = y.val := by
            rw [← ca.eBall_eq v]
            exact congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨y.val, hyA⟩)
          refine ⟨(t, ⟨⟨v.val, Metric.ball_subset_closedBall v.property⟩, hv_ge⟩), ?_, ?_⟩
          · convert hFy using 2; exact Prod.ext rfl (Subtype.ext hv_eq)
          · exact Prod.ext rfl (Subtype.ext hv_eq)
      · rintro (⟨⟨t', a⟩, hFa, hEq'⟩ | ⟨⟨t', v⟩, hFv, hEq'⟩)
        · rcases Prod.mk.inj hEq' with ⟨rfl, hy⟩; rw [← hy]; exact hFa
        · rcases Prod.mk.inj hEq' with ⟨rfl, hy⟩; rw [← hy]; exact hFv
    rw [hEq]
    refine IsClosed.union ?_ ?_
    · have hA_cont : Continuous (H_K ∘ inclA) := by
        have heqA : H_K ∘ inclA = fun p : unitInterval × A ↦ p.2.val := by
          ext ⟨t, a⟩; simp [H_K, inclA, CellAttach.puncturedDeformationFun, a.property]
        rw [heqA]
        exact continuous_subtype_val.comp continuous_snd
      have hclA : IsClosed ((H_K ∘ inclA) ⁻¹' F) := hFc.preimage hA_cont
      have hinclA_emb : Topology.IsClosedEmbedding inclA := by
        have hA_in_K : IsClosed ((Subtype.val : ↥K → Y) ⁻¹' A) :=
          ca.isClosed_A.preimage continuous_subtype_val
        have hEmb : Topology.IsClosedEmbedding (fun a : A ↦
            (⟨a.val, hA_sub_K a.property⟩ : ↥K)) := by
          have hInd : Topology.IsInducing (fun a : A ↦
              (⟨a.val, hA_sub_K a.property⟩ : ↥K)) :=
            ⟨by
              change induced (Subtype.val : A → Y) _ =
                induced (fun a : A ↦ (⟨a.val, hA_sub_K a.property⟩ : ↥K))
                  (induced (Subtype.val : ↥K → Y) _)
              rw [induced_compose]; rfl⟩
          have hInj : Function.Injective (fun a : A ↦
              (⟨a.val, hA_sub_K a.property⟩ : ↥K)) :=
            fun a b h ↦ Subtype.ext (congrArg (fun x : ↥K ↦ x.val) h)
          refine ⟨⟨hInd, hInj⟩, ?_⟩
          have hrange : Set.range (fun a : A ↦ (⟨a.val, hA_sub_K a.property⟩ : ↥K)) =
              (Subtype.val : ↥K → Y) ⁻¹' A := by
            ext ⟨y, hyK⟩
            simp only [Set.mem_range, Set.mem_preimage]
            exact ⟨fun ⟨a, ha⟩ ↦ by
                have hval : a.val = y := congrArg (fun x : ↥K ↦ x.val) ha
                exact hval ▸ a.property,
              fun hyA ↦ ⟨⟨y, hyA⟩, rfl⟩⟩
          rw [hrange]
          exact hA_in_K
        exact Topology.IsClosedEmbedding.id.prodMap hEmb
      exact hinclA_emb.isClosedMap _ hclA
    · have hB_cont : Continuous (H_K ∘ inclB) := by
        have hne : ∀ v : Ann, v.val.val ≠ 0 := fun v h0 ↦ by
          have := v.property; rw [h0, norm_zero] at this; linarith
        have heqB : H_K ∘ inclB = fun p : unitInterval × Ann ↦
            ca.φ ⟨radialPush (p.1, p.2.val.val),
              radialPush_mem p.1 p.2.val.property (hne p.2)⟩ := by
          ext ⟨t, v⟩
          exact ca.puncturedDeformationFun_φ t v.val (hne v)
        rw [heqB]
        have ht_c : Continuous (fun p : unitInterval × Ann ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hv_c : Continuous (fun p : unitInterval × Ann ↦ p.2.val.val) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
        have hρ_c : Continuous (fun p : unitInterval × Ann ↦ radialPush (p.1, p.2.val.val)) :=
          ((continuous_const.sub ht_c).add
            (ht_c.div hv_c.norm fun p ↦ norm_ne_zero_iff.mpr (hne p.2))).smul hv_c
        exact ca.φ.continuous.comp (hρ_c.subtype_mk _)
      have hclB : IsClosed ((H_K ∘ inclB) ⁻¹' F) := hFc.preimage hB_cont
      have hinclB_cont : Continuous inclB :=
        continuous_fst.prodMk
          ((ca.φ.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
      exact (hclB.isCompact.image hinclB_cont).isClosed
  rw [continuousOn_iff_continuous_domRestrict]
  let ι : (Set.univ ×ˢ U₂ : Set (unitInterval × (U : Set Y))) → unitInterval × ↥K :=
    fun p ↦ (p.val.1, ⟨p.val.2.val, hU₂_sub_K p.val.2 p.property.2⟩)
  have heq : (Set.univ ×ˢ U₂).domRestrict ca.puncturedDeformationFun = H_K ∘ ι := by
    ext ⟨⟨t, u⟩, _, hu⟩; rfl
  rw [heq]
  exact hH_K_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))

/-- Strong deformation retraction of `U = {ca.center}ᶜ` onto `A` inside a compact Hausdorff
cell attachment `ca : CellAttach Y A (k + 1)`.
Returns a continuous homotopy `H : C(I × U, U)` with `H(0, u) = u`, `H(1, u) ∈ A`, and
`H(t, a) = a` for all `a ∈ A`. -/
def CellAttach.puncturedStrongDeformationRetract {Y : Type u} [TopologicalSpace Y]
    [T2Space Y] {A : Set Y} {k : ℕ} (ca : CellAttach Y A (k + 1)) :
    { H : C(unitInterval × ({ca.center}ᶜ : Set Y), ({ca.center}ᶜ : Set Y)) //
      (∀ u, H (0, u) = u) ∧
      (∀ u, (H (1, u)).val ∈ A) ∧
      (∀ (t : unitInterval) (u : ({ca.center}ᶜ : Set Y)), u.val ∈ A → H (t, u) = u) } := by
  classical
  let U : Set Y := {ca.center}ᶜ
  let Hfun := ca.puncturedDeformationFun
  have hHfun_ne : ∀ p : unitInterval × (U : Set Y), Hfun p ∈ U := by
    intro p
    dsimp only [Hfun, CellAttach.puncturedDeformationFun]
    split_ifs with hA
    · exact p.2.property
    · intro hc
      have h0 := (ca.φ_eq_center_iff _).mp hc
      exact radialPush_ne p.1 (ca.eBall_symm_ne_zero p.2 hA) h0
  have hHfun_cont : Continuous Hfun := by
    let U₁ : Set (U : Set Y) := {u | u.val ∈ Aᶜ}
    let B_half : Set Y :=
      (fun v : Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 2) ↦
        ca.φ ⟨v.val, Metric.closedBall_subset_closedBall (by norm_num) v.property⟩) '' Set.univ
    have hB_half_closed : IsClosed B_half := by
      have hcmp : IsCompact (Set.univ : Set (Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 2))) :=
        isCompact_univ
      have hcont : Continuous (fun v : Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 2) ↦
          ca.φ ⟨v.val, Metric.closedBall_subset_closedBall (by norm_num) v.property⟩) :=
        ca.φ.continuous.comp (continuous_subtype_val.subtype_mk _)
      exact (hcmp.image hcont).isClosed
    let U₂ : Set (U : Set Y) := {u | u.val ∈ B_halfᶜ}
    have hU₁_open : IsOpen U₁ := ca.isClosed_A.isOpen_compl.preimage continuous_subtype_val
    have hU₂_open : IsOpen U₂ := hB_half_closed.isOpen_compl.preimage continuous_subtype_val
    have hUcov : U₁ ∪ U₂ = Set.univ := by
      ext u
      simp only [Set.mem_union, U₁, U₂, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_univ,
        iff_true]
      by_cases hB : u.val ∈ B_half
      · left
        rcases hB with ⟨v, -, hvEq⟩
        have hvball : v.val ∈ Metric.ball (0 : Fin (k + 1) → ℝ) 1 := by
          rw [Metric.mem_ball, dist_zero_right]
          have hv : ‖v.val‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp v.property
          linarith
        have h1 := ca.eBall_eq ⟨v.val, hvball⟩
        dsimp only at hvEq
        rw [← hvEq, ← h1]
        exact (ca.eBall ⟨v.val, hvball⟩).property
      · exact Or.inr hB
    have hcont₁ : ContinuousOn Hfun (Set.univ ×ˢ U₁) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g₁ : (Set.univ ×ˢ U₁ : Set (unitInterval × (U : Set Y))) → Y := fun p ↦
        let v := ca.eBall.symm ⟨p.val.2.val, p.property.2⟩
        ca.φ ⟨radialPush (p.val.1, v.val),
          radialPush_mem p.val.1 (Metric.ball_subset_closedBall v.property)
            (ca.eBall_symm_ne_zero p.val.2 p.property.2)⟩
      have heq : (Set.univ ×ˢ U₁).domRestrict Hfun = g₁ := by
        ext ⟨⟨t, u⟩, _, hu⟩
        dsimp only [Set.domRestrict_apply, Hfun, CellAttach.puncturedDeformationFun, g₁]
        split_ifs with hA
        · exact False.elim (hu hA)
        · rfl
      rw [heq]
      have hv_cont : Continuous (fun p : (Set.univ ×ˢ U₁ : Set (unitInterval × (U : Set Y))) ↦
          (ca.eBall.symm ⟨p.val.2.val, p.property.2⟩).val) :=
        continuous_subtype_val.comp (ca.eBall.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
      have hv_ne : ∀ p : (Set.univ ×ˢ U₁ : Set (unitInterval × (U : Set Y))),
          (ca.eBall.symm ⟨p.val.2.val, p.property.2⟩).val ≠ 0 :=
        fun p ↦ ca.eBall_symm_ne_zero p.val.2 p.property.2
      have ht_cont : Continuous (fun p : (Set.univ ×ˢ U₁ : Set (unitInterval × (U : Set Y))) ↦
          (p.val.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hρ_cont : Continuous (fun p : (Set.univ ×ˢ U₁ : Set (unitInterval × (U : Set Y))) ↦
          radialPush (p.val.1, (ca.eBall.symm ⟨p.val.2.val, p.property.2⟩).val)) :=
        ((continuous_const.sub ht_cont).add
          (ht_cont.div hv_cont.norm fun p ↦ norm_ne_zero_iff.mpr (hv_ne p))).smul hv_cont
      exact ca.φ.continuous.comp (hρ_cont.subtype_mk _)
    have hcont₂ : ContinuousOn Hfun (Set.univ ×ˢ U₂) :=
      ca.puncturedDeformationFun_continuousOn_outer
    rw [← continuousOn_univ]
    have hcov : (Set.univ : Set (unitInterval × (U : Set Y))) =
        (Set.univ ×ˢ U₁) ∪ (Set.univ ×ˢ U₂) := by
      rw [← Set.prod_union, hUcov, Set.univ_prod_univ]
    rw [hcov]
    exact hcont₁.union_of_isOpen hcont₂ (isOpen_univ.prod hU₁_open) (isOpen_univ.prod hU₂_open)
  refine ⟨⟨fun p ↦ ⟨Hfun p, hHfun_ne p⟩, hHfun_cont.subtype_mk hHfun_ne⟩, ?_, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    change ca.puncturedDeformationFun (0, u) = u.val
    unfold CellAttach.puncturedDeformationFun
    split_ifs with hA
    · rfl
    · dsimp only
      have hsub : (⟨radialPush (0, (ca.eBall.symm ⟨u.val, hA⟩).val),
          radialPush_mem 0 (Metric.ball_subset_closedBall (ca.eBall.symm ⟨u.val, hA⟩).property)
            (ca.eBall_symm_ne_zero u hA)⟩ : Metric.closedBall (0 : Fin (k + 1) → ℝ) 1) =
          ⟨(ca.eBall.symm ⟨u.val, hA⟩).val,
            Metric.ball_subset_closedBall (ca.eBall.symm ⟨u.val, hA⟩).property⟩ :=
        Subtype.ext (radialPush_zero _)
      rw [hsub, ← ca.eBall_eq]
      exact congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨u.val, hA⟩)
  · intro u
    change ca.puncturedDeformationFun (1, u) ∈ A
    unfold CellAttach.puncturedDeformationFun
    split_ifs with hA
    · exact hA
    · exact ca.sphere_subset _ (radialPush_one_sphere (ca.eBall_symm_ne_zero u hA))
  · intro t u huA
    apply Subtype.ext
    simp [Hfun, CellAttach.puncturedDeformationFun, huA]

/-- In a compact Hausdorff cell attachment `ca : CellAttach Y A (k + 1)`, the open set
`U = {ca.center}ᶜ` is homotopy equivalent to `A`. -/
def CellAttach.puncturedHomotopyEquiv {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} {k : ℕ} (ca : CellAttach Y A (k + 1)) :
    ContinuousMap.HomotopyEquiv (({ca.center}ᶜ : Set Y) : Type u) A :=
  let ⟨H, h0, h1, hfix⟩ := ca.puncturedStrongDeformationRetract
  let toFun : C(({ca.center}ᶜ : Set Y), A) :=
    ⟨fun u ↦ ⟨(H (1, u)).val, h1 u⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk h1⟩
  let invFun : C(A, ({ca.center}ᶜ : Set Y)) :=
    ⟨fun a ↦ ⟨a.val, fun hc ↦ ca.center_mem_compl (hc ▸ a.property)⟩,
      continuous_subtype_val.subtype_mk _⟩
  { toFun := toFun
    invFun := invFun
    left_inv := ⟨{
      toFun := fun p ↦ H (unitInterval.symm p.1, p.2)
      continuous_toFun := H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun u ↦ by
        apply Subtype.ext
        simp [toFun, invFun]
      map_one_left := fun u ↦ by
        simpa using h0 u }⟩
    right_inv := by
      have hcomp : toFun.comp invFun = ContinuousMap.id A := by
        ext a
        have := congrArg Subtype.val (hfix 1 (invFun a) a.property)
        exact this
      rw [hcomp] }

/-- Cell-peeling step for a chosen maximal-dimension cell `c₀ ∈ S` of a finite closed subcomplex
`US = ⋃ c ∈ S, cwOpenCell c.1 c.2` of a Hausdorff CW-complex: proves
`US' = ⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2` is closed and packages `US` as a `CellAttach` over
`US'`. -/
theorem cw_peel_cell {X : Type u} [TopologicalSpace X] [T2Space X]
    [hCW : Topology.CWComplex (Set.univ : Set X)] [DecidableEq (Σ n, hCW.cell n)]
    (S : Finset (Σ n, hCW.cell n)) (hSclosed : IsClosed (⋃ c ∈ S, cwOpenCell c.1 c.2))
    (c₀ : Σ n, hCW.cell n) (hc₀S : c₀ ∈ S) (hc₀max : ∀ c ∈ S, c.1 ≤ c₀.1) :
    IsClosed (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2) ∧
    Nonempty (CellAttach (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X)
      ((Subtype.val : ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) → X) ⁻¹'
        (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2)) c₀.1) := by
  classical
  let S' := S.erase c₀
  let US : Set X := ⋃ c ∈ S, cwOpenCell c.1 c.2
  let US' : Set X := ⋃ c ∈ S', cwOpenCell c.1 c.2
  have hcl_sub : ∀ c ∈ S', cwClosedCell c.1 c.2 ⊆ US' := by
    intro c hcS'
    have hcS : c ∈ S := Finset.mem_of_mem_erase hcS'
    have hc_sub_US : cwClosedCell c.1 c.2 ⊆ US := by
      dsimp only [cwClosedCell]
      rw [← Topology.RelCWComplex.closure_openCell_eq_closedCell]
      exact hSclosed.closure_subset_iff.mpr fun x hx ↦ Set.mem_biUnion hcS hx
    have hdisj : Disjoint (cwClosedCell c.1 c.2) (cwOpenCell c₀.1 c₀.2) := by
      dsimp only [cwClosedCell, cwOpenCell]
      rw [← Topology.RelCWComplex.cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
      refine ⟨?_, hCW.pairwiseDisjoint' (Set.mem_univ c) (Set.mem_univ c₀)
        (Finset.ne_of_mem_erase hcS')⟩
      rw [Set.disjoint_left]
      intro x hxfr hxop
      obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell
        (C := (Set.univ : Set X)) c.1 c.2
      have hm := hJ hxfr
      simp only [Set.mem_iUnion, exists_prop] at hm
      obtain ⟨m, hmc, j, _, hxj⟩ := hm
      have hle : c.1 ≤ c₀.1 := hc₀max c hcS
      have hne' : (⟨m, j⟩ : Σ r, hCW.cell r) ≠ c₀ := fun h ↦ by
        have : m = c₀.1 := congrArg Sigma.fst h; omega
      exact Set.disjoint_left.mp
        (hCW.pairwiseDisjoint' (Set.mem_univ ⟨m, j⟩) (Set.mem_univ c₀) hne') hxj hxop
    intro x hxc
    have hxUS := hc_sub_US hxc
    simp only [US, Set.mem_iUnion, exists_prop] at hxUS
    obtain ⟨d, hdS, hxd⟩ := hxUS
    have hdc₀ : d ≠ c₀ := fun h ↦ Set.disjoint_left.mp hdisj hxc (h ▸ hxd)
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hdc₀, hdS⟩) hxd
  have hUS'_eq : US' = ⋃ c ∈ S', cwClosedCell c.1 c.2 := by
    apply Subset.antisymm
    · exact Set.iUnion₂_subset fun c hc x hx ↦ Set.mem_biUnion hc
        (Topology.RelCWComplex.openCell_subset_closedCell (C := (Set.univ : Set X)) (D := ∅)
          c.1 c.2 hx)
    · exact Set.iUnion₂_subset hcl_sub
  have hS'closed : IsClosed US' := by
    rw [hUS'_eq]
    exact isClosed_biUnion_finset fun c _ ↦ Topology.RelCWComplex.isClosed_closedCell
  have hc₀_cl_sub : cwClosedCell c₀.1 c₀.2 ⊆ US := by
    dsimp only [cwClosedCell]
    rw [← Topology.RelCWComplex.closure_openCell_eq_closedCell]
    exact hSclosed.closure_subset_iff.mpr fun x hx ↦ Set.mem_biUnion hc₀S hx
  let A : Set US := (Subtype.val : US → X) ⁻¹' US'
  have hAc : IsClosed A := hS'closed.preimage continuous_subtype_val
  have hcompl_eq : ∀ x : US, x ∈ Aᶜ ↔ x.val ∈ cwOpenCell c₀.1 c₀.2 := by
    intro ⟨x, hxUS⟩
    simp only [A, Set.mem_compl_iff, Set.mem_preimage, US', Set.mem_iUnion, exists_prop]
    constructor
    · intro hnot
      rcases Set.mem_iUnion₂.mp hxUS with ⟨c, hcS, hxc⟩
      by_cases hEq : c = c₀
      · exact hEq ▸ hxc
      · exact False.elim (hnot ⟨c, Finset.mem_erase.mpr ⟨hEq, hcS⟩, hxc⟩)
    · rintro hxc₀ ⟨c, hcS', hxc⟩
      exact Set.disjoint_left.mp
        (hCW.pairwiseDisjoint' (Set.mem_univ c) (Set.mem_univ c₀)
          (Finset.ne_of_mem_erase hcS')) hxc hxc₀
  have hsrc : (hCW.map c₀.1 c₀.2).source = Metric.ball 0 1 := hCW.source_eq c₀.1 c₀.2
  have htgt : (hCW.map c₀.1 c₀.2).target = cwOpenCell c₀.1 c₀.2 := by
    change (hCW.map c₀.1 c₀.2).target = hCW.map c₀.1 c₀.2 '' Metric.ball 0 1
    rw [← hsrc, PartialEquiv.image_source_eq_target]
  let φ : C(Metric.closedBall (0 : Fin c₀.1 → ℝ) 1, US) :=
    ⟨fun v ↦ ⟨hCW.map c₀.1 c₀.2 v.val, hc₀_cl_sub ⟨v.val, v.property, rfl⟩⟩,
      (hCW.continuousOn c₀.1 c₀.2).domRestrict.subtype_mk _⟩
  let eBall : Metric.ball (0 : Fin c₀.1 → ℝ) 1 ≃ₜ (Aᶜ : Set US) :=
    { toFun := fun v ↦
        ⟨⟨hCW.map c₀.1 c₀.2 v.val, Set.mem_biUnion hc₀S ⟨v.val, v.property, rfl⟩⟩,
         (hcompl_eq _).mpr ⟨v.val, v.property, rfl⟩⟩
      invFun := fun y ↦
        ⟨(hCW.map c₀.1 c₀.2).symm y.val.val, by
          rw [← hsrc]
          exact (hCW.map c₀.1 c₀.2).map_target (htgt ▸ (hcompl_eq y.val).mp y.property)⟩
      left_inv := fun v ↦ Subtype.ext ((hCW.map c₀.1 c₀.2).left_inv (hsrc.symm ▸ v.property))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext
        ((hCW.map c₀.1 c₀.2).right_inv (htgt ▸ (hcompl_eq y.val).mp y.property)))
      continuous_toFun :=
        (((hCW.continuousOn c₀.1 c₀.2).mono
          Metric.ball_subset_closedBall).domRestrict.subtype_mk
          (fun v ↦ show hCW.map c₀.1 c₀.2 v.val ∈ US from
            Set.mem_iUnion₂.mpr ⟨c₀, hc₀S, ⟨v.val, v.property, rfl⟩⟩)).subtype_mk
          (fun v ↦ (hcompl_eq _).mpr ⟨v.val, v.property, rfl⟩)
      continuous_invFun := by
        have hmaps : Set.MapsTo (fun y : (Aᶜ : Set US) ↦ y.val.val) Set.univ
            (hCW.map c₀.1 c₀.2).target := fun y _ ↦ htgt ▸ (hcompl_eq y.val).mp y.property
        exact ((hCW.continuousOn_symm c₀.1 c₀.2).comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun y ↦ hmaps trivial)).subtype_mk
          (fun y ↦ by
            rw [← hsrc]
            exact (hCW.map c₀.1 c₀.2).map_target (htgt ▸ (hcompl_eq y.val).mp y.property)) }
  have hsphere : ∀ v : Metric.closedBall (0 : Fin c₀.1 → ℝ) 1,
      v.val ∈ Metric.sphere (0 : Fin c₀.1 → ℝ) 1 → φ v ∈ A := by
    intro v hv
    change hCW.map c₀.1 c₀.2 v.val ∈ US'
    have hfr : hCW.map c₀.1 c₀.2 v.val ∈
        Topology.RelCWComplex.cellFrontier (C := (Set.univ : Set X)) c₀.1 c₀.2 :=
      ⟨v.val, hv, rfl⟩
    have hxUS : hCW.map c₀.1 c₀.2 v.val ∈ US := hc₀_cl_sub ⟨v.val, v.property, rfl⟩
    rcases Set.mem_iUnion₂.mp hxUS with ⟨d, hdS, hxd⟩
    have hdc₀ : d ≠ c₀ := by
      intro hEq
      subst hEq
      obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell
        (C := (Set.univ : Set X)) d.1 d.2
      have hm := hJ hfr
      simp only [Set.mem_iUnion, exists_prop] at hm
      obtain ⟨m, hmd, j, _, hxm⟩ := hm
      have hne' : (⟨m, j⟩ : Σ r, hCW.cell r) ≠ d := fun h ↦ by
        have : m = d.1 := congrArg Sigma.fst h; omega
      exact Set.disjoint_left.mp
        (hCW.pairwiseDisjoint' (Set.mem_univ ⟨m, j⟩) (Set.mem_univ d) hne') hxm hxd
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hdc₀, hdS⟩) hxd
  exact ⟨hS'closed, ⟨{
    isClosed_A := hAc
    φ := φ
    eBall := eBall
    eBall_eq := fun _ ↦ rfl
    sphere_subset := hsphere }⟩⟩

/-- Cell-peeling step on a finite closed subcomplex `US = ⋃ c ∈ S, cwOpenCell c.1 c.2` of a
Hausdorff CW-complex: given nonempty `S`, picks a maximal-dimension cell `c₀ ∈ S`, proves
`US' = ⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2` is closed, and packages `US` as a `CellAttach` over
`US'`. -/
theorem cw_peel_max_cell {X : Type u} [TopologicalSpace X] [T2Space X]
    [hCW : Topology.CWComplex (Set.univ : Set X)] [DecidableEq (Σ n, hCW.cell n)]
    (S : Finset (Σ n, hCW.cell n)) (hSne : S.Nonempty)
    (hSclosed : IsClosed (⋃ c ∈ S, cwOpenCell c.1 c.2)) :
    ∃ (c₀ : Σ n, hCW.cell n) (_ : c₀ ∈ S),
      (∀ c ∈ S, c.1 ≤ c₀.1) ∧
      IsClosed (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2) ∧
      Nonempty (CellAttach (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X)
        ((Subtype.val : ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) → X) ⁻¹'
          (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2)) c₀.1) := by
  obtain ⟨c₀, hc₀S, hc₀max⟩ := S.exists_max_image (fun c ↦ c.1) hSne
  obtain ⟨hS'closed, hca⟩ := cw_peel_cell S hSclosed c₀ hc₀S hc₀max
  exact ⟨c₀, hc₀S, hc₀max, hS'closed, hca⟩

/-- Canonical homeomorphism between the subtype `A = Subtype.val ⁻¹' US'` inside `US` and `US'`. -/
def subcomplexSubtypeHomeomorph {X : Type u} [TopologicalSpace X] {US' US : Set X}
    (hsub : US' ⊆ US) :
    (((Subtype.val : ↥US → X) ⁻¹' US' : Set ↥US) : Type u) ≃ₜ ↥US' where
  toFun a := ⟨a.val.val, a.property⟩
  invFun b := ⟨⟨b.val, hsub b.property⟩, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk (fun b : US' ↦ hsub b.property)).subtype_mk _

end CellAttachment

/-! ### Part 1: Finitely generated integral singular homology of compact CW-complexes -/

section FinitelyGeneratedHomology

/-- A subsingleton module is finitely generated. -/
theorem module_finite_of_subsingleton {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Subsingleton M] : Module.Finite R M :=
  ⟨⟨∅, by
    rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _⟩⟩

/-- The product of two finitely generated modules is finitely generated. -/
theorem module_finite_prod {R : Type*} [CommRing R] {A₁ A₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [Module R A₁] [Module R A₂]
    [h₁ : Module.Finite R A₁] [h₂ : Module.Finite R A₂] : Module.Finite R (A₁ × A₂) := by
  classical
  obtain ⟨s₁, hs₁⟩ := h₁.fg_top
  obtain ⟨s₂, hs₂⟩ := h₂.fg_top
  let S : Finset (A₁ × A₂) :=
    s₁.image (fun a ↦ (a, (0 : A₂))) ∪ s₂.image (fun b ↦ ((0 : A₁), b))
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  have ha : (a, (0 : A₂)) ∈ Submodule.span R (S : Set (A₁ × A₂)) := by
    have ha' : a ∈ Submodule.span R (s₁ : Set A₁) := by rw [hs₁]; trivial
    have hmap := Submodule.apply_mem_span_image_of_mem_span (LinearMap.inl R A₁ A₂) ha'
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))
  have hb : ((0 : A₁), b) ∈ Submodule.span R (S : Set (A₁ × A₂)) := by
    have hb' : b ∈ Submodule.span R (s₂ : Set A₂) := by rw [hs₂]; trivial
    have hmap := Submodule.apply_mem_span_image_of_mem_span (LinearMap.inr R A₁ A₂) hb'
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
  simpa using Submodule.add_mem _ ha hb

/-- Surjective image of a product of two finitely generated modules is finitely generated
(matching `Prod.instModule` on the domain). -/
theorem module_finite_prod_surjective {R : Type*} [CommRing R] {A₁ A₂ B : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B]
    [Module R A₁] [Module R A₂] [Module R B]
    (f : (A₁ × A₂) →ₗ[R] B) (hf : Function.Surjective f)
    [Module.Finite R A₁] [Module.Finite R A₂] : Module.Finite R B := by
  have : Module.Finite R (A₁ × A₂) := module_finite_prod
  exact Module.Finite.of_surjective f hf

/-- If `A₁ × A₂ --f--> B --g--> C` is an exact sequence of modules over a Noetherian ring `R` with
`A₁`, `A₂`, and `C` finitely generated, then `B` is finitely generated. -/
theorem module_finite_prod_exact {R : Type*} [CommRing R] [IsNoetherianRing R]
    {A₁ A₂ B C : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B] [AddCommGroup C]
    [Module R A₁] [Module R A₂] [Module R B] [Module R C]
    (f : (A₁ × A₂) →ₗ[R] B) (g : B →ₗ[R] C) (hex : Function.Exact f g)
    [Module.Finite R A₁] [Module.Finite R A₂] [Module.Finite R C] : Module.Finite R B := by
  have : Module.Finite R (A₁ × A₂) := module_finite_prod
  have hker_eq : LinearMap.ker g = LinearMap.range f := by
    ext b
    exact hex b
  have hfin_ker : Module.Finite R (LinearMap.ker g) := by
    rw [hker_eq]
    exact Module.Finite.range f
  have hnoeth : IsNoetherian R C := isNoetherian_of_isNoetherianRing_of_finite R C
  have hfin_rng : Module.Finite R (LinearMap.range g) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range g))
  have hfin_quot : Module.Finite R (B ⧸ LinearMap.ker g) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- Every Euclidean sphere `EuclSphere k` has finitely generated integral singular homology
vanishing in degrees `≥ k + 1`. -/
theorem euclSphere_finitelyGeneratedHomology (k : ℕ) :
    (∀ n : ℕ, k + 1 ≤ n → Subsingleton (SingularHomology ℤ (EuclSphere k) n)) ∧
    (∀ n : ℕ, Module.Finite ℤ (SingularHomology ℤ (EuclSphere k) n)) := by
  cases k with
  | zero =>
    refine ⟨fun n hn ↦ ?_, fun n ↦ ?_⟩
    · have : Subsingleton (SingularHomology ℤ Bool n) :=
        totallyDisconnected_singularHomology_subsingleton ℤ hn
      exact (Homeomorph.singularHomologyEquiv ℤ euclSphereZeroHomeomorphBool n).toEquiv.subsingleton
    · cases n with
      | zero =>
        let e : (ℤ × ℤ) ≃ₗ[ℤ] SingularHomology ℤ (EuclSphere 0) 0 :=
          (singularHomologyBoolZeroEquiv ℤ).trans
            (Homeomorph.singularHomologyEquiv ℤ euclSphereZeroHomeomorphBool 0).symm
        exact Module.Finite.equiv e
      | succ m =>
        have : Subsingleton (SingularHomology ℤ Bool (m + 1)) :=
          totallyDisconnected_singularHomology_subsingleton ℤ (Nat.succ_pos m)
        have : Subsingleton (SingularHomology ℤ (EuclSphere 0) (m + 1)) :=
          (Homeomorph.singularHomologyEquiv ℤ euclSphereZeroHomeomorphBool
            (m + 1)).toEquiv.subsingleton
        exact module_finite_of_subsingleton
  | succ k =>
    refine ⟨fun n hn ↦ singularHomology_euclSphere_subsingleton ℤ (k + 1) (Nat.succ_pos k) n
      (by omega) (by omega), fun n ↦ ?_⟩
    by_cases hn0 : n = 0
    · subst hn0
      exact Module.Finite.equiv
        (singularHomologyEuclSphereZeroEquiv ℤ (k + 1) (Nat.succ_pos k)).symm
    · by_cases hnk : n = k + 1
      · subst hnk
        exact Module.Finite.equiv
          (singularHomologyEuclSphereTopEquiv ℤ (k + 1) (Nat.succ_pos k)).symm
      · have : Subsingleton (SingularHomology ℤ (EuclSphere (k + 1)) n) :=
          singularHomology_euclSphere_subsingleton ℤ (k + 1) (Nat.succ_pos k) n hn0 hnk
        exact module_finite_of_subsingleton

/-- Attaching a `d`-cell to a closed subspace with finitely generated integral singular homology
preserves `FinitelyGeneratedHomologySpace`. -/
theorem cellAttach_finitelyGeneratedHomology {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} {d : ℕ} (ca : CellAttach Y A d) (hA : FinitelyGeneratedHomologySpace A) :
    FinitelyGeneratedHomologySpace Y := by
  obtain ⟨N, hN⟩ := hA.bounded
  have hAfg := hA.fg
  cases d with
  | zero =>
    let U : Set Y := A
    let V : Set Y := Aᶜ
    have hVeq : V = {ca.center} := ca.compl_eq_singleton_zero
    have hU : IsOpen U := by
      have hVc : IsClosed V := by rw [hVeq]; exact isClosed_singleton
      simpa [U, V] using hVc.isOpen_compl
    have hV : IsOpen V := ca.isClosed_A.isOpen_compl
    have hUV : U ∪ V = Set.univ := Set.union_compl_self A
    have : IsEmpty (U ∩ V : Set Y) := ⟨fun ⟨_, h1, h2⟩ ↦ h2 h1⟩
    have : ContractibleSpace (V : Set Y) := ca.openCell_contractible
    have hVfg : ∀ n : ℕ, Module.Finite ℤ (SingularHomology ℤ (V : Set Y) n) := fun n ↦ by
      cases n with
      | zero => exact Module.Finite.equiv (pathConnectedSingularHomologyZeroEquiv ℤ).symm
      | succ m =>
        have : Subsingleton (SingularHomology ℤ (V : Set Y) (m + 1)) :=
          contractible_singularHomology_subsingleton ℤ (Nat.succ_pos m)
        exact module_finite_of_subsingleton
    refine ⟨⟨max N 1, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : Subsingleton (SingularHomology ℤ (U : Set Y) (m + 1)) := hN (m + 1) (by omega)
      have : Subsingleton (SingularHomology ℤ (V : Set Y) (m + 1)) :=
        contractible_singularHomology_subsingleton ℤ (Nat.succ_pos m)
      have : Subsingleton (SingularHomology ℤ (U ∩ V : Set Y) m) :=
        isEmpty_singularHomology_subsingleton ℤ m
      refine ⟨fun x y ↦ ?_⟩
      have hδ : mayerVietorisBoundary ℤ hU hV hUV m (x - y) = 0 := Subsingleton.elim _ _
      obtain ⟨p, hp⟩ := (mayerVietoris_exact_right ℤ hU hV hUV m (x - y)).mp hδ
      have hp0 : p = 0 := Subsingleton.elim p 0
      rw [hp0, map_zero] at hp
      exact sub_eq_zero.mp hp.symm
    · cases n with
      | zero =>
        have := hAfg 0
        have := hVfg 0
        exact module_finite_prod_surjective (mayerVietorisOut ℤ U V 0)
          (mayerVietoris_surjective_zero ℤ hU hV hUV)
      | succ m =>
        have := hAfg (m + 1)
        have := hVfg (m + 1)
        have : Subsingleton (SingularHomology ℤ (U ∩ V : Set Y) m) :=
          isEmpty_singularHomology_subsingleton ℤ m
        have : Module.Finite ℤ (SingularHomology ℤ (U ∩ V : Set Y) m) :=
          module_finite_of_subsingleton
        exact module_finite_prod_exact (mayerVietorisOut ℤ U V (m + 1))
          (mayerVietorisBoundary ℤ hU hV hUV m) (mayerVietoris_exact_right ℤ hU hV hUV m)
  | succ k =>
    let U : Set Y := {ca.center}ᶜ
    let V : Set Y := Aᶜ
    have hU : IsOpen U := isClosed_singleton.isOpen_compl
    have hV : IsOpen V := ca.isClosed_A.isOpen_compl
    have hUV : U ∪ V = Set.univ := by
      ext y
      simp only [Set.mem_union, U, V, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      by_cases hy : y = ca.center
      · subst hy; exact Or.inr ca.center_mem_compl
      · exact Or.inl hy
    have : ContractibleSpace (V : Set Y) := ca.openCell_contractible
    let eU : ∀ n, SingularHomology ℤ (U : Set Y) n ≃ₗ[ℤ] SingularHomology ℤ A n :=
      fun n ↦ homotopyEquivSingularHomologyEquiv ℤ ca.puncturedHomotopyEquiv n
    let eInter : ∀ n, SingularHomology ℤ (U ∩ V : Set Y) n ≃ₗ[ℤ]
        SingularHomology ℤ (EuclSphere k) n := fun n ↦
      (Homeomorph.singularHomologyEquiv ℤ ca.interHomeomorphPuncturedBall n).trans <|
        (homotopyEquivSingularHomologyEquiv ℤ (puncturedBallHomotopyEquivSphere k) n).trans
          (Homeomorph.singularHomologyEquiv ℤ (piSphereHomeomorphEuclSphere k) n)
    have hSph := euclSphere_finitelyGeneratedHomology k
    have hVfg : ∀ n : ℕ, Module.Finite ℤ (SingularHomology ℤ (V : Set Y) n) := fun n ↦ by
      cases n with
      | zero => exact Module.Finite.equiv (pathConnectedSingularHomologyZeroEquiv ℤ).symm
      | succ m =>
        have : Subsingleton (SingularHomology ℤ (V : Set Y) (m + 1)) :=
          contractible_singularHomology_subsingleton ℤ (Nat.succ_pos m)
        exact module_finite_of_subsingleton
    refine ⟨⟨max N (k + 2), fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : Subsingleton (SingularHomology ℤ A (m + 1)) := hN (m + 1) (by omega)
      have : Subsingleton (SingularHomology ℤ (U : Set Y) (m + 1)) :=
        (eU (m + 1)).toEquiv.subsingleton
      have : Subsingleton (SingularHomology ℤ (V : Set Y) (m + 1)) :=
        contractible_singularHomology_subsingleton ℤ (Nat.succ_pos m)
      have : Subsingleton (SingularHomology ℤ (EuclSphere k) m) := hSph.1 m (by omega)
      have : Subsingleton (SingularHomology ℤ (U ∩ V : Set Y) m) :=
        (eInter m).toEquiv.subsingleton
      refine ⟨fun x y ↦ ?_⟩
      have hδ : mayerVietorisBoundary ℤ hU hV hUV m (x - y) = 0 := Subsingleton.elim _ _
      obtain ⟨p, hp⟩ := (mayerVietoris_exact_right ℤ hU hV hUV m (x - y)).mp hδ
      have hp0 : p = 0 := Subsingleton.elim p 0
      rw [hp0, map_zero] at hp
      exact sub_eq_zero.mp hp.symm
    · cases n with
      | zero =>
        have := hAfg 0
        have : Module.Finite ℤ (SingularHomology ℤ (U : Set Y) 0) :=
          Module.Finite.equiv (eU 0).symm
        have := hVfg 0
        exact module_finite_prod_surjective (mayerVietorisOut ℤ U V 0)
          (mayerVietoris_surjective_zero ℤ hU hV hUV)
      | succ m =>
        have := hAfg (m + 1)
        have : Module.Finite ℤ (SingularHomology ℤ (U : Set Y) (m + 1)) :=
          Module.Finite.equiv (eU (m + 1)).symm
        have := hVfg (m + 1)
        have := hSph.2 m
        have : Module.Finite ℤ (SingularHomology ℤ (U ∩ V : Set Y) m) :=
          Module.Finite.equiv (eInter m).symm
        exact module_finite_prod_exact (mayerVietorisOut ℤ U V (m + 1))
          (mayerVietorisBoundary ℤ hU hV hUV m) (mayerVietoris_exact_right ℤ hU hV hUV m)

/-- Every compact CW-complex has finitely generated integral singular homology in every degree and
vanishing integral singular homology in sufficiently high degrees. -/
theorem cw_compact_finitelyGeneratedHomology {X : Type u} [TopologicalSpace X]
    [h : CWComplexSpace X] [CompactSpace X] : FinitelyGeneratedHomologySpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  classical
  have hfin : Finite (Σ n, hCW.cell n) :=
    (Topology.CWComplex.finite_iff_finite_cells).mp cw_compact_finiteCells
  have : Fintype (Σ n, hCW.cell n) := Fintype.ofFinite _
  have haux : ∀ k : ℕ, ∀ S : Finset (Σ n, hCW.cell n), S.card = k →
      IsClosed (⋃ c ∈ S, cwOpenCell c.1 c.2) →
      FinitelyGeneratedHomologySpace (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) := by
    intro k
    induction k with
    | zero =>
      intro S hcard _
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      have : IsEmpty (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) :=
        ⟨fun ⟨x, hx⟩ ↦ by simp [hS] at hx⟩
      refine ⟨⟨0, fun n _ ↦ isEmpty_singularHomology_subsingleton ℤ n⟩, fun n ↦ ?_⟩
      have : Subsingleton (SingularHomology ℤ (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) n) :=
        isEmpty_singularHomology_subsingleton ℤ n
      exact module_finite_of_subsingleton
    | succ k ih =>
      intro S hcard hSclosed
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨c₀, hc₀S, _, hS'closed, ⟨ca⟩⟩ := cw_peel_max_cell S hSne hSclosed
      have hS'card : (S.erase c₀).card = k := by
        rw [Finset.card_erase_of_mem hc₀S, hcard]; rfl
      have hUS'_fg := ih (S.erase c₀) hS'card hS'closed
      have hsub : (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2) ⊆ (⋃ c ∈ S, cwOpenCell c.1 c.2) :=
        Set.iUnion₂_subset fun c hc x hx ↦ Set.mem_biUnion (Finset.mem_of_mem_erase hc) hx
      have hAfg : FinitelyGeneratedHomologySpace
          (((Subtype.val : ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) → X) ⁻¹'
            (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2)) :
            Set ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X)) :=
        (Homeomorph.finitelyGeneratedHomologySpace_iff
          (subcomplexSubtypeHomeomorph hsub).symm).mp hUS'_fg
      exact cellAttach_finitelyGeneratedHomology ca hAfg
  have hall : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2) = Set.univ := by
    have hEq : (⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i) = Set.univ :=
      Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i := by rw [hEq]; trivial
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, i, hxi⟩ := hx
    exact ⟨⟨n, i⟩, hxi⟩
  have hfg_univ := haux Finset.univ.card Finset.univ rfl (by rw [hall]; exact isClosed_univ)
  let eUniv : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2 : Set X) ≃ₜ X :=
    (Homeomorph.setCongr hall).trans (Homeomorph.Set.univ X)
  exact (Homeomorph.finitelyGeneratedHomologySpace_iff eUniv).mp hfg_univ

end FinitelyGeneratedHomology

/-! ### Part 2: Torsion-free integral singular homology for compact CW-complexes of dim ≤ 1 -/

section TorsionFreeHomology

/-- Concrete zeroth integral singular homology `C_0(X; ℤ) / im(∂_0)`. -/
private abbrev ConcreteH0 (X : Type u) [TopologicalSpace X] : Type u :=
  ConcreteChain ℤ X 0 ⧸ LinearMap.range (concreteBoundary ℤ X 0)

/-- Linear equivalence between `SingularHomology ℤ X 0` and `ConcreteH0 X`. -/
private def singularHomologyZeroEquivConcreteH0 (X : Type u) [TopologicalSpace X] :
    SingularHomology ℤ X 0 ≃ₗ[ℤ] ConcreteH0 X := by
  let K := concreteSingularChainComplex ℤ X
  let e1 : SingularHomology ℤ X 0 ≅ K.homology 0 := singularHomologyIsoConcrete ℤ X 0
  let e2 : K.homology 0 ≅ (K.sc' 1 0 0).homology :=
    ShortComplex.homologyMapIso (K.isoSc' 1 0 0 (by simp) (by simp))
  let e3 : (K.sc' 1 0 0).homology ≅ (K.sc' 1 0 0).moduleCatLeftHomologyData.H :=
    (K.sc' 1 0 0).moduleCatHomologyIso
  have hg0 : (K.sc' 1 0 0).g = 0 := K.shape 0 0 (by simp)
  have hker : LinearMap.ker ((K.sc' 1 0 0).g.hom) = ⊤ := by
    rw [hg0]; exact LinearMap.ker_zero
  let eK : LinearMap.ker ((K.sc' 1 0 0).g.hom) ≃ₗ[ℤ] ConcreteChain ℤ X 0 :=
    (LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv
  have hrange : (LinearMap.range (K.sc' 1 0 0).moduleCatToCycles).map eK.toLinearMap =
      LinearMap.range (concreteBoundary ℤ X 0) := by
    ext z
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨c, ?_⟩
      change (K.d 1 0).hom c = concreteBoundary ℤ X 0 c
      rw [concreteSingularChainComplex_d_succ]; rfl
    · rintro ⟨c, rfl⟩
      refine ⟨(K.sc' 1 0 0).moduleCatToCycles c, ⟨c, rfl⟩, ?_⟩
      change (K.d 1 0).hom c = concreteBoundary ℤ X 0 c
      rw [concreteSingularChainComplex_d_succ]; rfl
  let eQ : (K.sc' 1 0 0).moduleCatLeftHomologyData.H ≃ₗ[ℤ] ConcreteH0 X :=
    Submodule.quotEquivOfEq _ _ (by rfl) |>.trans (Submodule.Quotient.equiv _ _ eK hrange)
  exact (e1 ≪≫ e2 ≪≫ e3).toLinearEquiv.trans eQ

/-- For every topological space `X`, `H_0(X; ℤ)` is torsion-free (in fact free abelian on the set
of path components of `X`). -/
theorem singularHomology_zero_torsionFree {X : Type u} [TopologicalSpace X]
    (x : SingularHomology ℤ X 0) (k : ℕ) (hk : k ≠ 0) (hkx : k • x = 0) : x = 0 := by
  let Q := Quot (Joined : X → X → Prop)
  let Φ : ConcreteChain ℤ X 0 →ₗ[ℤ] (Q →₀ ℤ) :=
    Finsupp.lmapDomain ℤ ℤ (fun s : C(StdSimplex ℝ (Fin 1), X) ↦ Quot.mk Joined (s (.single 0)))
  have hΦ_range : LinearMap.range (concreteBoundary ℤ X 0) ≤ LinearMap.ker Φ := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb ↦ by
      rw [map_add, map_add, ha, hb, add_zero]) fun s r ↦ ?_
    rw [concreteBoundary_zero_single, map_sub]
    have h0 : Φ (Finsupp.single (constSimplex 0 (s (.single 1))) r) =
        Finsupp.single (Quot.mk Joined (s (.single 1))) r :=
      Finsupp.mapDomain_single
    have h1 : Φ (Finsupp.single (constSimplex 0 (s (.single 0))) r) =
        Finsupp.single (Quot.mk Joined (s (.single 0))) r :=
      Finsupp.mapDomain_single
    rw [h0, h1]
    have hjoin : Joined (s (.single 0)) (s (.single 1)) := ⟨simplexToPath s⟩
    rw [Quot.sound hjoin, sub_self]
  let Φbar : ConcreteH0 X →ₗ[ℤ] (Q →₀ ℤ) := Submodule.liftQ _ Φ hΦ_range
  have hΦbar_inj : Function.Injective Φbar := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    refine Quotient.inductionOn q (fun c hc ↦ ?_) hq
    change Φ c = 0 at hc
    change Submodule.Quotient.mk c = 0
    rw [Submodule.Quotient.mk_eq_zero]
    -- Replace each `0`-simplex `s` by `constSimplex 0 (Quot.out (Quot.mk Joined (s (.single 0))))`
    -- modulo `range (concreteBoundary ℤ X 0)`.
    let rep : Q → X := fun p ↦ Quot.out p
    have hsingle : ∀ (s : C(StdSimplex ℝ (Fin 1), X)) (r : ℤ),
        Finsupp.single s r -
          Finsupp.single (constSimplex 0 (rep (Quot.mk Joined (s (.single 0))))) r ∈
          LinearMap.range (concreteBoundary ℤ X 0) := by
      intro s r
      have hs_eq : s = constSimplex 0 (s (.single 0)) := by
        ext t
        have ht : t = .single 0 := Subsingleton.elim t (.single 0)
        subst ht; rfl
      have hjoin : Joined (rep (Quot.mk Joined (s (.single 0)))) (s (.single 0)) := by
        have hqeq : Quot.mk Joined (rep (Quot.mk Joined (s (.single 0)))) =
            Quot.mk Joined (s (.single 0)) := Quot.out_eq _
        have hEqv : ∀ {x y : X}, Relation.EqvGen Joined x y → Joined x y := fun h ↦ by
          induction h with
          | rel _ _ h => exact h
          | refl _ => exact Joined.refl _
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact hEqv (Quot.eq.mp hqeq)
      obtain ⟨γ⟩ := hjoin
      refine ⟨r • pathChain γ, ?_⟩
      rw [map_smul, concreteBoundary_zero_pathChain, smul_sub, Finsupp.smul_single,
        Finsupp.smul_single, smul_eq_mul, mul_one, ← hs_eq]
    let ψ : ConcreteChain ℤ X 0 →ₗ[ℤ] ConcreteChain ℤ X 0 :=
      Finsupp.lmapDomain ℤ ℤ (fun s : C(StdSimplex ℝ (Fin 1), X) ↦
        constSimplex 0 (rep (Quot.mk Joined (s (.single 0)))))
    have hdiff : ∀ d : ConcreteChain ℤ X 0, d - ψ d ∈ LinearMap.range (concreteBoundary ℤ X 0) := by
      intro d
      refine Finsupp.induction_linear d (by simp) (fun a b ha hb ↦ ?_) fun s r ↦ ?_
      · rw [map_add, show a + b - (ψ a + ψ b) = (a - ψ a) + (b - ψ b) by abel]
        exact Submodule.add_mem _ ha hb
      · simpa [ψ] using hsingle s r
    have hψ_eq : ψ c = Finsupp.lmapDomain ℤ ℤ (fun p : Q ↦ constSimplex 0 (rep p)) (Φ c) := by
      change Finsupp.mapDomain _ c = Finsupp.mapDomain _ (Finsupp.mapDomain _ c)
      rw [← Finsupp.mapDomain_comp]
      rfl
    have hψ0 : ψ c = 0 := by rw [hψ_eq, hc, map_zero]
    simpa [hψ0] using hdiff c
  -- Transport along `singularHomologyZeroEquivConcreteH0` and `Φbar`.
  let e := singularHomologyZeroEquivConcreteH0 X
  apply e.injective
  apply hΦbar_inj
  rw [map_zero, map_zero]
  have h0 : k • Φbar (e x) = 0 := by
    rw [← map_nsmul, ← map_nsmul, hkx, map_zero, map_zero]
  ext p
  have hp := congrArg (fun f : Q →₀ ℤ ↦ f p) h0
  simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at hp
  have hkZ : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
  exact (mul_eq_zero.mp (by simpa [nsmul_eq_mul] using hp)).resolve_left hkZ

/-- If `0 → A₁ × A₂ --f--> B --g--> C` is exact (i.e. `f` is injective and `Function.Exact f g`)
and `A₁`, `A₂`, and `C` are torsion-free modules, then `B` is torsion-free. -/
theorem torsionFree_prod_of_injective_exact {R : Type*} [CommRing R] {A₁ A₂ B C : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B] [AddCommGroup C]
    [Module R A₁] [Module R A₂] [Module R B] [Module R C]
    (f : (A₁ × A₂) →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f) (hex : Function.Exact f g)
    (hA₁ : ∀ (a : A₁) (k : ℕ), k ≠ 0 → k • a = 0 → a = 0)
    (hA₂ : ∀ (a : A₂) (k : ℕ), k ≠ 0 → k • a = 0 → a = 0)
    (hC : ∀ (c : C) (k : ℕ), k ≠ 0 → k • c = 0 → c = 0) :
    ∀ (b : B) (k : ℕ), k ≠ 0 → k • b = 0 → b = 0 := by
  intro b k hk hkb
  have hgb : g b = 0 := hC (g b) k hk (by rw [← map_nsmul, hkb, map_zero])
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (hex b).mp hgb
  have hka : k • (a₁, a₂) = 0 := hf (by rw [map_nsmul, hkb, map_zero])
  have ha₁ : a₁ = 0 := hA₁ a₁ k hk (congrArg Prod.fst hka)
  have ha₂ : a₂ = 0 := hA₂ a₂ k hk (congrArg Prod.snd hka)
  rw [ha₁, ha₂, show ((0 : A₁), (0 : A₂)) = 0 from rfl, map_zero]

/-- Attaching a `0`-cell or `1`-cell preserves torsion-freeness of `H_1` and vanishing of `H_n` for
`n ≥ 2`. -/
theorem cellAttach_dimAtMostOne_torsionFreeH1_vanishH2 {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} {d : ℕ} (hd : d ≤ 1) (ca : CellAttach Y A d)
    (hA1 : ∀ (x : SingularHomology ℤ A 1) (k : ℕ), k ≠ 0 → k • x = 0 → x = 0)
    (hA2 : ∀ n : ℕ, 2 ≤ n → Subsingleton (SingularHomology ℤ A n)) :
    (∀ (x : SingularHomology ℤ Y 1) (k : ℕ), k ≠ 0 → k • x = 0 → x = 0) ∧
    (∀ n : ℕ, 2 ≤ n → Subsingleton (SingularHomology ℤ Y n)) := by
  match d, hd, ca with
  | 0, _, ca =>
    let U : Set Y := A
    let V : Set Y := Aᶜ
    have hVeq : V = {ca.center} := ca.compl_eq_singleton_zero
    have hU : IsOpen U := by
      have hVc : IsClosed V := by rw [hVeq]; exact isClosed_singleton
      simpa [U, V] using hVc.isOpen_compl
    have hV : IsOpen V := ca.isClosed_A.isOpen_compl
    have hUV : U ∪ V = Set.univ := Set.union_compl_self A
    have : IsEmpty (U ∩ V : Set Y) := ⟨fun ⟨_, h1, h2⟩ ↦ h2 h1⟩
    have : ContractibleSpace (V : Set Y) := ca.openCell_contractible
    refine ⟨?_, ?_⟩
    · have : Subsingleton (SingularHomology ℤ (V : Set Y) 1) :=
        contractible_singularHomology_subsingleton ℤ le_rfl
      have : Subsingleton (SingularHomology ℤ (U ∩ V : Set Y) 1) :=
        isEmpty_singularHomology_subsingleton ℤ 1
      have : Subsingleton (SingularHomology ℤ (U ∩ V : Set Y) 0) :=
        isEmpty_singularHomology_subsingleton ℤ 0
      have hout_inj : Function.Injective (mayerVietorisOut ℤ U V 1) := by
        rw [injective_iff_map_eq_zero]
        intro p hp
        obtain ⟨c, hc⟩ := (mayerVietoris_exact_mid ℤ hU hV hUV 1 p).mp hp
        rw [Subsingleton.elim c 0, map_zero] at hc
        exact hc.symm
      exact torsionFree_prod_of_injective_exact (mayerVietorisOut ℤ U V 1)
        (mayerVietorisBoundary ℤ hU hV hUV 0) hout_inj (mayerVietoris_exact_right ℤ hU hV hUV 0)
        hA1 (fun b _ _ _ ↦ Subsingleton.elim b 0) (fun c _ _ _ ↦ Subsingleton.elim c 0)
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : Subsingleton (SingularHomology ℤ (U : Set Y) (m + 1)) := hA2 (m + 1) hn
      have : Subsingleton (SingularHomology ℤ (V : Set Y) (m + 1)) :=
        contractible_singularHomology_subsingleton ℤ (Nat.succ_pos m)
      have : Subsingleton (SingularHomology ℤ (U ∩ V : Set Y) m) :=
        isEmpty_singularHomology_subsingleton ℤ m
      refine ⟨fun x y ↦ ?_⟩
      have hδ : mayerVietorisBoundary ℤ hU hV hUV m (x - y) = 0 := Subsingleton.elim _ _
      obtain ⟨p, hp⟩ := (mayerVietoris_exact_right ℤ hU hV hUV m (x - y)).mp hδ
      rw [Subsingleton.elim p 0, map_zero] at hp
      exact sub_eq_zero.mp hp.symm
  | 1, _, ca =>
    let U : Set Y := {ca.center}ᶜ
    let V : Set Y := Aᶜ
    have hU : IsOpen U := isClosed_singleton.isOpen_compl
    have hV : IsOpen V := ca.isClosed_A.isOpen_compl
    have hUV : U ∪ V = Set.univ := by
      ext y
      simp only [Set.mem_union, U, V, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      by_cases hy : y = ca.center
      · subst hy; exact Or.inr ca.center_mem_compl
      · exact Or.inl hy
    have : ContractibleSpace (V : Set Y) := ca.openCell_contractible
    let eU : ∀ n, SingularHomology ℤ (U : Set Y) n ≃ₗ[ℤ] SingularHomology ℤ A n :=
      fun n ↦ homotopyEquivSingularHomologyEquiv ℤ ca.puncturedHomotopyEquiv n
    let eInter : ∀ n, SingularHomology ℤ (U ∩ V : Set Y) n ≃ₗ[ℤ] SingularHomology ℤ Bool n :=
      fun n ↦
        (Homeomorph.singularHomologyEquiv ℤ ca.interHomeomorphPuncturedBall n).trans <|
          (homotopyEquivSingularHomologyEquiv ℤ (puncturedBallHomotopyEquivSphere 0) n).trans
            ((Homeomorph.singularHomologyEquiv ℤ (piSphereHomeomorphEuclSphere 0) n).trans
              (Homeomorph.singularHomologyEquiv ℤ euclSphereZeroHomeomorphBool n))
    refine ⟨?_, ?_⟩
    · have : Subsingleton (SingularHomology ℤ (V : Set Y) 1) :=
        contractible_singularHomology_subsingleton ℤ le_rfl
      have : Subsingleton (SingularHomology ℤ Bool 1) :=
        totallyDisconnected_singularHomology_subsingleton ℤ le_rfl
      have : Subsingleton (SingularHomology ℤ (U ∩ V : Set Y) 1) :=
        (eInter 1).toEquiv.subsingleton
      have hout_inj : Function.Injective (mayerVietorisOut ℤ U V 1) := by
        rw [injective_iff_map_eq_zero]
        intro p hp
        obtain ⟨c, hc⟩ := (mayerVietoris_exact_mid ℤ hU hV hUV 1 p).mp hp
        rw [Subsingleton.elim c 0, map_zero] at hc
        exact hc.symm
      have hU1_tf : ∀ (u : SingularHomology ℤ (U : Set Y) 1) (k : ℕ), k ≠ 0 → k • u = 0 → u = 0 :=
        fun u k hk hku ↦ by
          apply (eU 1).injective
          rw [map_zero]
          exact hA1 (eU 1 u) k hk (by rw [← map_nsmul, hku, map_zero])
      exact torsionFree_prod_of_injective_exact (mayerVietorisOut ℤ U V 1)
        (mayerVietorisBoundary ℤ hU hV hUV 0) hout_inj (mayerVietoris_exact_right ℤ hU hV hUV 0)
        hU1_tf (fun b _ _ _ ↦ Subsingleton.elim b 0)
        (fun c k hk hkc ↦ singularHomology_zero_torsionFree c k hk hkc)
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : Subsingleton (SingularHomology ℤ A (m + 1)) := hA2 (m + 1) hn
      have : Subsingleton (SingularHomology ℤ (U : Set Y) (m + 1)) :=
        (eU (m + 1)).toEquiv.subsingleton
      have : Subsingleton (SingularHomology ℤ (V : Set Y) (m + 1)) :=
        contractible_singularHomology_subsingleton ℤ (Nat.succ_pos m)
      have : Subsingleton (SingularHomology ℤ Bool m) :=
        totallyDisconnected_singularHomology_subsingleton ℤ (by omega)
      have : Subsingleton (SingularHomology ℤ (U ∩ V : Set Y) m) :=
        (eInter m).toEquiv.subsingleton
      refine ⟨fun x y ↦ ?_⟩
      have hδ : mayerVietorisBoundary ℤ hU hV hUV m (x - y) = 0 := Subsingleton.elim _ _
      obtain ⟨p, hp⟩ := (mayerVietoris_exact_right ℤ hU hV hUV m (x - y)).mp hδ
      rw [Subsingleton.elim p 0, map_zero] at hp
      exact sub_eq_zero.mp hp.symm

/-- Every compact CW-complex of covering dimension at most `1` has torsion-free integral singular
homology in every degree. -/
theorem cw_compact_dimAtMostOne_torsionFreeHomology {X : Type u} [TopologicalSpace X]
    [h : CWComplexSpace X] [CompactSpace X] [hdim : DimAtMostOneSpace X] :
    TorsionFreeHomologySpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  classical
  have hfin : Finite (Σ n, hCW.cell n) :=
    (Topology.CWComplex.finite_iff_finite_cells).mp cw_compact_finiteCells
  have : Fintype (Σ n, hCW.cell n) := Fintype.ofFinite _
  have hcelldim : ∀ c : Σ n, hCW.cell n, c.1 ≤ 1 := fun ⟨m, i⟩ ↦ by
    by_contra hgt
    exact (cw_coveringDimLe_isEmpty_cell_gt hdim.out (not_le.mp hgt)).false i
  have haux : ∀ k : ℕ, ∀ S : Finset (Σ n, hCW.cell n), S.card = k →
      IsClosed (⋃ c ∈ S, cwOpenCell c.1 c.2) →
      (∀ (x : SingularHomology ℤ (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) 1) (m : ℕ),
        m ≠ 0 → m • x = 0 → x = 0) ∧
      (∀ n : ℕ, 2 ≤ n →
        Subsingleton (SingularHomology ℤ (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) n)) := by
    intro k
    induction k with
    | zero =>
      intro S hcard _
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      have : IsEmpty (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) :=
        ⟨fun ⟨x, hx⟩ ↦ by simp [hS] at hx⟩
      refine ⟨fun x _ _ _ ↦ ?_, fun n _ ↦ isEmpty_singularHomology_subsingleton ℤ n⟩
      have : Subsingleton (SingularHomology ℤ (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) 1) :=
        isEmpty_singularHomology_subsingleton ℤ 1
      exact Subsingleton.elim x 0
    | succ k ih =>
      intro S hcard hSclosed
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨c₀, hc₀S, _, hS'closed, ⟨ca⟩⟩ := cw_peel_max_cell S hSne hSclosed
      have hS'card : (S.erase c₀).card = k := by
        rw [Finset.card_erase_of_mem hc₀S, hcard]; rfl
      obtain ⟨h1', h2'⟩ := ih (S.erase c₀) hS'card hS'closed
      have hsub : (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2) ⊆ (⋃ c ∈ S, cwOpenCell c.1 c.2) :=
        Set.iUnion₂_subset fun c hc x hx ↦ Set.mem_biUnion (Finset.mem_of_mem_erase hc) hx
      let eA := subcomplexSubtypeHomeomorph hsub
      have hA1 : ∀ (x : SingularHomology ℤ
          (((Subtype.val : ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) → X) ⁻¹'
            (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2)) :
            Set ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X)) 1) (m : ℕ),
          m ≠ 0 → m • x = 0 → x = 0 := fun x m hm hmx ↦ by
        let φ := Homeomorph.singularHomologyEquiv ℤ eA 1
        apply φ.injective
        rw [map_zero]
        exact h1' (φ x) m hm (by rw [← map_nsmul, hmx, map_zero])
      have hA2 : ∀ n : ℕ, 2 ≤ n → Subsingleton (SingularHomology ℤ
          (((Subtype.val : ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) → X) ⁻¹'
            (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2)) :
            Set ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X)) n) := fun n hn ↦ by
        have := h2' n hn
        exact (Homeomorph.singularHomologyEquiv ℤ eA n).toEquiv.subsingleton
      exact cellAttach_dimAtMostOne_torsionFreeH1_vanishH2 (hcelldim c₀) ca hA1 hA2
  have hall : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2) = Set.univ := by
    have hEq : (⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i) = Set.univ :=
      Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i := by rw [hEq]; trivial
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, i, hxi⟩ := hx
    exact ⟨⟨n, i⟩, hxi⟩
  obtain ⟨h1_univ, h2_univ⟩ :=
    haux Finset.univ.card Finset.univ rfl (by rw [hall]; exact isClosed_univ)
  let eUniv : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2 : Set X) ≃ₜ X :=
    (Homeomorph.setCongr hall).trans (Homeomorph.Set.univ X)
  refine ⟨fun n x k hk hkx ↦ ?_⟩
  match n with
  | 0 => exact singularHomology_zero_torsionFree x k hk hkx
  | 1 =>
    let φ := (Homeomorph.singularHomologyEquiv ℤ eUniv 1).symm
    apply φ.injective
    rw [map_zero]
    exact h1_univ (φ x) k hk (by rw [← map_nsmul, hkx, map_zero])
  | m + 2 =>
    have := h2_univ (m + 2) (by omega)
    have : Subsingleton (SingularHomology ℤ X (m + 2)) :=
      (Homeomorph.singularHomologyEquiv ℤ eUniv (m + 2)).symm.toEquiv.subsingleton
    exact Subsingleton.elim x 0

end TorsionFreeHomology

/-! ### Part 3: Finitely generated fundamental group of compact CW-complexes -/

section FinitelyGeneratedFundamentalGroup

/-- A homotopy class of paths in `Y` lies in a subset `S ⊆ Y` if it has a representative path
staying in `S`. -/
private def PathClassIn {Y : Type u} [TopologicalSpace Y] (S : Set Y) {a b : Y}
    (p : Path.Homotopic.Quotient a b) : Prop :=
  ∃ α : Path a b, (∀ t, α t ∈ S) ∧ ⟦α⟧ = p

private theorem pathClassIn_refl {Y : Type u} [TopologicalSpace Y] {S : Set Y} {a : Y}
    (ha : a ∈ S) : PathClassIn S (Path.Homotopic.Quotient.refl a) :=
  ⟨Path.refl a, fun _ ↦ ha, rfl⟩

private theorem pathClassIn_trans {Y : Type u} [TopologicalSpace Y] {S : Set Y} {a b c : Y}
    {p : Path.Homotopic.Quotient a b} {q : Path.Homotopic.Quotient b c}
    (hp : PathClassIn S p) (hq : PathClassIn S q) : PathClassIn S (p.trans q) := by
  rcases hp with ⟨α, hα, rfl⟩
  rcases hq with ⟨β, hβ, rfl⟩
  refine ⟨α.trans β, fun t ↦ ?_, rfl⟩
  rw [Path.trans_apply]
  split_ifs
  · exact hα _
  · exact hβ _

private theorem pathClassIn_symm {Y : Type u} [TopologicalSpace Y] {S : Set Y} {a b : Y}
    {p : Path.Homotopic.Quotient a b} (hp : PathClassIn S p) : PathClassIn S p.symm := by
  rcases hp with ⟨α, hα, rfl⟩
  exact ⟨α.symm, fun t ↦ hα (unitInterval.symm t), rfl⟩

private theorem pathClassIn_endpoints {Y : Type u} [TopologicalSpace Y] {S : Set Y} {a b : Y}
    {p : Path.Homotopic.Quotient a b} (hp : PathClassIn S p) : a ∈ S ∧ b ∈ S := by
  rcases hp with ⟨α, hα, _⟩
  exact ⟨α.source ▸ hα 0, α.target ▸ hα 1⟩

private theorem pathClassIn_joinedIn {Y : Type u} [TopologicalSpace Y] {S : Set Y} {a b : Y}
    {p : Path.Homotopic.Quotient a b} (hp : PathClassIn S p) : JoinedIn S a b := by
  rcases hp with ⟨α, hα, _⟩
  exact ⟨α, hα⟩

/-- Inductive predicate for homotopy classes of paths factored into pieces lying in `U` or `V`. -/
private inductive IsUVFactored {Y : Type u} [TopologicalSpace Y] (U V : Set Y) :
    ∀ {a b : Y}, Path.Homotopic.Quotient a b → Prop
  | refl (a : Y) : IsUVFactored U V (Path.Homotopic.Quotient.refl a)
  | ofU {a b : Y} (p : Path.Homotopic.Quotient a b) : PathClassIn U p → IsUVFactored U V p
  | ofV {a b : Y} (p : Path.Homotopic.Quotient a b) : PathClassIn V p → IsUVFactored U V p
  | trans {a b c : Y} {p : Path.Homotopic.Quotient a b} {q : Path.Homotopic.Quotient b c} :
      IsUVFactored U V p → IsUVFactored U V q → IsUVFactored U V (p.trans q)

/-- Inductive predicate for homotopy classes of paths between points of `U` factored into `U`-paths
and `V`-paths whose endpoints lie in `U ∩ V`. -/
private inductive GoodU {Y : Type u} [TopologicalSpace Y] (U V : Set Y) :
    ∀ {a b : Y}, Path.Homotopic.Quotient a b → Prop
  | ofU {a b : Y} (p : Path.Homotopic.Quotient a b) : PathClassIn U p → GoodU U V p
  | ofV {a b : Y} (p : Path.Homotopic.Quotient a b) :
      a ∈ U → b ∈ U → PathClassIn V p → GoodU U V p
  | trans {a b c : Y} {p : Path.Homotopic.Quotient a b} {q : Path.Homotopic.Quotient b c} :
      GoodU U V p → GoodU U V q → GoodU U V (p.trans q)

/-- Optional `V`-segment: either equality with `refl` or a `V`-path. -/
private def OptV {Y : Type u} [TopologicalSpace Y] (V : Set Y) {a b : Y}
    (p : Path.Homotopic.Quotient a b) : Prop :=
  (∃ h : a = b, p = h ▸ Path.Homotopic.Quotient.refl a) ∨ PathClassIn V p

private theorem optV_refl {Y : Type u} [TopologicalSpace Y] {V : Set Y} (a : Y) :
    OptV V (Path.Homotopic.Quotient.refl a) :=
  Or.inl ⟨rfl, rfl⟩

private theorem optV_trans_inV {Y : Type u} [TopologicalSpace Y] {V : Set Y} {a b c : Y}
    {p : Path.Homotopic.Quotient a b} {q : Path.Homotopic.Quotient b c}
    (hp : PathClassIn V p) (hq : OptV V q) : PathClassIn V (p.trans q) := by
  rcases hq with ⟨rfl, rfl⟩ | hqV
  · simpa using hp
  · exact pathClassIn_trans hp hqV

private theorem inV_trans_optV {Y : Type u} [TopologicalSpace Y] {V : Set Y} {a b c : Y}
    {p : Path.Homotopic.Quotient a b} {q : Path.Homotopic.Quotient b c}
    (hp : OptV V p) (hq : PathClassIn V q) : PathClassIn V (p.trans q) := by
  rcases hp with ⟨rfl, rfl⟩ | hpV
  · simpa using hq
  · exact pathClassIn_trans hpV hq

/-- Every `IsUVFactored` path between points of `U` satisfies `GoodU` (merging consecutive
`V`-segments). -/
private theorem goodU_of_isUVFactored {Y : Type u} [TopologicalSpace Y] {U V : Set Y}
    (hUV : U ∪ V = Set.univ) {a b : Y} {p : Path.Homotopic.Quotient a b}
    (hf : IsUVFactored U V p) (ha : a ∈ U) (hb : b ∈ U) : GoodU U V p := by
  have hmain : ∀ {x y : Y} {q : Path.Homotopic.Quotient x y}, IsUVFactored U V q →
      PathClassIn V q ∨
      ∃ (u v : Y) (_ : u ∈ U) (_ : v ∈ U)
        (p₁ : Path.Homotopic.Quotient x u) (m : Path.Homotopic.Quotient u v)
        (p₂ : Path.Homotopic.Quotient v y),
        OptV V p₁ ∧ GoodU U V m ∧ OptV V p₂ ∧ q = (p₁.trans m).trans p₂ := by
    intro x y q hq
    induction hq with
    | refl x =>
      have hx : x ∈ U ∨ x ∈ V := by
        have : x ∈ U ∪ V := by rw [hUV]; trivial
        exact this
      rcases hx with hxU | hxV
      · exact Or.inr ⟨x, x, hxU, hxU, .refl x, .refl x, .refl x, optV_refl x,
          GoodU.ofU _ (pathClassIn_refl hxU), optV_refl x, by simp⟩
      · exact Or.inl (pathClassIn_refl hxV)
    | @ofU x y p hp =>
      obtain ⟨hxU, hyU⟩ := pathClassIn_endpoints hp
      exact Or.inr ⟨x, y, hxU, hyU, .refl x, p, .refl y, optV_refl x, GoodU.ofU p hp,
        optV_refl y, by simp⟩
    | ofV p hp =>
      exact Or.inl hp
    | @trans x y z p q _ _ ihp ihq =>
      rcases ihp with hpV | ⟨u₁, v₁, hu₁, hv₁, p₁, m₁, p₂, hp₁, hm₁, hp₂, rfl⟩
      · rcases ihq with hqV | ⟨u₂, v₂, hu₂, hv₂, q₁, m₂, q₂, hq₁, hm₂, hq₂, rfl⟩
        · exact Or.inl (pathClassIn_trans hpV hqV)
        · refine Or.inr ⟨u₂, v₂, hu₂, hv₂, p.trans q₁, m₂, q₂,
            Or.inr (optV_trans_inV hpV hq₁), hm₂, hq₂, ?_⟩
          simp [Path.Homotopic.Quotient.trans_assoc]
      · rcases ihq with hqV | ⟨u₂, v₂, hu₂, hv₂, q₁, m₂, q₂, hq₁, hm₂, hq₂, rfl⟩
        · refine Or.inr ⟨u₁, v₁, hu₁, hv₁, p₁, m₁, p₂.trans q, hp₁, hm₁,
            Or.inr (inV_trans_optV hp₂ hqV), ?_⟩
          simp [Path.Homotopic.Quotient.trans_assoc]
        · have hmid : GoodU U V (p₂.trans q₁) ∨
              ∃ h : v₁ = u₂, p₂.trans q₁ = h ▸ Path.Homotopic.Quotient.refl v₁ := by
            rcases hp₂ with ⟨rfl, rfl⟩ | hp₂V
            · rcases hq₁ with ⟨rfl, rfl⟩ | hq₁V
              · exact Or.inr ⟨rfl, by simp⟩
              · exact Or.inl (GoodU.ofV _ hv₁ hu₂ (by simpa using hq₁V))
            · exact Or.inl (GoodU.ofV _ hv₁ hu₂ (optV_trans_inV hp₂V hq₁))
          rcases hmid with hmidG | ⟨rfl, hmidR⟩
          · refine Or.inr ⟨u₁, v₂, hu₁, hv₂, p₁, (m₁.trans (p₂.trans q₁)).trans m₂, q₂,
              hp₁, GoodU.trans (GoodU.trans hm₁ hmidG) hm₂, hq₂, ?_⟩
            simp [Path.Homotopic.Quotient.trans_assoc]
          · refine Or.inr ⟨u₁, v₂, hu₁, hv₂, p₁, m₁.trans m₂, q₂, hp₁, GoodU.trans hm₁ hm₂, hq₂, ?_⟩
            calc ((p₁.trans m₁).trans p₂).trans ((q₁.trans m₂).trans q₂)
                = ((p₁.trans m₁).trans ((p₂.trans q₁).trans m₂)).trans q₂ := by
                  simp [Path.Homotopic.Quotient.trans_assoc]
              _ = ((p₁.trans m₁).trans m₂).trans q₂ := by rw [hmidR]; simp
              _ = (p₁.trans (m₁.trans m₂)).trans q₂ := by
                  simp [Path.Homotopic.Quotient.trans_assoc]
  rcases hmain hf with hpV | ⟨u, v, hu, hv, p₁, m, p₂, hp₁, hm, hp₂, rfl⟩
  · exact GoodU.ofV p ha hb hpV
  · have hG1 : GoodU U V p₁ := by
      rcases hp₁ with ⟨rfl, rfl⟩ | h1V
      · exact GoodU.ofU _ (pathClassIn_refl ha)
      · exact GoodU.ofV _ ha hu h1V
    have hG2 : GoodU U V p₂ := by
      rcases hp₂ with ⟨rfl, rfl⟩ | h2V
      · exact GoodU.ofU _ (pathClassIn_refl hb)
      · exact GoodU.ofV _ hv hb h2V
    exact GoodU.trans (GoodU.trans hG1 hm) hG2

/-- Reversal reverses path concatenation in `Path.Homotopic.Quotient`. -/
private theorem quotient_symm_trans {Y : Type u} [TopologicalSpace Y] {a b c : Y}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  calc (p.trans q).symm
      = (p.trans q).symm.trans (Path.Homotopic.Quotient.refl a) := by simp
    _ = (p.trans q).symm.trans ((p.trans q).trans (q.symm.trans p.symm)) := by
        have h : (p.trans q).trans (q.symm.trans p.symm) = Path.Homotopic.Quotient.refl a := by
          rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc q,
            Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
            Path.Homotopic.Quotient.trans_symm]
        rw [h]
    _ = ((p.trans q).symm.trans (p.trans q)).trans (q.symm.trans p.symm) := by
        rw [← Path.Homotopic.Quotient.trans_assoc]
    _ = q.symm.trans p.symm := by
        rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Reversal of a constant path class is the constant path class. -/
private theorem quotient_refl_symm {Y : Type u} [TopologicalSpace Y] (a : Y) :
    (Path.Homotopic.Quotient.refl a).symm = Path.Homotopic.Quotient.refl a :=
  Quotient.sound (by rw [Path.refl_symm])

/-- Linear reparametrization of a path `γ` to the subinterval `[a, b] ⊆ I` (assuming `a ≤ b`). -/
private def pathSubinterval {Y : Type u} [TopologicalSpace Y] {x y : Y} (γ : Path x y)
    (a b : unitInterval) : Path (γ a) (γ b) where
  toFun t := γ ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    constructor
    · nlinarith [t.property.1, t.property.2, a.property.1, b.property.1]
    · nlinarith [t.property.1, t.property.2, a.property.2, b.property.2]⟩
  continuous_toFun := γ.continuous.comp <| Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  source' := by congr 1; apply Subtype.ext; simp
  target' := by congr 1; apply Subtype.ext; simp

/-- `pathSubinterval γ a c` is homotopic rel endpoints to
`(pathSubinterval γ a b).trans (pathSubinterval γ b c)`. -/
private theorem pathSubinterval_trans_homotopic {Y : Type u} [TopologicalSpace Y] {x y : Y}
    (γ : Path x y) (a b c : unitInterval) :
    Path.Homotopic ((pathSubinterval γ a b).trans (pathSubinterval γ b c))
      (pathSubinterval γ a c) := by
  let f₀ : unitInterval → ℝ := fun t ↦
    if (t : ℝ) ≤ 1 / 2 then (1 - 2 * (t : ℝ)) * (a : ℝ) + (2 * (t : ℝ)) * (b : ℝ)
    else (1 - (2 * (t : ℝ) - 1)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ)
  let f₁ : unitInterval → ℝ := fun t ↦ (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (c : ℝ)
  have hf₀_mem : ∀ t : unitInterval, f₀ t ∈ Set.Icc (0 : ℝ) 1 := fun ⟨t, ht0, ht1⟩ ↦ by
    dsimp only [f₀]
    split_ifs with h
    · constructor <;> nlinarith [a.property.1, a.property.2, b.property.1, b.property.2]
    · constructor <;> nlinarith [b.property.1, b.property.2, c.property.1, c.property.2]
  have hf₁_mem : ∀ t : unitInterval, f₁ t ∈ Set.Icc (0 : ℝ) 1 := fun ⟨t, ht0, ht1⟩ ↦ by
    dsimp only [f₁]
    constructor <;> nlinarith [a.property.1, a.property.2, c.property.1, c.property.2]
  have hf₀_cont : Continuous f₀ := by
    have h2t : Continuous (fun t : unitInterval ↦ 2 * (t : ℝ)) :=
      continuous_const.mul continuous_subtype_val
    have h2t1 : Continuous (fun t : unitInterval ↦ 2 * (t : ℝ) - 1) :=
      h2t.sub continuous_const
    refine Continuous.if_le
      (((continuous_const.sub h2t).mul continuous_const).add (h2t.mul continuous_const))
      (((continuous_const.sub h2t1).mul continuous_const).add (h2t1.mul continuous_const))
      continuous_subtype_val continuous_const
      fun t ht ↦ by simp only [ht]; ring
  have hf₁_cont : Continuous f₁ :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  let g : unitInterval × unitInterval → unitInterval := fun p ↦
    ⟨(1 - (p.1 : ℝ)) * f₀ p.2 + (p.1 : ℝ) * f₁ p.2, by
      have h0 := hf₀_mem p.2
      have h1 := hf₁_mem p.2
      constructor <;> nlinarith [p.1.property.1, p.1.property.2, h0.1, h0.2, h1.1, h1.2]⟩
  have hg_cont : Continuous g := Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hf₀_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hf₁_cont.comp continuous_snd))) _
  refine ⟨{
    toFun := fun p ↦ γ (g p)
    continuous_toFun := γ.continuous.comp hg_cont
    map_zero_left := fun t ↦ by
      change γ (g (0, t)) = ((pathSubinterval γ a b).trans (pathSubinterval γ b c)) t
      rw [Path.trans_apply]
      split_ifs with h
      · refine congrArg γ (Subtype.ext ?_)
        have ht : (t : ℝ) ≤ 1 / 2 := by simpa using h
        simp only [g, f₀, ht, ↓reduceIte]
        simp
      · refine congrArg γ (Subtype.ext ?_)
        have ht : ¬ (t : ℝ) ≤ 1 / 2 := by simpa using h
        simp only [g, f₀, ht, ↓reduceIte]
        simp
    map_one_left := fun t ↦ by
      exact congrArg γ (Subtype.ext (by simp [g, f₁]))
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl
      · change γ (g (s, 0)) = ((pathSubinterval γ a b).trans (pathSubinterval γ b c)) 0
        rw [Path.source]
        have hf0 : f₀ 0 = a := by simp [f₀]
        have hf1 : f₁ 0 = a := by simp [f₁]
        exact congrArg γ (Subtype.ext (by simp only [g, hf0, hf1]; ring))
      · change γ (g (s, 1)) = ((pathSubinterval γ a b).trans (pathSubinterval γ b c)) 1
        rw [Path.target]
        have hf0 : f₀ 1 = c := by
          dsimp only [f₀]
          split_ifs with h1
          · norm_num at h1
          · norm_num
        have hf1 : f₁ 1 = c := by simp [f₁]
        exact congrArg γ (Subtype.ext (by simp only [g, hf0, hf1]; ring)) }⟩

/-- Every path in a space covered by two open sets `U, V` satisfies `IsUVFactored U V`. -/
private theorem isUVFactored_of_openCover {Y : Type u} [TopologicalSpace Y] {U V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {a b : Y}
    (p : Path.Homotopic.Quotient a b) : IsUVFactored U V p := by
  refine Quotient.inductionOn p fun γ ↦ ?_
  let C : Fin 2 → Set unitInterval := fun i ↦ if i = 0 then γ ⁻¹' U else γ ⁻¹' V
  have hCo : ∀ i, IsOpen (C i) := fun i ↦ by
    fin_cases i
    · exact hU.preimage γ.continuous
    · exact hV.preimage γ.continuous
  have hCcov : (Set.univ : Set unitInterval) ⊆ ⋃ i, C i := fun t _ ↦ by
    have ht : γ t ∈ U ∪ V := by rw [hUV]; trivial
    rcases ht with htU | htV
    · exact Set.mem_iUnion.mpr ⟨0, htU⟩
    · exact Set.mem_iUnion.mpr ⟨1, htV⟩
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hCo hCcov
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδpos
  let pt (j : ℕ) (hj : j ≤ N + 1) : unitInterval :=
    ⟨(j : ℝ) / ((N + 1 : ℕ) : ℝ),
      div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg _),
      (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hj)⟩
  have hstep : ∀ (j : ℕ) (hj : j ≤ N + 1),
      IsUVFactored U V (⟦pathSubinterval γ 0 (pt j hj)⟧ :
        Path.Homotopic.Quotient (γ 0) (γ (pt j hj))) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : pt 0 hj = 0 := Subtype.ext (by simp [pt])
      have hconst : ∀ t : unitInterval, pathSubinterval γ 0 (pt 0 hj) t = γ 0 := fun t ↦
        congrArg γ (Subtype.ext (by simp [h0]))
      have hmem : γ 0 ∈ U ∨ γ 0 ∈ V := by
        have : γ 0 ∈ U ∪ V := by rw [hUV]; trivial
        exact this
      rcases hmem with hγU | hγV
      · exact IsUVFactored.ofU _
          ⟨pathSubinterval γ 0 (pt 0 hj), fun t ↦ by rw [hconst t]; exact hγU, rfl⟩
      · exact IsUVFactored.ofV _
          ⟨pathSubinterval γ 0 (pt 0 hj), fun t ↦ by rw [hconst t]; exact hγV, rfl⟩
    | succ j ih =>
      intro hj
      have hj' : j ≤ N + 1 := Nat.le_of_succ_le hj
      have hIH := ih hj'
      have hseg : IsUVFactored U V (⟦pathSubinterval γ (pt j hj') (pt (j + 1) hj)⟧ :
          Path.Homotopic.Quotient (γ (pt j hj')) (γ (pt (j + 1) hj))) := by
        obtain ⟨i, hi⟩ := hδ (pt j hj') trivial
        have hsub : ∀ t : unitInterval,
            (⟨(1 - (t : ℝ)) * (pt j hj' : ℝ) + (t : ℝ) * (pt (j + 1) hj : ℝ), by
              constructor
              · nlinarith [t.property.1, t.property.2,
                  (pt j hj').property.1, (pt (j + 1) hj).property.1]
              · nlinarith [t.property.1, t.property.2,
                  (pt j hj').property.2, (pt (j + 1) hj).property.2]⟩ :
              unitInterval) ∈ Metric.ball (pt j hj') δ := by
          intro t
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          have hdiff : ((1 - (t : ℝ)) * (pt j hj' : ℝ) + (t : ℝ) * (pt (j + 1) hj : ℝ)) -
              (pt j hj' : ℝ) = (t : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) := by
            simp only [pt, Nat.cast_add, Nat.cast_one]
            ring
          rw [hdiff, abs_of_nonneg (mul_nonneg t.property.1 (by positivity))]
          have hle : (t : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
            nlinarith [t.property.2, show (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) by positivity]
          have hN' : 1 / ((N + 1 : ℕ) : ℝ) < δ := by simpa [Nat.cast_add, Nat.cast_one] using hN
          linarith
        fin_cases i
        · exact IsUVFactored.ofU _ ⟨pathSubinterval γ (pt j hj') (pt (j + 1) hj),
            fun t ↦ hi (hsub t), rfl⟩
        · exact IsUVFactored.ofV _ ⟨pathSubinterval γ (pt j hj') (pt (j + 1) hj),
            fun t ↦ hi (hsub t), rfl⟩
      have htrans := IsUVFactored.trans hIH hseg
      have heq : Path.Homotopic.Quotient.trans
          (⟦pathSubinterval γ 0 (pt j hj')⟧ :
            Path.Homotopic.Quotient (γ 0) (γ (pt j hj')))
          (⟦pathSubinterval γ (pt j hj') (pt (j + 1) hj)⟧ :
            Path.Homotopic.Quotient (γ (pt j hj')) (γ (pt (j + 1) hj))) =
          (⟦pathSubinterval γ 0 (pt (j + 1) hj)⟧ :
            Path.Homotopic.Quotient (γ 0) (γ (pt (j + 1) hj))) :=
        Quotient.sound (pathSubinterval_trans_homotopic γ 0 (pt j hj') (pt (j + 1) hj))
      rwa [heq] at htrans
  have hfull := hstep (N + 1) le_rfl
  have h1 : pt (N + 1) le_rfl = 1 := Subtype.ext (div_self (by positivity))
  have ha' : a = γ 0 := γ.source.symm
  have hb' : b = γ (pt (N + 1) le_rfl) := by rw [h1, γ.target]
  have hfinal : (⟦γ⟧ : Path.Homotopic.Quotient a b) =
      Path.Homotopic.Quotient.cast
        (⟦pathSubinterval γ 0 (pt (N + 1) le_rfl)⟧ :
          Path.Homotopic.Quotient (γ 0) (γ (pt (N + 1) le_rfl))) ha' hb' := by
    apply Quotient.sound
    refine ⟨(Path.Homotopy.refl γ).cast rfl ?_⟩
    ext t
    simp [pathSubinterval, h1]
  have hcast : ∀ {a' b' : Y} (ha : a = a') (hb : b = b') (q : Path.Homotopic.Quotient a' b'),
      IsUVFactored U V q → IsUVFactored U V (q.cast ha hb) := by
    rintro a' b' rfl rfl q hq
    simpa [Path.Homotopic.Quotient.cast_rfl_rfl] using hq
  rw [hfinal]
  exact hcast ha' hb' _ hfull

/-- Pushing a path class in `U` into `Y` via `incl : U → Y` gives `PathClassIn U`, and conversely
every loop in `Y` with `PathClassIn U` lies in the range of `FundamentalGroup.map incl`. -/
private theorem mem_range_map_incl_of_pathClassIn {Y : Type u} [TopologicalSpace Y] {U : Set Y}
    {u₀ : U} {p : Path.Homotopic.Quotient u₀.val u₀.val} (hp : PathClassIn U p) :
    (End.of p : FundamentalGroup Y u₀.val) ∈
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀).range := by
  rcases hp with ⟨α, hα, rfl⟩
  let αU : Path u₀ u₀ :=
    { toFun := fun t ↦ ⟨α t, hα t⟩
      continuous_toFun := α.continuous.subtype_mk hα
      source' := Subtype.ext α.source
      target' := Subtype.ext α.target }
  refine ⟨End.of ⟦αU⟧, ?_⟩
  apply congrArg End.of
  apply Quotient.sound
  exact ⟨Path.Homotopy.refl α⟩

/-- Every point of a strong deformation retract `U = {ca.center}ᶜ` has finitely generated
fundamental group if every point of `A` does. -/
private theorem cellAttach_punctured_fg_pi1 {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} {k : ℕ} (ca : CellAttach Y A (k + 1))
    (hA : ∀ a : A, Group.FG (FundamentalGroup A a)) :
    ∀ u : ({ca.center}ᶜ : Set Y), Group.FG (FundamentalGroup ({ca.center}ᶜ : Set Y) u) := by
  let ⟨H, h0, h1, hfix⟩ := ca.puncturedStrongDeformationRetract
  let incl : C(A, ({ca.center}ᶜ : Set Y)) :=
    ⟨fun a ↦ ⟨a.val, fun hc ↦ ca.center_mem_compl (hc ▸ a.property)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hA_image_fg : ∀ a : A, Group.FG (FundamentalGroup ({ca.center}ᶜ : Set Y) (incl a)) := by
    intro a
    have : Group.FG (FundamentalGroup A a) := hA a
    refine Group.fg_of_surjective (f := FundamentalGroup.map incl a) ?_
    rintro ⟨p⟩
    refine Quotient.inductionOn p fun γ ↦ ?_
    let γA : Path a a :=
      { toFun := fun t ↦ ⟨(H (1, γ t)).val, h1 (γ t)⟩
        continuous_toFun :=
          (continuous_subtype_val.comp
            (H.continuous.comp (continuous_const.prodMk γ.continuous))).subtype_mk _
        source' := Subtype.ext (by
          change (H (1, γ 0)).val = a.val
          rw [γ.source]
          exact congrArg Subtype.val (hfix 1 (incl a) a.property))
        target' := Subtype.ext (by
          change (H (1, γ 1)).val = a.val
          rw [γ.target]
          exact congrArg Subtype.val (hfix 1 (incl a) a.property)) }
    refine ⟨End.of ⟦γA⟧, ?_⟩
    apply congrArg End.of
    apply Quotient.sound
    refine ⟨{
      toFun := fun q ↦ H (unitInterval.symm q.1, γ q.2)
      continuous_toFun := H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (γ.continuous.comp continuous_snd))
      map_zero_left := fun t ↦ by apply Subtype.ext; simp [incl, γA]
      map_one_left := fun t ↦ by simpa using h0 (γ t)
      prop' := fun s t ht ↦ by
        rcases ht with rfl | rfl
        · simpa [γ.source, incl, γA] using hfix (unitInterval.symm s) (incl a) a.property
        · simpa [γ.target, incl, γA] using hfix (unitInterval.symm s) (incl a) a.property }⟩
  intro u
  let a : A := ⟨(H (1, u)).val, h1 u⟩
  let τ : Path u (incl a) :=
    { toFun := fun t ↦ H (t, u)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := h0 u
      target' := Subtype.ext rfl }
  have : Group.FG (FundamentalGroup ({ca.center}ᶜ : Set Y) (incl a)) := hA_image_fg a
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).symm
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- `0`-cell case of `cellAttach_finitelyGeneratedFundamentalGroup`. -/
private theorem cellAttach_fg_pi1_zero {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} (ca : CellAttach Y A 0)
    (hA : ∀ a : A, Group.FG (FundamentalGroup A a)) :
    ∀ y : Y, Group.FG (FundamentalGroup Y y) := by
  intro y
  have hVeq : Aᶜ = {ca.center} := ca.compl_eq_singleton_zero
  have hAo : IsOpen A := by
    have hVc : IsClosed Aᶜ := by rw [hVeq]; exact isClosed_singleton
    simpa using hVc.isOpen_compl
  by_cases hyA : y ∈ A
  · have : Group.FG (FundamentalGroup A ⟨y, hyA⟩) := hA ⟨y, hyA⟩
    refine Group.fg_of_surjective
      (f := FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨y, hyA⟩) ?_
    rintro ⟨p⟩
    refine Quotient.inductionOn p fun γ ↦ ?_
    have hγA : ∀ t, γ t ∈ A := fun t ↦ by
      have hpre : IsClopen (γ ⁻¹' A) :=
        ⟨ca.isClosed_A.preimage γ.continuous, hAo.preimage γ.continuous⟩
      have h0 : (0 : unitInterval) ∈ γ ⁻¹' A := by simpa [γ.source] using hyA
      have huniv : γ ⁻¹' A = Set.univ := hpre.eq_univ ⟨0, h0⟩
      have ht : t ∈ γ ⁻¹' A := by rw [huniv]; trivial
      exact ht
    exact mem_range_map_incl_of_pathClassIn (u₀ := ⟨y, hyA⟩) ⟨γ, hγA, rfl⟩
  · have hyc : y = ca.center := by
      have hmem : y ∈ Aᶜ := hyA
      rwa [hVeq, Set.mem_singleton_iff] at hmem
    have : Subsingleton (FundamentalGroup Y y) := by
      refine ⟨fun ⟨p⟩ ⟨q⟩ ↦ ?_⟩
      refine Quotient.inductionOn₂ p q fun α β ↦ ?_
      have hconst : ∀ γ : Path y y, ∀ t, γ t = y := fun γ t ↦ by
        have hclop : IsClopen ({y} : Set Y) :=
          ⟨isClosed_singleton, by rw [hyc, ← hVeq]; exact ca.isClosed_A.isOpen_compl⟩
        have hpre : IsClopen (γ ⁻¹' {y}) :=
          ⟨hclop.1.preimage γ.continuous, hclop.2.preimage γ.continuous⟩
        have huniv : γ ⁻¹' {y} = Set.univ := hpre.eq_univ ⟨0, by simp [γ.source]⟩
        have ht : t ∈ γ ⁻¹' {y} := by rw [huniv]; trivial
        exact ht
      apply congrArg End.of
      apply Quotient.sound
      exact ⟨(Path.Homotopy.refl α).cast rfl (by ext t; rw [hconst α t, hconst β t])⟩
    exact Group.fg_def.mpr ((Subgroup.fg_iff _).mpr ⟨∅, by
      rw [eq_top_iff]
      intro g _
      rw [Subsingleton.elim g 1]
      exact Subgroup.one_mem _, Set.finite_empty⟩)

/-- `d ≥ 2` case of `cellAttach_finitelyGeneratedFundamentalGroup`. -/
private theorem cellAttach_fg_pi1_ge_two {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} {k : ℕ} (ca : CellAttach Y A (k + 2))
    (hA : ∀ a : A, Group.FG (FundamentalGroup A a)) :
    ∀ y : Y, Group.FG (FundamentalGroup Y y) := by
  let U : Set Y := {ca.center}ᶜ
  let V : Set Y := Aᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : IsOpen V := ca.isClosed_A.isOpen_compl
  have hUV : U ∪ V = Set.univ := by
    ext y
    simp only [Set.mem_union, U, V, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    by_cases hy : y = ca.center
    · subst hy; exact Or.inr ca.center_mem_compl
    · exact Or.inl hy
  have : ContractibleSpace (V : Set Y) := ca.openCell_contractible
  have : SimplyConnectedSpace (V : Set Y) := SimplyConnectedSpace.ofContractible _
  have : PathConnectedSpace (EuclSphere (k + 1)) := euclSphere_pathConnected k
  have : PathConnectedSpace (U ∩ V : Set Y) := by
    have hpc1 : PathConnectedSpace (Metric.sphere (0 : Fin (k + 2) → ℝ) 1) :=
      (piSphereHomeomorphEuclSphere (k + 1)).symm.surjective.pathConnectedSpace
        (piSphereHomeomorphEuclSphere (k + 1)).symm.continuous
    have hpc2 : PathConnectedSpace
        {v : Metric.ball (0 : Fin (k + 2) → ℝ) 1 // v.val ≠ 0} :=
      pathConnectedSpace_of_homotopyEquiv (puncturedBallHomotopyEquivSphere (k + 1))
    exact ca.interHomeomorphPuncturedBall.symm.surjective.pathConnectedSpace
      ca.interHomeomorphPuncturedBall.symm.continuous
  have hU_fg : ∀ u : (U : Set Y), Group.FG (FundamentalGroup (U : Set Y) u) :=
    cellAttach_punctured_fg_pi1 ca hA
  have hGoodU_inU : ∀ {a b : Y} {p : Path.Homotopic.Quotient a b},
      GoodU U V p → PathClassIn U p := by
    intro a b p hG
    induction hG with
    | ofU p hp => exact hp
    | @ofV a b p haU hbU hpV =>
      rcases hpV with ⟨α, hαV, rfl⟩
      have haV : a ∈ V := α.source ▸ hαV 0
      have hbV : b ∈ V := α.target ▸ hαV 1
      obtain ⟨βUV⟩ := PathConnectedSpace.joined
        (⟨a, haU, haV⟩ : (U ∩ V : Set Y)) ⟨b, hbU, hbV⟩
      let αV : Path (⟨a, haV⟩ : (V : Set Y)) ⟨b, hbV⟩ :=
        ⟨⟨fun t ↦ ⟨α t, hαV t⟩, α.continuous.subtype_mk hαV⟩,
          Subtype.ext α.source, Subtype.ext α.target⟩
      let βV : Path (⟨a, haV⟩ : (V : Set Y)) ⟨b, hbV⟩ :=
        ⟨⟨fun t ↦ ⟨(βUV t).val, (βUV t).property.2⟩,
          (continuous_subtype_val.comp βUV.continuous).subtype_mk _⟩,
          Subtype.ext (congrArg (fun p : (U ∩ V : Set Y) ↦ p.val) βUV.source),
          Subtype.ext (congrArg (fun p : (U ∩ V : Set Y) ↦ p.val) βUV.target)⟩
      obtain ⟨Hv⟩ := SimplyConnectedSpace.paths_homotopic αV βV
      let βY : Path a b := βUV.map continuous_subtype_val
      refine ⟨βY, fun t ↦ (βUV t).property.1, ?_⟩
      apply Quotient.sound
      let Hαβ : Path.Homotopy α βY :=
        { toFun := fun q ↦ (Hv q).val
          continuous_toFun := continuous_subtype_val.comp Hv.continuous
          map_zero_left := fun t ↦ congrArg Subtype.val (Hv.map_zero_left t)
          map_one_left := fun t ↦ congrArg Subtype.val (Hv.map_one_left t)
          prop' := fun s t ht ↦ congrArg Subtype.val (Hv.prop' s t ht) }
      exact ⟨Hαβ.symm⟩
    | trans _ _ ih1 ih2 => exact pathClassIn_trans ih1 ih2
  have hFG_in_U : ∀ u : (U : Set Y), Group.FG (FundamentalGroup Y u.val) := fun u ↦ by
    have := hU_fg u
    refine Group.fg_of_surjective
      (f := FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u) ?_
    rintro ⟨p⟩
    have hf := isUVFactored_of_openCover hU hV hUV p
    have hG := goodU_of_isUVFactored hUV hf u.property u.property
    exact mem_range_map_incl_of_pathClassIn (u₀ := u) (hGoodU_inU hG)
  intro y
  by_cases hyU : y ∈ U
  · exact hFG_in_U ⟨y, hyU⟩
  · have hyV : y ∈ V := by
      have : y ∈ U ∪ V := by rw [hUV]; trivial
      exact this.resolve_left hyU
    let p₀ : (U ∩ V : Set Y) := Classical.arbitrary _
    obtain ⟨γV⟩ := PathConnectedSpace.joined (⟨y, hyV⟩ : (V : Set Y)) ⟨p₀.val, p₀.property.2⟩
    let γY : Path y p₀.val := γV.map continuous_subtype_val
    have : Group.FG (FundamentalGroup Y p₀.val) := hFG_in_U ⟨p₀.val, p₀.property.1⟩
    let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath γY).symm
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- Subcase 2a of attaching a `1`-cell: when both ends `aNeg, aPos ∈ U ∩ V` lie in the same path
component of `U`, `π₁(Y, aNeg)` is generated by the image of `π₁(U, aNeg)` and one extra loop. -/
private theorem fg_pi1_one_same_comp {Y : Type u} [TopologicalSpace Y] {U V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (aNeg aPos : (U ∩ V : Set Y)) (τ : Path aNeg.val aPos.val)
    (hU_fg_neg : Group.FG (FundamentalGroup (U : Set Y) ⟨aNeg.val, aNeg.property.1⟩))
    (hJoin : JoinedIn U aNeg.val aPos.val)
    (hJoinU : ∀ z : (U ∩ V : Set Y), JoinedIn U aNeg.val z.val)
    (hV_classify : ∀ {x z : Y} (_ : x ∈ U) (_ : z ∈ U) {p : Path.Homotopic.Quotient x z},
      PathClassIn V p →
      PathClassIn U p ∨
      (∃ (q₁ : Path.Homotopic.Quotient x aNeg.val) (q₂ : Path.Homotopic.Quotient aPos.val z),
        PathClassIn U q₁ ∧ PathClassIn U q₂ ∧
        p = (q₁.trans (⟦τ⟧ : Path.Homotopic.Quotient aNeg.val aPos.val)).trans q₂) ∨
      (∃ (q₁ : Path.Homotopic.Quotient x aPos.val) (q₂ : Path.Homotopic.Quotient aNeg.val z),
        PathClassIn U q₁ ∧ PathClassIn U q₂ ∧
        p = (q₁.trans (Path.Homotopic.Quotient.symm
          (⟦τ⟧ : Path.Homotopic.Quotient aNeg.val aPos.val))).trans q₂)) :
    Group.FG (FundamentalGroup Y aNeg.val) := by
  let inclU : C((U : Set Y), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let uNeg : (U : Set Y) := ⟨aNeg.val, aNeg.property.1⟩
  let qτ : Path.Homotopic.Quotient aNeg.val aPos.val := ⟦τ⟧
  have : Group.FG (FundamentalGroup (U : Set Y) uNeg) := hU_fg_neg
  have hG1_fg : (FundamentalGroup.map inclU uNeg).range.FG := by
    rw [← Group.fg_iff_subgroup_fg]
    exact Group.fg_of_surjective (f := (FundamentalGroup.map inclU uNeg).rangeRestrict)
      (MonoidHom.rangeRestrict_surjective _)
  obtain ⟨sPath, hsPathU⟩ := hJoin.symm
  let qS : Path.Homotopic.Quotient aPos.val aNeg.val := ⟦sPath⟧
  let g₀ : FundamentalGroup Y aNeg.val := End.of (qτ.trans qS)
  let G : Subgroup (FundamentalGroup Y aNeg.val) :=
    (FundamentalGroup.map inclU uNeg).range ⊔ Subgroup.closure {g₀}
  have hG_fg : G.FG :=
    Subgroup.FG.sup hG1_fg ((Subgroup.fg_iff _).mpr ⟨{g₀}, rfl, Set.finite_singleton g₀⟩)
  have hmem_inU : ∀ p : Path.Homotopic.Quotient aNeg.val aNeg.val,
      PathClassIn U p → (End.of p : FundamentalGroup Y aNeg.val) ∈ G := fun p hp ↦
    Subgroup.mem_sup_left (mem_range_map_incl_of_pathClassIn (u₀ := uNeg) hp)
  have hg₀_mem : g₀ ∈ G :=
    Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton g₀))
  have hEnd_trans : ∀ (p q : Path.Homotopic.Quotient aNeg.val aNeg.val),
      (End.of p : FundamentalGroup Y aNeg.val) ∈ G →
      (End.of q : FundamentalGroup Y aNeg.val) ∈ G →
      (End.of (p.trans q) : FundamentalGroup Y aNeg.val) ∈ G := fun p q hp hq ↦ by
    have : (End.of (p.trans q) : FundamentalGroup Y aNeg.val) = End.of q * End.of p := rfl
    rw [this]
    exact G.mul_mem hq hp
  have hInd : ∀ {x z : Y} {p : Path.Homotopic.Quotient x z}, GoodU U V p →
      JoinedIn U aNeg.val x →
      JoinedIn U aNeg.val z ∧
      ∀ (c₁ : Path.Homotopic.Quotient aNeg.val x) (c₂ : Path.Homotopic.Quotient aNeg.val z),
        PathClassIn U c₁ → PathClassIn U c₂ →
        (End.of ((c₁.trans p).trans c₂.symm) : FundamentalGroup Y aNeg.val) ∈ G := by
    intro x z p hG
    induction hG with
    | ofU p hp =>
      intro hx
      refine ⟨hx.trans (pathClassIn_joinedIn hp), fun c₁ c₂ hc₁ hc₂ ↦
        hmem_inU _ (pathClassIn_trans (pathClassIn_trans hc₁ hp) (pathClassIn_symm hc₂))⟩
    | @ofV x z p hxU hzU hpV =>
      intro _
      have hz : JoinedIn U aNeg.val z :=
        hJoinU ⟨z, hzU, (pathClassIn_endpoints hpV).2⟩
      refine ⟨hz, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
      rcases hV_classify hxU hzU hpV with
        hpU | ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, rfl⟩
      · exact hmem_inU _
          (pathClassIn_trans (pathClassIn_trans hc₁ hpU) (pathClassIn_symm hc₂))
      · have heq : ((c₁.trans ((q₁.trans qτ).trans q₂)).trans c₂.symm) =
            ((c₁.trans q₁).trans (qτ.trans qS)).trans ((qS.symm.trans q₂).trans c₂.symm) := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
          have hcan : qS.trans (qS.symm.trans (q₂.trans c₂.symm)) = q₂.trans c₂.symm := by
            rw [← Path.Homotopic.Quotient.trans_assoc,
              Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
          rw [hcan]
        rw [heq]
        refine hEnd_trans _ _ (hEnd_trans _ _
          (hmem_inU _ (pathClassIn_trans hc₁ hq₁)) hg₀_mem)
          (hmem_inU _ (pathClassIn_trans (pathClassIn_trans
            (pathClassIn_symm ⟨sPath, hsPathU, rfl⟩) hq₂) (pathClassIn_symm hc₂)))
      · have heq : ((c₁.trans ((q₁.trans qτ.symm).trans q₂)).trans c₂.symm) =
            (((c₁.trans q₁).trans qS).trans ((qτ.trans qS).symm)).trans
              (q₂.trans c₂.symm) := by
          rw [quotient_symm_trans qτ qS]
          simp only [Path.Homotopic.Quotient.trans_assoc]
          have hcan : qS.trans (qS.symm.trans (qτ.symm.trans (q₂.trans c₂.symm))) =
              qτ.symm.trans (q₂.trans c₂.symm) := by
            rw [← Path.Homotopic.Quotient.trans_assoc,
              Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
          rw [hcan]
        rw [heq]
        have hg₀_inv : (End.of ((qτ.trans qS).symm) : FundamentalGroup Y aNeg.val) ∈ G :=
          G.inv_mem hg₀_mem
        refine hEnd_trans _ _ (hEnd_trans _ _
          (hmem_inU _ (pathClassIn_trans (pathClassIn_trans hc₁ hq₁) ⟨sPath, hsPathU, rfl⟩))
          hg₀_inv)
          (hmem_inU _ (pathClassIn_trans hq₂ (pathClassIn_symm hc₂)))
    | @trans x y z p q _ _ ihp ihq =>
      intro hx
      obtain ⟨hy, hpmem⟩ := ihp hx
      obtain ⟨hz, hqmem⟩ := ihq hy
      refine ⟨hz, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
      obtain ⟨δ, hδU⟩ := hy
      let qδ : Path.Homotopic.Quotient aNeg.val y := ⟦δ⟧
      have heq : (c₁.trans (p.trans q)).trans c₂.symm =
          ((c₁.trans p).trans qδ.symm).trans ((qδ.trans q).trans c₂.symm) := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
        have hcan : qδ.symm.trans (qδ.trans (q.trans c₂.symm)) = q.trans c₂.symm := by
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans]
        rw [hcan]
      rw [heq]
      exact hEnd_trans _ _ (hpmem c₁ qδ hc₁ ⟨δ, hδU, rfl⟩)
        (hqmem qδ c₂ ⟨δ, hδU, rfl⟩ hc₂)
  have htop : G = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p⟩ _
    have hf := isUVFactored_of_openCover hU hV hUV p
    have hG := goodU_of_isUVFactored hUV hf aNeg.property.1 aNeg.property.1
    have hmem := (hInd hG (JoinedIn.refl aNeg.property.1)).2
      (.refl aNeg.val) (.refl aNeg.val)
      (pathClassIn_refl aNeg.property.1) (pathClassIn_refl aNeg.property.1)
    simpa [quotient_refl_symm] using hmem
  rw [Group.fg_def, ← htop]
  exact hG_fg

/-- Subcase 2b of attaching a `1`-cell: when `aNeg` and `aPos` lie in different path components of
`U`, `π₁(Y, aNeg)` is generated by the image of `π₁(U, aNeg)` and the `τ`-conjugate of the image of
`π₁(U, aPos)`. -/
private theorem fg_pi1_one_diff_comp {Y : Type u} [TopologicalSpace Y] {U V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (aNeg aPos : (U ∩ V : Set Y)) (τ : Path aNeg.val aPos.val)
    (hU_fg_neg : Group.FG (FundamentalGroup (U : Set Y) ⟨aNeg.val, aNeg.property.1⟩))
    (hU_fg_pos : Group.FG (FundamentalGroup (U : Set Y) ⟨aPos.val, aPos.property.1⟩))
    (hJoin : ¬ JoinedIn U aNeg.val aPos.val)
    (hJoinUV : ∀ z : (U ∩ V : Set Y), JoinedIn U aNeg.val z.val ∨ JoinedIn U aPos.val z.val)
    (hV_classify : ∀ {x z : Y} (_ : x ∈ U) (_ : z ∈ U) {p : Path.Homotopic.Quotient x z},
      PathClassIn V p →
      PathClassIn U p ∨
      (∃ (q₁ : Path.Homotopic.Quotient x aNeg.val) (q₂ : Path.Homotopic.Quotient aPos.val z),
        PathClassIn U q₁ ∧ PathClassIn U q₂ ∧
        p = (q₁.trans (⟦τ⟧ : Path.Homotopic.Quotient aNeg.val aPos.val)).trans q₂) ∨
      (∃ (q₁ : Path.Homotopic.Quotient x aPos.val) (q₂ : Path.Homotopic.Quotient aNeg.val z),
        PathClassIn U q₁ ∧ PathClassIn U q₂ ∧
        p = (q₁.trans (Path.Homotopic.Quotient.symm
          (⟦τ⟧ : Path.Homotopic.Quotient aNeg.val aPos.val))).trans q₂)) :
    Group.FG (FundamentalGroup Y aNeg.val) := by
  let inclU : C((U : Set Y), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let uNeg : (U : Set Y) := ⟨aNeg.val, aNeg.property.1⟩
  let uPos : (U : Set Y) := ⟨aPos.val, aPos.property.1⟩
  let qτ : Path.Homotopic.Quotient aNeg.val aPos.val := ⟦τ⟧
  have : Group.FG (FundamentalGroup (U : Set Y) uNeg) := hU_fg_neg
  have : Group.FG (FundamentalGroup (U : Set Y) uPos) := hU_fg_pos
  have hG1_fg : (FundamentalGroup.map inclU uNeg).range.FG := by
    rw [← Group.fg_iff_subgroup_fg]
    exact Group.fg_of_surjective (f := (FundamentalGroup.map inclU uNeg).rangeRestrict)
      (MonoidHom.rangeRestrict_surjective _)
  let conjPos : FundamentalGroup (U : Set Y) uPos →* FundamentalGroup Y aNeg.val :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).symm.toMonoidHom.comp
      (FundamentalGroup.map inclU uPos)
  have hG2_fg : conjPos.range.FG := by
    rw [← Group.fg_iff_subgroup_fg]
    exact Group.fg_of_surjective (f := conjPos.rangeRestrict)
      (MonoidHom.rangeRestrict_surjective _)
  let G : Subgroup (FundamentalGroup Y aNeg.val) :=
    (FundamentalGroup.map inclU uNeg).range ⊔ conjPos.range
  have hG_fg : G.FG := Subgroup.FG.sup hG1_fg hG2_fg
  have hmem1 : ∀ p : Path.Homotopic.Quotient aNeg.val aNeg.val,
      PathClassIn U p → (End.of p : FundamentalGroup Y aNeg.val) ∈ G := fun p hp ↦
    Subgroup.mem_sup_left (mem_range_map_incl_of_pathClassIn (u₀ := uNeg) hp)
  have hmem2 : ∀ p : Path.Homotopic.Quotient aPos.val aPos.val,
      PathClassIn U p →
      (End.of ((qτ.trans p).trans qτ.symm) : FundamentalGroup Y aNeg.val) ∈ G := by
    intro p hp
    obtain ⟨g, hg⟩ := mem_range_map_incl_of_pathClassIn (u₀ := uPos) hp
    refine Subgroup.mem_sup_right ⟨g, ?_⟩
    change (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).symm
      (FundamentalGroup.map inclU uPos g) = End.of ((qτ.trans p).trans qτ.symm)
    rw [hg]
    apply congrArg End.of
    exact (Path.Homotopic.Quotient.trans_assoc qτ p qτ.symm).symm
  have hEnd_trans : ∀ (p q : Path.Homotopic.Quotient aNeg.val aNeg.val),
      (End.of p : FundamentalGroup Y aNeg.val) ∈ G →
      (End.of q : FundamentalGroup Y aNeg.val) ∈ G →
      (End.of (p.trans q) : FundamentalGroup Y aNeg.val) ∈ G := fun p q hp hq ↦ by
    have : (End.of (p.trans q) : FundamentalGroup Y aNeg.val) = End.of q * End.of p := rfl
    rw [this]
    exact G.mul_mem hq hp
  let IsConn {x : Y} (c : Path.Homotopic.Quotient aNeg.val x) : Prop :=
    PathClassIn U c ∨
    ∃ u : Path.Homotopic.Quotient aPos.val x, PathClassIn U u ∧ c = qτ.trans u
  have hUstep : ∀ {x z : Y} (p : Path.Homotopic.Quotient x z)
      (c₁ : Path.Homotopic.Quotient aNeg.val x) (c₂ : Path.Homotopic.Quotient aNeg.val z),
      PathClassIn U p → IsConn c₁ → IsConn c₂ →
      (End.of ((c₁.trans p).trans c₂.symm) : FundamentalGroup Y aNeg.val) ∈ G := by
    intro x z p c₁ c₂ hp hc₁ hc₂
    have hxz : JoinedIn U x z := pathClassIn_joinedIn hp
    rcases hc₁ with hc₁U | ⟨u₁, hu₁, rfl⟩
    · rcases hc₂ with hc₂U | ⟨u₂, hu₂, rfl⟩
      · exact hmem1 _
          (pathClassIn_trans (pathClassIn_trans hc₁U hp) (pathClassIn_symm hc₂U))
      · exfalso
        exact hJoin (((pathClassIn_joinedIn hc₁U).trans hxz).trans
          (pathClassIn_joinedIn hu₂).symm)
    · rcases hc₂ with hc₂U | ⟨u₂, hu₂, rfl⟩
      · exfalso
        exact hJoin ((pathClassIn_joinedIn hc₂U).trans
          (hxz.symm.trans (pathClassIn_joinedIn hu₁).symm))
      · have heq : ((qτ.trans u₁).trans p).trans (qτ.trans u₂).symm =
            (qτ.trans ((u₁.trans p).trans u₂.symm)).trans qτ.symm := by
          rw [quotient_symm_trans qτ u₂]
          simp [Path.Homotopic.Quotient.trans_assoc]
        rw [heq]
        exact hmem2 _
          (pathClassIn_trans (pathClassIn_trans hu₁ hp) (pathClassIn_symm hu₂))
  have hInd : ∀ {x z : Y} {p : Path.Homotopic.Quotient x z}, GoodU U V p →
      (JoinedIn U aNeg.val x ∨ JoinedIn U aPos.val x) →
      (JoinedIn U aNeg.val z ∨ JoinedIn U aPos.val z) ∧
      ∀ (c₁ : Path.Homotopic.Quotient aNeg.val x) (c₂ : Path.Homotopic.Quotient aNeg.val z),
        IsConn c₁ → IsConn c₂ →
        (End.of ((c₁.trans p).trans c₂.symm) : FundamentalGroup Y aNeg.val) ∈ G := by
    intro x z p hG
    induction hG with
    | @ofU x z p hp =>
      intro hx
      have hxz : JoinedIn U x z := pathClassIn_joinedIn hp
      exact ⟨hx.imp (fun h ↦ h.trans hxz) (fun h ↦ h.trans hxz),
        fun c₁ c₂ hc₁ hc₂ ↦ hUstep p c₁ c₂ hp hc₁ hc₂⟩
    | @ofV x z p hxU hzU hpV =>
      intro _
      have hz := hJoinUV ⟨z, hzU, (pathClassIn_endpoints hpV).2⟩
      refine ⟨hz, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
      rcases hV_classify hxU hzU hpV with
        hpU | ⟨q₁, q₂, hq₁, hq₂, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, rfl⟩
      · exact hUstep p c₁ c₂ hpU hc₁ hc₂
      · rcases hc₁ with hc₁U | ⟨u₁, hu₁, rfl⟩
        · rcases hc₂ with hc₂U | ⟨u₂, hu₂, rfl⟩
          · exfalso
            exact hJoin ((pathClassIn_joinedIn hc₂U).trans (pathClassIn_joinedIn hq₂).symm)
          · have heq : (c₁.trans ((q₁.trans qτ).trans q₂)).trans (qτ.trans u₂).symm =
                (c₁.trans q₁).trans ((qτ.trans (q₂.trans u₂.symm)).trans qτ.symm) := by
              rw [quotient_symm_trans qτ u₂]
              simp [Path.Homotopic.Quotient.trans_assoc]
            rw [heq]
            exact hEnd_trans _ _ (hmem1 _ (pathClassIn_trans hc₁U hq₁))
              (hmem2 _ (pathClassIn_trans hq₂ (pathClassIn_symm hu₂)))
        · exfalso
          exact hJoin ((pathClassIn_joinedIn hq₁).symm.trans (pathClassIn_joinedIn hu₁).symm)
      · rcases hc₁ with hc₁U | ⟨u₁, hu₁, rfl⟩
        · exfalso
          exact hJoin ((pathClassIn_joinedIn hc₁U).trans (pathClassIn_joinedIn hq₁))
        · rcases hc₂ with hc₂U | ⟨u₂, hu₂, rfl⟩
          · have heq : ((qτ.trans u₁).trans ((q₁.trans qτ.symm).trans q₂)).trans c₂.symm =
                ((qτ.trans (u₁.trans q₁)).trans qτ.symm).trans (q₂.trans c₂.symm) := by
              simp [Path.Homotopic.Quotient.trans_assoc]
            rw [heq]
            exact hEnd_trans _ _ (hmem2 _ (pathClassIn_trans hu₁ hq₁))
              (hmem1 _ (pathClassIn_trans hq₂ (pathClassIn_symm hc₂U)))
          · exfalso
            exact hJoin ((pathClassIn_joinedIn hq₂).trans (pathClassIn_joinedIn hu₂).symm)
    | @trans x y z p q _ _ ihp ihq =>
      intro hx
      obtain ⟨hy, hpmem⟩ := ihp hx
      obtain ⟨hz, hqmem⟩ := ihq hy
      refine ⟨hz, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
      have hcy : ∃ cy : Path.Homotopic.Quotient aNeg.val y, IsConn cy := by
        rcases hy with ⟨δ, hδU⟩ | ⟨δ, hδU⟩
        · exact ⟨⟦δ⟧, Or.inl ⟨δ, hδU, rfl⟩⟩
        · let qδ : Path.Homotopic.Quotient aPos.val y := ⟦δ⟧
          exact ⟨qτ.trans qδ, Or.inr ⟨qδ, ⟨δ, hδU, rfl⟩, rfl⟩⟩
      obtain ⟨cy, hcy_conn⟩ := hcy
      have heq : (c₁.trans (p.trans q)).trans c₂.symm =
          ((c₁.trans p).trans cy.symm).trans ((cy.trans q).trans c₂.symm) := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
        have hcan : cy.symm.trans (cy.trans (q.trans c₂.symm)) = q.trans c₂.symm := by
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans]
        rw [hcan]
      rw [heq]
      exact hEnd_trans _ _ (hpmem c₁ cy hc₁ hcy_conn) (hqmem cy c₂ hcy_conn hc₂)
  have htop : G = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p⟩ _
    have hf := isUVFactored_of_openCover hU hV hUV p
    have hG := goodU_of_isUVFactored hUV hf aNeg.property.1 aNeg.property.1
    have hmem := (hInd hG (Or.inl (JoinedIn.refl aNeg.property.1))).2
      (.refl aNeg.val) (.refl aNeg.val)
      (Or.inl (pathClassIn_refl aNeg.property.1))
      (Or.inl (pathClassIn_refl aNeg.property.1))
    simpa [quotient_refl_symm] using hmem
  rw [Group.fg_def, ← htop]
  exact hG_fg

/-- Linear path in the punctured `1`-ball joining two points on the same side of `0`. -/
private theorem puncturedBall1_join_side
    (x tgt : {v : Metric.ball (0 : Fin 1 → ℝ) 1 // v.val ≠ 0})
    (hs : x.val.val 0 < 0 ∧ tgt.val.val 0 < 0 ∨ 0 < x.val.val 0 ∧ 0 < tgt.val.val 0) :
    Nonempty (Path x tgt) := by
  let v0 := x.val.val 0
  let s := tgt.val.val 0
  have hv_abs : -1 < v0 ∧ v0 < 1 := by
    have h1 : ‖x.val.val‖ < 1 := mem_ball_zero_iff.mp x.val.property
    have h2 := (pi_norm_lt_iff zero_lt_one).mp h1 0
    rwa [Real.norm_eq_abs, abs_lt] at h2
  have hs_abs : -1 < s ∧ s < 1 := by
    have h1 : ‖tgt.val.val‖ < 1 := mem_ball_zero_iff.mp tgt.val.property
    have h2 := (pi_norm_lt_iff zero_lt_one).mp h1 0
    rwa [Real.norm_eq_abs, abs_lt] at h2
  let line : unitInterval → {v : Metric.ball (0 : Fin 1 → ℝ) 1 // v.val ≠ 0} := fun t ↦
    have hconv_lt : ∀ {a b c : ℝ}, a < c → b < c → (1 - (t : ℝ)) * a + (t : ℝ) * b < c := by
      intro a b c ha hb
      have h1 : 0 ≤ (1 - (t : ℝ)) * (c - a) :=
        mul_nonneg (sub_nonneg.mpr t.property.2) (by linarith)
      by_cases ht : (t : ℝ) = 0
      · simp [ht, ha]
      · have h2 : 0 < (t : ℝ) * (c - b) :=
          mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (by linarith)
        linarith
    have hconv_gt : ∀ {a b c : ℝ}, c < a → c < b → c < (1 - (t : ℝ)) * a + (t : ℝ) * b := by
      intro a b c ha hb
      have := hconv_lt (neg_lt_neg ha) (neg_lt_neg hb)
      linarith
    ⟨⟨fun _ ↦ (1 - (t : ℝ)) * v0 + (t : ℝ) * s, by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      intro _; rw [Real.norm_eq_abs, abs_lt]
      exact ⟨hconv_gt hv_abs.1 hs_abs.1, hconv_lt hv_abs.2 hs_abs.2⟩⟩,
      fun h ↦ by
        have h0 : (1 - (t : ℝ)) * v0 + (t : ℝ) * s = 0 := congrFun h 0
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ne_of_lt (hconv_lt (show v0 < 0 from h1) (show s < 0 from h2)) h0
        · exact ne_of_gt (hconv_gt (show 0 < v0 from h1) (show 0 < s from h2)) h0⟩
  have hline_cont : Continuous line :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun _ ↦
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _) _
  exact ⟨{
    toFun := line
    continuous_toFun := hline_cont
    source' := by apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i; simp [line, v0]
    target' := by apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i; simp [line, s] }⟩

/-- `1`-cell case of `cellAttach_finitelyGeneratedFundamentalGroup`. -/
private theorem cellAttach_fg_pi1_one {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} (ca : CellAttach Y A 1)
    (hA : ∀ a : A, Group.FG (FundamentalGroup A a)) :
    ∀ y : Y, Group.FG (FundamentalGroup Y y) := by
  let U : Set Y := {ca.center}ᶜ
  let V : Set Y := Aᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hV : IsOpen V := ca.isClosed_A.isOpen_compl
  have hUV : U ∪ V = Set.univ := by
    ext y
    simp only [Set.mem_union, U, V, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    by_cases hy : y = ca.center
    · subst hy; exact Or.inr ca.center_mem_compl
    · exact Or.inl hy
  have : ContractibleSpace (V : Set Y) := ca.openCell_contractible
  have : SimplyConnectedSpace (V : Set Y) := SimplyConnectedSpace.ofContractible _
  have hU_fg : ∀ u : (U : Set Y), Group.FG (FundamentalGroup (U : Set Y) u) :=
    cellAttach_punctured_fg_pi1 ca hA
  -- The two components of `U ∩ V` correspond to `v 0 < 0` and `0 < v 0`.
  let eInt := ca.interHomeomorphPuncturedBall
  let negV : {v : Metric.ball (0 : Fin 1 → ℝ) 1 // v.val ≠ 0} :=
    ⟨⟨fun _ ↦ (-1 / 2 : ℝ), by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      intro _; rw [Real.norm_eq_abs]; norm_num⟩,
      fun h ↦ by have := congrFun h 0; norm_num at this⟩
  let posV : {v : Metric.ball (0 : Fin 1 → ℝ) 1 // v.val ≠ 0} :=
    ⟨⟨fun _ ↦ (1 / 2 : ℝ), by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      intro _; rw [Real.norm_eq_abs]; norm_num⟩,
      fun h ↦ by have := congrFun h 0; norm_num at this⟩
  let aNeg : (U ∩ V : Set Y) := eInt.symm negV
  let aPos : (U ∩ V : Set Y) := eInt.symm posV
  let isNeg (x : (U ∩ V : Set Y)) : Prop := (eInt x).val.val 0 < 0
  have hNeg_or_Pos : ∀ x : (U ∩ V : Set Y), isNeg x ∨ 0 < (eInt x).val.val 0 := fun x ↦ by
    rcases lt_trichotomy ((eInt x).val.val 0) 0 with hlt | h0 | hgt
    · exact Or.inl hlt
    · exfalso
      apply (eInt x).property
      ext i; fin_cases i; exact h0
    · exact Or.inr hgt
  have hJoinNeg : ∀ x : (U ∩ V : Set Y), isNeg x →
      ∃ γ : Path x.val aNeg.val, ∀ t, γ t ∈ U ∩ V := fun x hx ↦ by
    obtain ⟨γB⟩ := puncturedBall1_join_side (eInt x) negV (Or.inl ⟨hx, by norm_num [negV]⟩)
    let γUV : Path x aNeg := (γB.map eInt.symm.continuous).cast (eInt.symm_apply_apply x).symm rfl
    exact ⟨γUV.map continuous_subtype_val, fun t ↦ (γUV t).property⟩
  have hJoinPos : ∀ x : (U ∩ V : Set Y), 0 < (eInt x).val.val 0 →
      ∃ γ : Path x.val aPos.val, ∀ t, γ t ∈ U ∩ V := fun x hx ↦ by
    obtain ⟨γB⟩ := puncturedBall1_join_side (eInt x) posV (Or.inr ⟨hx, by norm_num [posV]⟩)
    let γUV : Path x aPos := (γB.map eInt.symm.continuous).cast (eInt.symm_apply_apply x).symm rfl
    exact ⟨γUV.map continuous_subtype_val, fun t ↦ (γUV t).property⟩
  obtain ⟨τV⟩ := PathConnectedSpace.joined
    (⟨aNeg.val, aNeg.property.2⟩ : (V : Set Y)) ⟨aPos.val, aPos.property.2⟩
  let τ : Path aNeg.val aPos.val := τV.map continuous_subtype_val
  have hτV : ∀ t, τ t ∈ V := fun t ↦ (τV t).property
  have hV_uniq : ∀ {x z : Y} (p q : Path.Homotopic.Quotient x z),
      PathClassIn V p → PathClassIn V q → p = q := by
    rintro x z p q ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩
    let αV : Path (⟨x, α.source ▸ hα 0⟩ : (V : Set Y)) ⟨z, α.target ▸ hα 1⟩ :=
      ⟨⟨fun t ↦ ⟨α t, hα t⟩, α.continuous.subtype_mk hα⟩,
        Subtype.ext α.source, Subtype.ext α.target⟩
    let βV : Path (⟨x, α.source ▸ hα 0⟩ : (V : Set Y)) ⟨z, α.target ▸ hα 1⟩ :=
      ⟨⟨fun t ↦ ⟨β t, hβ t⟩, β.continuous.subtype_mk hβ⟩,
        Subtype.ext β.source, Subtype.ext β.target⟩
    obtain ⟨Hv⟩ := SimplyConnectedSpace.paths_homotopic αV βV
    apply Quotient.sound
    exact ⟨{
      toFun := fun q ↦ (Hv q).val
      continuous_toFun := continuous_subtype_val.comp Hv.continuous
      map_zero_left := fun t ↦ congrArg Subtype.val (Hv.map_zero_left t)
      map_one_left := fun t ↦ congrArg Subtype.val (Hv.map_one_left t)
      prop' := fun s t ht ↦ congrArg Subtype.val (Hv.prop' s t ht) }⟩
  let qτ : Path.Homotopic.Quotient aNeg.val aPos.val := ⟦τ⟧
  have hV_classify : ∀ {x z : Y} (hxU : x ∈ U) (hzU : z ∈ U)
      {p : Path.Homotopic.Quotient x z} (hpV : PathClassIn V p),
      PathClassIn U p ∨
      (∃ (q₁ : Path.Homotopic.Quotient x aNeg.val) (q₂ : Path.Homotopic.Quotient aPos.val z),
        PathClassIn U q₁ ∧ PathClassIn U q₂ ∧ p = (q₁.trans qτ).trans q₂) ∨
      (∃ (q₁ : Path.Homotopic.Quotient x aPos.val) (q₂ : Path.Homotopic.Quotient aNeg.val z),
        PathClassIn U q₁ ∧ PathClassIn U q₂ ∧ p = (q₁.trans qτ.symm).trans q₂) := by
    intro x z hxU hzU p hpV
    obtain ⟨hxV, hzV⟩ := pathClassIn_endpoints hpV
    let xUV : (U ∩ V : Set Y) := ⟨x, hxU, hxV⟩
    let zUV : (U ∩ V : Set Y) := ⟨z, hzU, hzV⟩
    rcases hNeg_or_Pos xUV with hxN | hxP
    · obtain ⟨γ₁, hγ₁⟩ := hJoinNeg xUV hxN
      rcases hNeg_or_Pos zUV with hzN | hzP
      · obtain ⟨γ₂, hγ₂⟩ := hJoinNeg zUV hzN
        left
        have hq : p = Path.Homotopic.Quotient.trans
            (⟦γ₁⟧ : Path.Homotopic.Quotient x aNeg.val)
            (⟦γ₂.symm⟧ : Path.Homotopic.Quotient aNeg.val z) :=
          hV_uniq p _ hpV (pathClassIn_trans ⟨γ₁, fun t ↦ (hγ₁ t).2, rfl⟩
            (pathClassIn_symm ⟨γ₂, fun t ↦ (hγ₂ t).2, rfl⟩))
        rw [hq]
        exact pathClassIn_trans ⟨γ₁, fun t ↦ (hγ₁ t).1, rfl⟩
          (pathClassIn_symm ⟨γ₂, fun t ↦ (hγ₂ t).1, rfl⟩)
      · obtain ⟨γ₂, hγ₂⟩ := hJoinPos zUV hzP
        right; left
        refine ⟨⟦γ₁⟧, ⟦γ₂.symm⟧, ⟨γ₁, fun t ↦ (hγ₁ t).1, rfl⟩,
          pathClassIn_symm ⟨γ₂, fun t ↦ (hγ₂ t).1, rfl⟩, ?_⟩
        exact hV_uniq p _ hpV (pathClassIn_trans
          (pathClassIn_trans ⟨γ₁, fun t ↦ (hγ₁ t).2, rfl⟩ ⟨τ, hτV, rfl⟩)
          (pathClassIn_symm ⟨γ₂, fun t ↦ (hγ₂ t).2, rfl⟩))
    · obtain ⟨γ₁, hγ₁⟩ := hJoinPos xUV hxP
      rcases hNeg_or_Pos zUV with hzN | hzP
      · obtain ⟨γ₂, hγ₂⟩ := hJoinNeg zUV hzN
        right; right
        refine ⟨⟦γ₁⟧, ⟦γ₂.symm⟧, ⟨γ₁, fun t ↦ (hγ₁ t).1, rfl⟩,
          pathClassIn_symm ⟨γ₂, fun t ↦ (hγ₂ t).1, rfl⟩, ?_⟩
        exact hV_uniq p _ hpV (pathClassIn_trans
          (pathClassIn_trans ⟨γ₁, fun t ↦ (hγ₁ t).2, rfl⟩ (pathClassIn_symm ⟨τ, hτV, rfl⟩))
          (pathClassIn_symm ⟨γ₂, fun t ↦ (hγ₂ t).2, rfl⟩))
      · obtain ⟨γ₂, hγ₂⟩ := hJoinPos zUV hzP
        left
        have hq : p = Path.Homotopic.Quotient.trans
            (⟦γ₁⟧ : Path.Homotopic.Quotient x aPos.val)
            (⟦γ₂.symm⟧ : Path.Homotopic.Quotient aPos.val z) :=
          hV_uniq p _ hpV (pathClassIn_trans ⟨γ₁, fun t ↦ (hγ₁ t).2, rfl⟩
            (pathClassIn_symm ⟨γ₂, fun t ↦ (hγ₂ t).2, rfl⟩))
        rw [hq]
        exact pathClassIn_trans ⟨γ₁, fun t ↦ (hγ₁ t).1, rfl⟩
          (pathClassIn_symm ⟨γ₂, fun t ↦ (hγ₂ t).1, rfl⟩)
  have hJoinUV : ∀ z : (U ∩ V : Set Y),
      JoinedIn U aNeg.val z.val ∨ JoinedIn U aPos.val z.val := fun z ↦ by
    rcases hNeg_or_Pos z with hzN | hzP
    · obtain ⟨γ, hγ⟩ := hJoinNeg z hzN
      exact Or.inl (JoinedIn.symm ⟨γ, fun t ↦ (hγ t).1⟩)
    · obtain ⟨γ, hγ⟩ := hJoinPos z hzP
      exact Or.inr (JoinedIn.symm ⟨γ, fun t ↦ (hγ t).1⟩)
  have hFG_aNeg : Group.FG (FundamentalGroup Y aNeg.val) := by
    by_cases hJoin : JoinedIn U aNeg.val aPos.val
    · exact fg_pi1_one_same_comp hU hV hUV aNeg aPos τ (hU_fg ⟨aNeg.val, aNeg.property.1⟩) hJoin
        (fun z ↦ (hJoinUV z).elim id (fun h ↦ hJoin.trans h)) hV_classify
    · exact fg_pi1_one_diff_comp hU hV hUV aNeg aPos τ (hU_fg ⟨aNeg.val, aNeg.property.1⟩)
        (hU_fg ⟨aPos.val, aPos.property.1⟩) hJoin hJoinUV hV_classify
  intro y
  by_cases hyU : y ∈ U
  · by_cases hjN : JoinedIn U y aNeg.val
    · obtain ⟨γ, _⟩ := hjN
      let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
      have := hFG_aNeg
      exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
    · by_cases hjP : JoinedIn U y aPos.val
      · obtain ⟨γ, _⟩ := hjP
        let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.trans τ.symm)).symm
        have := hFG_aNeg
        exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
      · have hGood_inU : ∀ {x z : Y} {p : Path.Homotopic.Quotient x z}, GoodU U V p →
            JoinedIn U y x → JoinedIn U y z ∧ PathClassIn U p := by
          intro x z p hG
          induction hG with
          | ofU p hp =>
            intro hx
            exact ⟨hx.trans (pathClassIn_joinedIn hp), hp⟩
          | @ofV x z p hxU _ hpV =>
            intro hx
            exfalso
            obtain ⟨hxV, _⟩ := pathClassIn_endpoints hpV
            rcases hNeg_or_Pos ⟨x, hxU, hxV⟩ with hxN | hxP
            · obtain ⟨γ, hγ⟩ := hJoinNeg ⟨x, hxU, hxV⟩ hxN
              exact hjN (hx.trans ⟨γ, fun t ↦ (hγ t).1⟩)
            · obtain ⟨γ, hγ⟩ := hJoinPos ⟨x, hxU, hxV⟩ hxP
              exact hjP (hx.trans ⟨γ, fun t ↦ (hγ t).1⟩)
          | trans _ _ ih1 ih2 =>
            intro hx
            obtain ⟨hym, hp1⟩ := ih1 hx
            obtain ⟨hz, hp2⟩ := ih2 hym
            exact ⟨hz, pathClassIn_trans hp1 hp2⟩
        have := hU_fg ⟨y, hyU⟩
        refine Group.fg_of_surjective
          (f := FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨y, hyU⟩) ?_
        rintro ⟨p⟩
        have hf := isUVFactored_of_openCover hU hV hUV p
        have hG := goodU_of_isUVFactored hUV hf hyU hyU
        exact mem_range_map_incl_of_pathClassIn (u₀ := ⟨y, hyU⟩)
          (hGood_inU hG (JoinedIn.refl hyU)).2
  · have hyV : y ∈ V := by
      have : y ∈ U ∪ V := by rw [hUV]; trivial
      exact this.resolve_left hyU
    obtain ⟨γV⟩ := PathConnectedSpace.joined (⟨y, hyV⟩ : (V : Set Y)) ⟨aNeg.val, aNeg.property.2⟩
    let γY : Path y aNeg.val := γV.map continuous_subtype_val
    have := hFG_aNeg
    let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath γY).symm
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- Attaching a `d`-cell preserves finite generation of fundamental groups at every basepoint. -/
theorem cellAttach_finitelyGeneratedFundamentalGroup {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} {d : ℕ} (ca : CellAttach Y A d)
    (hA : ∀ a : A, Group.FG (FundamentalGroup A a)) :
    ∀ y : Y, Group.FG (FundamentalGroup Y y) := by
  match d, ca with
  | 0, ca => exact cellAttach_fg_pi1_zero ca hA
  | 1, ca => exact cellAttach_fg_pi1_one ca hA
  | _ + 2, ca => exact cellAttach_fg_pi1_ge_two ca hA

/-- Every compact CW-complex has finitely generated fundamental group at every basepoint. -/
theorem cw_compact_finitelyGeneratedFundamentalGroup {X : Type u} [TopologicalSpace X]
    [h : CWComplexSpace X] [CompactSpace X] : FinitelyGeneratedFundamentalGroupSpace X := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  classical
  have hfin : Finite (Σ n, hCW.cell n) :=
    (Topology.CWComplex.finite_iff_finite_cells).mp cw_compact_finiteCells
  have : Fintype (Σ n, hCW.cell n) := Fintype.ofFinite _
  have haux : ∀ k : ℕ, ∀ S : Finset (Σ n, hCW.cell n), S.card = k →
      IsClosed (⋃ c ∈ S, cwOpenCell c.1 c.2) →
      FinitelyGeneratedFundamentalGroupSpace (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) := by
    intro k
    induction k with
    | zero =>
      intro S hcard _
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
      simp [hS] at hx
    | succ k ih =>
      intro S hcard hSclosed
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨c₀, hc₀S, _, hS'closed, ⟨ca⟩⟩ := cw_peel_max_cell S hSne hSclosed
      have hS'card : (S.erase c₀).card = k := by
        rw [Finset.card_erase_of_mem hc₀S, hcard]; rfl
      have hUS'_fg := ih (S.erase c₀) hS'card hS'closed
      have hsub : (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2) ⊆ (⋃ c ∈ S, cwOpenCell c.1 c.2) :=
        Set.iUnion₂_subset fun c hc x hx ↦ Set.mem_biUnion (Finset.mem_of_mem_erase hc) hx
      have hAfg : FinitelyGeneratedFundamentalGroupSpace
          (((Subtype.val : ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) → X) ⁻¹'
            (⋃ c ∈ S.erase c₀, cwOpenCell c.1 c.2)) :
            Set ↥(⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X)) :=
        (Homeomorph.finitelyGeneratedFundamentalGroupSpace_iff
          (subcomplexSubtypeHomeomorph hsub).symm).mp hUS'_fg
      exact ⟨cellAttach_finitelyGeneratedFundamentalGroup ca hAfg.out⟩
  have hall : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2) = Set.univ := by
    have hEq : (⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i) = Set.univ :=
      Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i := by rw [hEq]; trivial
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, i, hxi⟩ := hx
    exact ⟨⟨n, i⟩, hxi⟩
  have hfg_univ := haux Finset.univ.card Finset.univ rfl (by rw [hall]; exact isClosed_univ)
  let eUniv : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2 : Set X) ≃ₜ X :=
    (Homeomorph.setCongr hall).trans (Homeomorph.Set.univ X)
  exact (Homeomorph.finitelyGeneratedFundamentalGroupSpace_iff eUniv).mp hfg_univ

end FinitelyGeneratedFundamentalGroup

/-! ### Part 4: Homotopy extension property and H-space structure on contractible CW-complexes -/

section ContractibleHSpace

/-- Universal radial retraction of `closedBall (0 : Fin d → ℝ) 1 × I` onto
`(closedBall 0 1 × {0}) ∪ (sphere 0 1 × I)`, valid for all `d : ℕ` (including `d = 0`). -/
def closedBallHepRetraction (d : ℕ) :
    { r : C(Metric.closedBall (0 : Fin d → ℝ) 1 × unitInterval,
            Metric.closedBall (0 : Fin d → ℝ) 1 × unitInterval) //
      (∀ p, (r p).2 = 0 ∨ (r p).1.val ∈ Metric.sphere (0 : Fin d → ℝ) 1) ∧
      (∀ v, r (v, 0) = (v, 0)) ∧
      (∀ v t, v.val ∈ Metric.sphere (0 : Fin d → ℝ) 1 → r (v, t) = (v, t)) } := by
  let m : Metric.closedBall (0 : Fin d → ℝ) 1 × unitInterval → ℝ :=
    fun p ↦ max ((2 - (p.2 : ℝ)) / 2) ‖p.1.val‖
  have hm_pos : ∀ p, 0 < m p := fun p ↦ by
    have h1 : (1 / 2 : ℝ) ≤ (2 - (p.2 : ℝ)) / 2 := by linarith [p.2.property.2]
    exact lt_of_lt_of_le (by norm_num) (h1.trans (le_max_left _ _))
  have hm_le_one : ∀ p, m p ≤ 1 := fun p ↦ by
    refine max_le ?_ ?_
    · linarith [p.2.property.1]
    · exact mem_closedBall_zero_iff.mp p.1.property
  have hv_mem : ∀ p, (m p)⁻¹ • p.1.val ∈ Metric.closedBall (0 : Fin d → ℝ) 1 := fun p ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hm_pos p).le)]
    rw [inv_mul_le_iff₀ (hm_pos p), mul_one]
    exact le_max_right _ _
  have ht_mem : ∀ p, 2 - (m p)⁻¹ * (2 - (p.2 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ by
    have hpos : 0 < m p := hm_pos p
    have hge : (2 - (p.2 : ℝ)) / 2 ≤ m p := le_max_left _ _
    have hle : m p ≤ 1 := hm_le_one p
    have h2t : 0 < 2 - (p.2 : ℝ) := by linarith [p.2.property.2]
    constructor
    · have h1 : (m p)⁻¹ * (2 - (p.2 : ℝ)) ≤ 2 := by
        rw [inv_mul_le_iff₀ hpos]; linarith
      linarith
    · have h1 : 1 ≤ (m p)⁻¹ := (one_le_inv₀ hpos).mpr hle
      have h2 : 2 - (p.2 : ℝ) ≤ (m p)⁻¹ * (2 - (p.2 : ℝ)) := by nlinarith
      linarith [p.2.property.2]
  have hm_cont : Continuous m :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).div_const 2).max
      (continuous_subtype_val.comp continuous_fst).norm)
  let r : C(Metric.closedBall (0 : Fin d → ℝ) 1 × unitInterval,
            Metric.closedBall (0 : Fin d → ℝ) 1 × unitInterval) :=
    ⟨fun p ↦ (⟨(m p)⁻¹ • p.1.val, hv_mem p⟩, ⟨2 - (m p)⁻¹ * (2 - (p.2 : ℝ)), ht_mem p⟩),
      (Continuous.subtype_mk
        ((hm_cont.inv₀ fun p ↦ (hm_pos p).ne').smul
          (continuous_subtype_val.comp continuous_fst)) _).prodMk
      (Continuous.subtype_mk
        (continuous_const.sub ((hm_cont.inv₀ fun p ↦ (hm_pos p).ne').mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))) _)⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · intro p
    by_cases hle : ‖p.1.val‖ ≤ (2 - (p.2 : ℝ)) / 2
    · left
      apply Subtype.ext
      have hm : m p = (2 - (p.2 : ℝ)) / 2 := max_eq_left hle
      have h2t : 2 - (p.2 : ℝ) ≠ 0 := by linarith [p.2.property.2]
      change 2 - (m p)⁻¹ * (2 - (p.2 : ℝ)) = 0
      rw [hm]
      field_simp [h2t]
      ring
    · right
      have hm : m p = ‖p.1.val‖ := max_eq_right (le_of_not_ge hle)
      have hpos : 0 < ‖p.1.val‖ := hm ▸ hm_pos p
      rw [Metric.mem_sphere, dist_zero_right]
      change ‖(m p)⁻¹ • p.1.val‖ = 1
      rw [hm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · intro v
    have hv1 : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
    have hm : m (v, 0) = 1 := by
      change max ((2 - (0 : ℝ)) / 2) ‖v.val‖ = 1
      rw [sub_zero, div_self two_ne_zero, max_eq_left hv1]
    apply Prod.ext
    · apply Subtype.ext; change (m (v, 0))⁻¹ • v.val = v.val; rw [hm, inv_one, one_smul]
    · apply Subtype.ext; change 2 - (m (v, 0))⁻¹ * (2 - (0 : ℝ)) = 0; rw [hm]; norm_num
  · intro v t hvs
    have hv1 : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp hvs
    have hle : (2 - (t : ℝ)) / 2 ≤ 1 := by linarith [t.property.1]
    have hm : m (v, t) = 1 := by
      change max ((2 - (t : ℝ)) / 2) ‖v.val‖ = 1
      rw [hv1, max_eq_right hle]
    apply Prod.ext
    · apply Subtype.ext; change (m (v, t))⁻¹ • v.val = v.val; rw [hm, inv_one, one_smul]
    · apply Subtype.ext; change 2 - (m (v, t))⁻¹ * (2 - (t : ℝ)) = (t : ℝ); rw [hm]; ring

/-- Extending a HEP retraction from `(A, {e})` to `(Y, {e})` across a single `d`-cell attachment
`ca : CellAttach Y A d`. -/
def cellAttachHepRetraction {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} {d : ℕ} (ca : CellAttach Y A d) {e : A}
    (RA : C(A × unitInterval, A × unitInterval))
    (hRA_img : ∀ p, (RA p).2 = 0 ∨ (RA p).1 = e)
    (hRA_zero : ∀ a, RA (a, 0) = (a, 0))
    (hRA_e : ∀ t, RA (e, t) = (e, t)) :
    { RY : C(Y × unitInterval, Y × unitInterval) //
      (∀ p, (RY p).2 = 0 ∨ (RY p).1 = e.val) ∧
      (∀ y, RY (y, 0) = (y, 0)) ∧
      (∀ t, RY (e.val, t) = (e.val, t)) } := by
  classical
  let ⟨r_d, hr_img, hr_zero, hr_sph⟩ := closedBallHepRetraction d
  -- Step 1: Retract `Y × I` onto `(Y × {0}) ∪ (A × I)`.
  let ρfun : Y × unitInterval → Y × unitInterval := fun p ↦
    if hA : p.1 ∈ A then p
    else
      let v := ca.eBall.symm ⟨p.1, hA⟩
      let q := r_d (⟨v.val, Metric.ball_subset_closedBall v.property⟩, p.2)
      (ca.φ q.1, q.2)
  have hρ_cont : Continuous ρfun := by
    let swap : unitInterval × Y ≃ₜ Y × unitInterval := Homeomorph.prodComm unitInterval Y
    have hcomp : Continuous (ρfun ∘ swap) := by
      refine continuous_prod_of_cellAttach ca ?_ ?_
      · have heq : (fun p : unitInterval × A ↦ (ρfun ∘ swap) (p.1, p.2.val)) =
            fun p ↦ (p.2.val, p.1) := by
          ext ⟨t, a⟩ <;> simp [ρfun, swap, a.property]
        rw [heq]
        exact (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
      · have heq : (fun p : unitInterval × Metric.closedBall (0 : Fin d → ℝ) 1 ↦
            (ρfun ∘ swap) (p.1, ca.φ p.2)) =
            fun p ↦ (ca.φ (r_d (p.2, p.1)).1, (r_d (p.2, p.1)).2) := by
          funext ⟨t, v⟩
          change ρfun (ca.φ v, t) = (ca.φ (r_d (v, t)).1, (r_d (v, t)).2)
          dsimp only [ρfun]
          split_ifs with hA
          · have hvs : v.val ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
              rw [Metric.mem_sphere, dist_zero_right]
              have hle : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
              have hnotball : ¬ ‖v.val‖ < 1 := fun hlt ↦ by
                have h1 := ca.eBall_eq ⟨v.val, mem_ball_zero_iff.mpr hlt⟩
                exact (ca.eBall _).property (h1.symm ▸ hA)
              exact le_antisymm hle (not_lt.mp hnotball)
            rw [hr_sph v t hvs]
          · have hvball : v.val ∈ Metric.ball (0 : Fin d → ℝ) 1 := by
              by_contra hnot
              have hvs : v.val ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
                rw [Metric.mem_sphere, dist_zero_right]
                have hle : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
                rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
                exact le_antisymm hle hnot
              exact hA (ca.sphere_subset v hvs)
            have hsymm : ca.eBall.symm ⟨ca.φ v, hA⟩ = ⟨v.val, hvball⟩ := by
              apply ca.eBall.injective
              rw [ca.eBall.apply_symm_apply]
              apply Subtype.ext
              exact (ca.eBall_eq ⟨v.val, hvball⟩).symm
            have hsub : (⟨(ca.eBall.symm ⟨ca.φ v, hA⟩).val,
                Metric.ball_subset_closedBall (ca.eBall.symm ⟨ca.φ v, hA⟩).property⟩ :
                Metric.closedBall (0 : Fin d → ℝ) 1) = v :=
              Subtype.ext (congrArg (fun w : Metric.ball (0 : Fin d → ℝ) 1 ↦ w.val) hsymm)
            rw [hsub]
        rw [heq]
        have hr_c : Continuous (fun p : unitInterval × Metric.closedBall (0 : Fin d → ℝ) 1 ↦
            r_d (p.2, p.1)) := r_d.continuous.comp (continuous_snd.prodMk continuous_fst)
        exact (ca.φ.continuous.comp (continuous_fst.comp hr_c)).prodMk (continuous_snd.comp hr_c)
    simpa [Function.comp_def, swap] using hcomp.comp swap.symm.continuous
  have hρ_img : ∀ p, (ρfun p).2 = 0 ∨ (ρfun p).1 ∈ A := fun p ↦ by
    dsimp only [ρfun]
    split_ifs with hA
    · exact Or.inr hA
    · rcases hr_img _ with h0 | hsph
      · exact Or.inl h0
      · exact Or.inr (ca.sphere_subset _ hsph)
  have hρ_zero : ∀ y, ρfun (y, 0) = (y, 0) := fun y ↦ by
    dsimp only [ρfun]
    split_ifs with hA
    · rfl
    · rw [hr_zero]
      apply Prod.ext
      · rw [← ca.eBall_eq]
        exact congrArg Subtype.val (ca.eBall.apply_symm_apply ⟨y, hA⟩)
      · rfl
  have hρ_A : ∀ (a : A) (t : unitInterval), ρfun (a.val, t) = (a.val, t) := fun a t ↦ by
    simp [ρfun, a.property]
  -- Step 2: Apply `RA` on `A × I` and the identity on `Y × {0}`.
  let B₀ : Set (Y × unitInterval) := Set.univ ×ˢ ({0} : Set unitInterval)
  let B₁ : Set (Y × unitInterval) := A ×ˢ Set.univ
  have hB₀_closed : IsClosed B₀ := isClosed_univ.prod isClosed_singleton
  have hB₁_closed : IsClosed B₁ := ca.isClosed_A.prod isClosed_univ
  let Qfun : Y × unitInterval → Y × unitInterval := fun p ↦
    if hA : p.1 ∈ A then
      let q := RA (⟨p.1, hA⟩, p.2)
      (q.1.val, q.2)
    else p
  have hQ_contOn : ContinuousOn Qfun (B₀ ∪ B₁) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hB₀_closed hB₁_closed
    · have hEq₀ : Set.EqOn Qfun id B₀ := by
        rintro ⟨y, t⟩ ⟨_, ht⟩
        rw [Set.mem_singleton_iff] at ht
        subst ht
        dsimp only [Qfun, id]
        split_ifs with hA
        · rw [hRA_zero]
        · rfl
      exact continuousOn_id.congr hEq₀
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : B₁.domRestrict Qfun = fun p : (B₁ : Set (Y × unitInterval)) ↦
          ((RA (⟨p.val.1, p.property.1⟩, p.val.2)).1.val,
            (RA (⟨p.val.1, p.property.1⟩, p.val.2)).2) := by
        ext ⟨⟨y, t⟩, hyA, _⟩ <;> simp [Qfun, hyA]
      rw [heq]
      have hRA_c : Continuous (fun p : (B₁ : Set (Y × unitInterval)) ↦
          RA (⟨p.val.1, p.property.1⟩, p.val.2)) :=
        RA.continuous.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtype_val))
      exact (continuous_subtype_val.comp (continuous_fst.comp hRA_c)).prodMk
        (continuous_snd.comp hRA_c)
  have hρ_maps : Set.MapsTo ρfun Set.univ (B₀ ∪ B₁) := fun p _ ↦ by
    rcases hρ_img p with h0 | hA
    · exact Or.inl ⟨trivial, h0⟩
    · exact Or.inr ⟨hA, trivial⟩
  let RY : C(Y × unitInterval, Y × unitInterval) :=
    ⟨Qfun ∘ ρfun, hQ_contOn.comp_continuous hρ_cont fun p ↦ hρ_maps trivial⟩
  refine ⟨RY, ?_, ?_, ?_⟩
  · intro p
    dsimp only [RY, ContinuousMap.coe_mk, Function.comp_apply, Qfun]
    rcases hρ_img p with h0 | hA
    · split_ifs with hA'
      · rcases hRA_img (⟨(ρfun p).1, hA'⟩, (ρfun p).2) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (congrArg Subtype.val h2)
      · exact Or.inl h0
    · simp only [hA, ↓reduceDIte]
      rcases hRA_img (⟨(ρfun p).1, hA⟩, (ρfun p).2) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (congrArg Subtype.val h2)
  · intro y
    dsimp only [RY, ContinuousMap.coe_mk, Function.comp_apply]
    rw [hρ_zero]
    dsimp only [Qfun]
    split_ifs with hA
    · rw [hRA_zero]
    · rfl
  · intro t
    dsimp only [RY, ContinuousMap.coe_mk, Function.comp_apply]
    rw [hρ_A e t]
    simp [Qfun, e.property, hRA_e t]

/-- Every nonempty compact CW-complex `X` has a `0`-cell `e : X` such that `(X, {e})` admits a
HEP retraction `R : C(X × I, X × I)` onto `(X × {0}) ∪ ({e} × I)`. -/
theorem cw_compact_zeroCell_hepRetraction {X : Type u} [TopologicalSpace X]
    [h : CWComplexSpace X] [CompactSpace X] [Nonempty X] :
    ∃ (e : X) (R : C(X × unitInterval, X × unitInterval)),
      (∀ p, (R p).2 = 0 ∨ (R p).1 = e) ∧
      (∀ x, R (x, 0) = (x, 0)) ∧
      (∀ t, R (e, t) = (e, t)) := by
  have : T2Space X := h.t2
  obtain ⟨hCW⟩ := h.cw
  let : Topology.CWComplex (Set.univ : Set X) := hCW
  classical
  have hfin : Finite (Σ n, hCW.cell n) :=
    (Topology.CWComplex.finite_iff_finite_cells).mp cw_compact_finiteCells
  have : Fintype (Σ n, hCW.cell n) := Fintype.ofFinite _
  -- Find a `0`-cell by taking a cell of minimum dimension.
  have hall_ne : (Finset.univ : Finset (Σ n, hCW.cell n)).Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hEq : (⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i) = Set.univ :=
      Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
    have hx : x₀ ∈ ⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i := by rw [hEq]; trivial
    simp only [Set.mem_iUnion] at hx
    obtain ⟨n, i, _⟩ := hx
    exact ⟨⟨n, i⟩, Finset.mem_univ _⟩
  obtain ⟨cMin, _, hcMin⟩ := (Finset.univ : Finset (Σ n, hCW.cell n)).exists_min_image
    (fun c ↦ c.1) hall_ne
  have hcMin0 : cMin.1 = 0 := by
    by_contra hne0
    obtain ⟨k, hk⟩ : ∃ k, cMin.1 = k + 1 := ⟨cMin.1 - 1, by omega⟩
    let v : Fin cMin.1 → ℝ := fun _ ↦ 1
    have hvs : v ∈ Metric.sphere (0 : Fin cMin.1 → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have hne : Nonempty (Fin cMin.1) := ⟨⟨0, by omega⟩⟩
      rw [Pi.norm_def]
      have : Finset.univ.sup (fun i : Fin cMin.1 ↦ ‖v i‖₊) = 1 := by
        apply le_antisymm
        · exact Finset.sup_le fun _ _ ↦ by simp [v]
        · exact Finset.le_sup_of_le (Finset.mem_univ ⟨0, by omega⟩) (by simp [v])
      simp [this]
    have hfr : hCW.map cMin.1 cMin.2 v ∈
        Topology.RelCWComplex.cellFrontier (C := (Set.univ : Set X)) cMin.1 cMin.2 :=
      ⟨v, hvs, rfl⟩
    obtain ⟨J, hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_openCell
      (C := (Set.univ : Set X)) cMin.1 cMin.2
    have hm := hJ hfr
    simp only [Set.mem_iUnion, exists_prop] at hm
    obtain ⟨m, hmlt, j, _, _⟩ := hm
    have hle : cMin.1 ≤ m := hcMin ⟨m, j⟩ (Finset.mem_univ _)
    omega
  let e : X := hCW.map cMin.1 cMin.2 0
  have he_mem : e ∈ cwOpenCell cMin.1 cMin.2 := ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have he_eq : cwOpenCell cMin.1 cMin.2 = {e} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, _, rfl⟩
      have hv0 : v = 0 := by ext i; exact Fin.elim0 (hcMin0 ▸ i)
      rw [hv0]; rfl
    · rintro rfl; exact he_mem
  -- Induct on `(S.erase cMin).card` for closed subcomplexes containing `cMin`.
  have haux : ∀ k : ℕ, ∀ (S : Finset (Σ n, hCW.cell n)) (hcMinS : cMin ∈ S),
      (S.erase cMin).card = k →
      IsClosed (⋃ c ∈ S, cwOpenCell c.1 c.2) →
      ∃ R : C((⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) × unitInterval,
              (⋃ c ∈ S, cwOpenCell c.1 c.2 : Set X) × unitInterval),
        (∀ p, (R p).2 = 0 ∨ (R p).1.val = e) ∧
        (∀ y, R (y, 0) = (y, 0)) ∧
        (∀ t, R (⟨e, Set.mem_biUnion hcMinS he_mem⟩, t) =
          (⟨e, Set.mem_biUnion hcMinS he_mem⟩, t)) := by
    intro k
    induction k with
    | zero =>
      intro S hcMinS hcard _
      have hS_eq : S = {cMin} := by
        have hemp : S.erase cMin = ∅ := Finset.card_eq_zero.mp hcard
        ext c
        simp only [Finset.mem_singleton]
        constructor
        · intro hcS
          by_contra hne
          have : c ∈ S.erase cMin := Finset.mem_erase.mpr ⟨hne, hcS⟩
          simp [hemp] at this
        · rintro rfl; exact hcMinS
      refine ⟨ContinuousMap.id _, fun p ↦ Or.inr ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hx := p.1.property
      simp only [hS_eq, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, he_eq,
        Set.mem_singleton_iff] at hx
      exact hx
    | succ k ih =>
      intro S hcMinS hcard hSclosed
      -- Pick a maximal-dimension cell `c₀ ∈ S.erase cMin`! Since `cMin.1 = 0`, `c₀` is ALSO a
      -- maximal-dimension cell in `S`!
      have hSne' : (S.erase cMin).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨c₀, hc₀er, hc₀max'⟩ := (S.erase cMin).exists_max_image (fun c ↦ c.1) hSne'
      have hc₀ne : c₀ ≠ cMin := Finset.ne_of_mem_erase hc₀er
      have hc₀S : c₀ ∈ S := Finset.mem_of_mem_erase hc₀er
      have hc₀max : ∀ c ∈ S, c.1 ≤ c₀.1 := fun c hcS ↦ by
        by_cases hEq : c = cMin
        · subst hEq; omega
        · exact hc₀max' c (Finset.mem_erase.mpr ⟨hEq, hcS⟩)
      let S' := S.erase c₀
      let US : Set X := ⋃ c ∈ S, cwOpenCell c.1 c.2
      let US' : Set X := ⋃ c ∈ S', cwOpenCell c.1 c.2
      have hcMinS' : cMin ∈ S' := Finset.mem_erase.mpr ⟨hc₀ne.symm, hcMinS⟩
      have hS'card : (S'.erase cMin).card = k := by
        have hEq : S'.erase cMin = (S.erase cMin).erase c₀ := Finset.erase_right_comm
        rw [hEq, Finset.card_erase_of_mem hc₀er, hcard]; rfl
      obtain ⟨hS'closed, ⟨ca⟩⟩ := cw_peel_cell S hSclosed c₀ hc₀S hc₀max
      let A : Set US := (Subtype.val : US → X) ⁻¹' US'
      obtain ⟨R', hR'_img, hR'_zero, hR'_e⟩ := ih S' hcMinS' hS'card hS'closed
      have hsub : US' ⊆ US :=
        Set.iUnion₂_subset fun c hc x hx ↦ Set.mem_biUnion (Finset.mem_of_mem_erase hc) hx
      let eA : A ≃ₜ US' := subcomplexSubtypeHomeomorph hsub
      have hRA_cont : Continuous (fun p : A × unitInterval ↦ R' (eA p.1, p.2)) :=
        R'.continuous.comp ((eA.continuous.comp continuous_fst).prodMk continuous_snd)
      let RA : C(A × unitInterval, A × unitInterval) :=
        ⟨fun p ↦ (eA.symm (R' (eA p.1, p.2)).1, (R' (eA p.1, p.2)).2),
          (eA.symm.continuous.comp (continuous_fst.comp hRA_cont)).prodMk
          (continuous_snd.comp hRA_cont)⟩
      let eInA : A := ⟨⟨e, Set.mem_biUnion hcMinS he_mem⟩, Set.mem_biUnion hcMinS' he_mem⟩
      obtain ⟨RY, hRY_img, hRY_zero, hRY_e⟩ := cellAttachHepRetraction ca (e := eInA) RA
        (fun p ↦ by
          rcases hR'_img (eA p.1, p.2) with h0 | heq
          · exact Or.inl h0
          · exact Or.inr (Subtype.ext (Subtype.ext heq)))
        (fun a ↦ by
          apply Prod.ext
          · change eA.symm (R' (eA a, 0)).1 = a
            rw [hR'_zero]; exact eA.symm_apply_apply a
          · change (R' (eA a, 0)).2 = 0
            rw [hR'_zero])
        (fun t ↦ by
          have heA : eA eInA = ⟨e, Set.mem_biUnion hcMinS' he_mem⟩ := rfl
          apply Prod.ext
          · change eA.symm (R' (eA eInA, t)).1 = eInA
            rw [heA, hR'_e t]; rfl
          · change (R' (eA eInA, t)).2 = t
            rw [heA, hR'_e t])
      refine ⟨RY, fun p ↦ ?_, hRY_zero, hRY_e⟩
      rcases hRY_img p with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (congrArg Subtype.val h1)
  have hall : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2) = Set.univ := by
    have hEq : (⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i) = Set.univ :=
      Topology.CWComplex.iUnion_openCell_eq_complex (C := (Set.univ : Set X))
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ (n : ℕ) (i : hCW.cell n), cwOpenCell n i := by rw [hEq]; trivial
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, i, hxi⟩ := hx
    exact ⟨⟨n, i⟩, hxi⟩
  obtain ⟨RU, hRU_img, hRU_zero, hRU_e⟩ :=
    haux ((Finset.univ : Finset (Σ n, hCW.cell n)).erase cMin).card
      Finset.univ (Finset.mem_univ cMin) rfl (by rw [hall]; exact isClosed_univ)
  let eUniv : (⋃ c ∈ (Finset.univ : Finset (Σ n, hCW.cell n)), cwOpenCell c.1 c.2 : Set X) ≃ₜ X :=
    (Homeomorph.setCongr hall).trans (Homeomorph.Set.univ X)
  have hR_cont : Continuous (fun p : X × unitInterval ↦ RU (eUniv.symm p.1, p.2)) :=
    RU.continuous.comp ((eUniv.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  let R : C(X × unitInterval, X × unitInterval) :=
    ⟨fun p ↦ (eUniv (RU (eUniv.symm p.1, p.2)).1, (RU (eUniv.symm p.1, p.2)).2),
      (eUniv.continuous.comp (continuous_fst.comp hR_cont)).prodMk
      (continuous_snd.comp hR_cont)⟩
  refine ⟨e, R, fun p ↦ ?_, fun x ↦ ?_, fun t ↦ ?_⟩
  · rcases hRU_img (eUniv.symm p.1, p.2) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1
  · apply Prod.ext
    · change eUniv (RU (eUniv.symm x, 0)).1 = x
      rw [hRU_zero]; exact eUniv.apply_symm_apply x
    · change (RU (eUniv.symm x, 0)).2 = 0
      rw [hRU_zero]
  · have heU : eUniv.symm e = ⟨e, Set.mem_biUnion (Finset.mem_univ cMin) he_mem⟩ := rfl
    apply Prod.ext
    · change eUniv (RU (eUniv.symm e, t)).1 = e
      rw [heU, hRU_e t]; rfl
    · change (RU (eUniv.symm e, t)).2 = t
      rw [heU, hRU_e t]

/-- If `X` is contractible and `(X, {e})` admits a HEP retraction `R : C(X × I, X × I)` onto
`(X × {0}) ∪ ({e} × I)`, then `X` admits an H-space structure (with constant multiplication `e`). -/
theorem admitsHSpaceStructure_of_contractible_hep {X : Type u} [TopologicalSpace X] [T2Space X]
    [ContractibleSpace X] (e : X) (R : C(X × unitInterval, X × unitInterval))
    (hR_img : ∀ p, (R p).2 = 0 ∨ (R p).1 = e)
    (hR_zero : ∀ x, R (x, 0) = (x, 0))
    (hR_e : ∀ t, R (e, t) = (e, t)) : AdmitsHSpaceStructure X := by
  -- Step 1: Get a contraction `F : Homotopy (id X) (const X e)` from `ContractibleSpace X`.
  obtain ⟨heq⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
  obtain ⟨H0⟩ := heq.left_inv
  let x₀ : X := heq.invFun PUnit.unit
  -- `H0` goes from `const x₀` to `id`; reverse it to go from `id` to `const x₀`, then follow
  -- `t ↦ H0 (t, e)` from `x₀` to `e`.
  let H1 : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀) :=
    H0.symm
  let H2 : ContinuousMap.Homotopy (ContinuousMap.const X x₀) (ContinuousMap.const X e) :=
    { toFun := fun p ↦ H0 (p.1, e)
      continuous_toFun := H0.continuous.comp (continuous_fst.prodMk continuous_const)
      map_zero_left := fun _ ↦ H0.map_zero_left e
      map_one_left := fun _ ↦ H0.map_one_left e }
  let F : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X e) := H1.trans H2
  -- Step 2: Since `X` is simply connected, the loop `α(t) = F(t, e)` is nullhomotopic rel `{0, 1}`.
  have : SimplyConnectedSpace X := SimplyConnectedSpace.ofContractible X
  let α : Path e e :=
    { toFun := fun t ↦ F (t, e)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := F.map_zero_left e
      target' := F.map_one_left e }
  obtain ⟨N⟩ := SimplyConnectedSpace.paths_homotopic α (Path.refl e)
  -- Step 3: Glue `F` on `I × (X × {0})` and `(t, (e, s)) ↦ N(s, t)` on `I × ({e} × I)`.
  let B₀ : Set (unitInterval × (X × unitInterval)) :=
    Set.univ ×ˢ (Set.univ ×ˢ ({0} : Set unitInterval))
  let B₁ : Set (unitInterval × (X × unitInterval)) :=
    Set.univ ×ˢ (({e} : Set X) ×ˢ Set.univ)
  have hB₀_closed : IsClosed B₀ := isClosed_univ.prod (isClosed_univ.prod isClosed_singleton)
  have hB₁_closed : IsClosed B₁ := isClosed_univ.prod (isClosed_singleton.prod isClosed_univ)
  let ψ : unitInterval × (X × unitInterval) → X := fun q ↦
    if q.2.2 = 0 then F (q.1, q.2.1) else N (q.2.2, q.1)
  have hψ_contOn : ContinuousOn ψ (B₀ ∪ B₁) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hB₀_closed hB₁_closed
    · have hEq₀ : Set.EqOn ψ (fun q ↦ F (q.1, q.2.1)) B₀ := by
        rintro ⟨t, x, s⟩ ⟨_, _, hs⟩
        rw [Set.mem_singleton_iff] at hs
        dsimp only [ψ]
        split_ifs with h
        · rfl
        · exact False.elim (h hs)
      exact (F.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn.congr hEq₀
    · have hEq₁ : Set.EqOn ψ (fun q ↦ N (q.2.2, q.1)) B₁ := by
        rintro ⟨t, x, s⟩ ⟨_, hx, _⟩
        dsimp only at hx
        rw [Set.mem_singleton_iff] at hx
        dsimp only [ψ]
        split_ifs with hs
        · rw [hs, hx]
          exact (N.map_zero_left t).symm
        · rfl
      exact (N.continuous.comp
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst)).continuousOn.congr hEq₁
  -- Step 4: Build two pointed homotopies `K₁ : id ~ p₁` and `K₂ : p₁ ~ const e` rel `{e}`.
  let p₁ : C(X, X) := ⟨fun x ↦ (R (x, 1)).1,
    continuous_fst.comp (R.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let K₁ : ContinuousMap.HomotopyRel (ContinuousMap.id X) p₁ {e} :=
    { toFun := fun q ↦ (R (q.2, q.1)).1
      continuous_toFun :=
        continuous_fst.comp (R.continuous.comp (continuous_snd.prodMk continuous_fst))
      map_zero_left := fun x ↦ by simp [hR_zero]
      map_one_left := fun _ ↦ rfl
      prop' := fun s x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        change (R (x, s)).1 = x
        rw [hx, hR_e s] }
  have hR1_maps : ∀ q : unitInterval × X, (q.1, R (q.2, 1)) ∈ B₀ ∪ B₁ := fun q ↦ by
    rcases hR_img (q.2, 1) with h0 | h1
    · exact Or.inl ⟨trivial, trivial, h0⟩
    · exact Or.inr ⟨trivial, h1, trivial⟩
  let K₂ : ContinuousMap.HomotopyRel p₁ (ContinuousMap.const X e) {e} :=
    { toFun := fun q ↦ ψ (q.1, R (q.2, 1))
      continuous_toFun := hψ_contOn.comp_continuous
        (continuous_fst.prodMk (R.continuous.comp (continuous_snd.prodMk continuous_const)))
        hR1_maps
      map_zero_left := fun x ↦ by
        dsimp only [ψ, p₁, ContinuousMap.coe_mk]
        split_ifs with h0
        · exact F.map_zero_left _
        · have he : (R (x, 1)).1 = e := (hR_img (x, 1)).resolve_left h0
          rw [he]
          exact (N.prop' (R (x, 1)).2 0 (Or.inl rfl)).trans α.source
      map_one_left := fun x ↦ by
        dsimp only [ψ]
        split_ifs with h0
        · exact F.map_one_left _
        · exact (N.prop' (R (x, 1)).2 1 (Or.inr rfl)).trans α.target
      prop' := fun t x hx ↦ by
        rw [Set.mem_singleton_iff] at hx
        change ψ (t, R (x, 1)) = (R (x, 1)).1
        rw [hx, hR_e 1]
        have h1ne0 : (1 : unitInterval) ≠ 0 :=
          fun h ↦ one_ne_zero (congrArg Subtype.val h)
        simp only [ψ, h1ne0, ↓reduceIte]
        exact N.map_one_left t }
  let K : ContinuousMap.HomotopyRel (ContinuousMap.const X e) (ContinuousMap.id X) {e} :=
    (K₁.trans K₂).symm
  refine ⟨⟨{
    hmul := ContinuousMap.const (X × X) e
    e := e
    hmul_e_e := rfl
    eHmul := K.cast (by ext _; rfl) rfl
    hmulE := K.cast (by ext _; rfl) rfl }⟩⟩

/-- Every compact contractible CW-complex admits an H-space structure. -/
theorem cw_compact_contractible_admitsHSpaceStructure {X : Type u} [TopologicalSpace X]
    [h : CWComplexSpace X] [CompactSpace X] [ContractibleSpace X] : AdmitsHSpaceStructure X := by
  have : T2Space X := h.t2
  obtain ⟨e, R, hR_img, hR_zero, hR_e⟩ := cw_compact_zeroCell_hepRetraction (X := X)
  exact admitsHSpaceStructure_of_contractible_hep e R hR_img hR_zero hR_e

end ContractibleHSpace

end TopologyByExample.CWComplexes
