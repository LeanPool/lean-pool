/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.Contracting
public import LeanPool.TopologyByExample.Spaces.RealProjectivePlane
public import LeanPool.TopologyByExample.Spaces.Sphere
public import LeanPool.TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCDHAndTail
public import LeanPool.TopologyByExample.Theorems.PolishSpacesClassic1
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCompactDim
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesDimDecomp
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# The Hairy Ball Theorem and Polish-space properties of `S²` and `ℝP²`

This file proves the Hairy Ball Theorem on the two-sphere `S²` via Milnor's 1978 analytic proof
and establishes the remaining Polish-space study properties for both the two-sphere `S²`
(`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`) and the real projective plane `ℝP²`
(`TopologyByExample.RealProjectivePlane`):

* **Hairy Ball Theorem** (`hairy_ball_sphere2`): every continuous tangent vector field on `S²`
  vanishes at some point.
* **Two-sphere `S²`**: failure of topological group structure, non-contractibility, failure of the
  fixed-point property, bihomogeneity, homogeneity, countable dense homogeneity, non-rigidity,
  finite-dimensionality, countable-dimensionality, weak infinite-dimensionality, and failure of
  countable dispersion sets.
* **Real projective plane `ℝP²`**: covering-lift theorem (`exists_continuous_lift_ofSphere`), the
  fixed-point property, non-contractibility, bihomogeneity, homogeneity, countable dense
  homogeneity, failure of topological group structure, non-rigidity, covering dimension `> 1`,
  finite-dimensionality, countable-dimensionality, weak infinite-dimensionality, and failure of
  countable dispersion sets.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function Metric MeasureTheory Polynomial
open scoped NNReal Pointwise

namespace TopologyByExample.PolishSpaces

/-- Euclidean `ℝ³`. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The unit two-sphere in Euclidean `ℝ³`. -/
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Part 1: General helpers for finite-dimensionality and local-plane CDH -/

section GeneralHelpers

/-- If a space is covered by finitely many open sets `O k` contained in subspaces `F k` each of
which is finite-dimensional, then the whole space is finite-dimensional. -/
private theorem finiteDimensional_of_finite_open_closed_cover {X : Type*} [TopologicalSpace X]
    {d : ℕ} (O F : Fin d → Set X) (hOo : ∀ k, IsOpen (O k)) (hOF : ∀ k, O k ⊆ F k)
    (hOcov : (⋃ k, O k) = univ) (hFdim : ∀ k, FiniteDimensionalSpace (F k)) :
    FiniteDimensionalSpace X := by
  classical
  choose n hn using fun k ↦ (hFdim k).out
  let N : ℕ := Finset.univ.sup n
  have hnN : ∀ k, CoveringDimLe (F k) N := fun k ↦ (hn k).mono (Finset.le_sup (Finset.mem_univ k))
  refine ⟨d * (N + 1), fun m U hUo hUcov ↦ ?_⟩
  have hpiece : ∀ k : Fin d, ∃ G : Fin m → Set X,
      (∀ i, IsOpen (G i)) ∧ (∀ i, G i ⊆ U i) ∧ (⋃ i, G i) = O k ∧
      ∀ x : X, {i : Fin m | x ∈ G i}.ncard ≤ N + 1 := by
    intro k
    have hcovF : (⋃ i : Fin m, (Subtype.val ⁻¹' U i : Set (F k))) = univ := by
      rw [← preimage_iUnion, hUcov, preimage_univ]
    obtain ⟨V', hV'o, hV'U, hV'cov, hV'ord⟩ := hnN k m (fun i ↦ Subtype.val ⁻¹' U i)
      (fun i ↦ (hUo i).preimage continuous_subtype_val) hcovF
    choose W hWo hWpre using fun i ↦ isOpen_induced_iff.1 (hV'o i)
    let G : Fin m → Set X := fun i ↦ W i ∩ O k ∩ U i
    refine ⟨G, fun i ↦ ((hWo i).inter (hOo k)).inter (hUo i),
      fun i ↦ inter_subset_right, ?_, ?_⟩
    · apply Subset.antisymm
      · exact iUnion_subset fun i ↦ inter_subset_left.trans inter_subset_right
      · intro x hxO
        have hxF : (⟨x, hOF k hxO⟩ : F k) ∈ ⋃ i, V' i := hV'cov ▸ trivial
        obtain ⟨i, hi⟩ := mem_iUnion.1 hxF
        have hxW : x ∈ W i := by
          have : (⟨x, hOF k hxO⟩ : F k) ∈ Subtype.val ⁻¹' W i := (hWpre i).symm ▸ hi
          exact this
        have hxU : x ∈ U i := hV'U i hi
        exact mem_iUnion.2 ⟨i, ⟨hxW, hxO⟩, hxU⟩
    · intro x
      by_cases hxO : x ∈ O k
      · have hsub : {i : Fin m | x ∈ G i} ⊆ {i : Fin m | (⟨x, hOF k hxO⟩ : F k) ∈ V' i} := by
          intro i hi
          change (⟨x, hOF k hxO⟩ : F k) ∈ V' i
          rw [← hWpre i]
          exact hi.1.1
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hV'ord ⟨x, hOF k hxO⟩)
      · have hemp : {i : Fin m | x ∈ G i} = ∅ := by
          ext i
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hi
          exact hxO hi.1.2
        rw [hemp, Set.ncard_empty]
        exact Nat.zero_le _
  choose G hGo hGU hGcov hGord using hpiece
  refine ⟨fun i ↦ ⋃ k, G k i, fun i ↦ isOpen_iUnion fun k ↦ hGo k i,
    fun i ↦ iUnion_subset fun k ↦ hGU k i, ?_, ?_⟩
  · rw [iUnion_comm]
    simp_rw [hGcov]
    exact hOcov
  · intro x
    have heq : {i : Fin m | x ∈ ⋃ k, G k i} = ⋃ k : Fin d, {i : Fin m | x ∈ G k i} := by
      ext i
      simp
    rw [heq]
    have hcard : (⋃ k : Fin d, {i : Fin m | x ∈ G k i}).ncard ≤
        ∑ k : Fin d, {i : Fin m | x ∈ G k i}.ncard := by
      have hfin : ∀ k : Fin d, ({i : Fin m | x ∈ G k i}).Finite := fun _ ↦ Set.toFinite _
      have heq' : (⋃ k : Fin d, {i : Fin m | x ∈ G k i}) =
          (Finset.univ.biUnion fun k ↦ (hfin k).toFinset : Set (Fin m)) := by
        ext i
        simp
      rw [heq', Set.ncard_coe_finset]
      calc (Finset.univ.biUnion fun k ↦ (hfin k).toFinset).card
          ≤ ∑ k : Fin d, ((hfin k).toFinset).card := Finset.card_biUnion_le
        _ = ∑ k : Fin d, {i : Fin m | x ∈ G k i}.ncard := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Set.ncard_eq_toFinset_card _ (hfin k)]
    calc (⋃ k : Fin d, {i : Fin m | x ∈ G k i}).ncard
        ≤ ∑ k : Fin d, {i : Fin m | x ∈ G k i}.ncard := hcard
      _ ≤ ∑ _k : Fin d, (N + 1) := Finset.sum_le_sum fun k _ ↦ hGord k x
      _ = d * (N + 1) := by simp
      _ ≤ d * (N + 1) + 1 := Nat.le_succ _

/-- Radial tent bump function `max 0 (1 - ‖z - q₀‖ / r)` on `ℝ × ℝ`. -/
private def planeBump (q₀ : ℝ × ℝ) (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  max 0 (1 - ‖z - q₀‖ / r)

private lemma continuous_planeBump (q₀ : ℝ × ℝ) (r : ℝ) : Continuous (planeBump q₀ r) :=
  continuous_const.max
    (continuous_const.sub ((continuous_id.sub continuous_const).norm.div_const r))

private lemma abs_planeBump_sub_le (q₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) (z w : ℝ × ℝ) :
    |planeBump q₀ r z - planeBump q₀ r w| ≤ ‖z - w‖ / r := by
  have h1 : |planeBump q₀ r z - planeBump q₀ r w| ≤
      |(1 - ‖z - q₀‖ / r) - (1 - ‖w - q₀‖ / r)| := by
    rw [planeBump, planeBump, max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : (1 - ‖z - q₀‖ / r) - (1 - ‖w - q₀‖ / r) = (‖w - q₀‖ - ‖z - q₀‖) / r := by ring
  rw [h2, abs_div, abs_of_pos hr] at h1
  have h3 : |‖w - q₀‖ - ‖z - q₀‖| ≤ ‖z - w‖ := by
    have h4 := abs_norm_sub_norm_le (w - q₀) (z - q₀)
    have heq : (w - q₀) - (z - q₀) = w - z := by abel
    rw [heq, norm_sub_rev w z] at h4
    exact h4
  exact h1.trans (div_le_div_of_nonneg_right h3 hr.le)

/-- Banach-perturbation bump homeomorphism of `ℝ × ℝ` moving `q₀` to `q₀ + v` and fixing the
complement of `Metric.ball q₀ r`, whenever `‖v‖ ≤ r / 2`. -/
private def planeBumpHomeomorph (q₀ : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (v : ℝ × ℝ)
    (hv : ‖v‖ ≤ r / 2) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun z ↦ z + planeBump q₀ r z • v
  have hlip : ∀ z w : ℝ × ℝ, ‖planeBump q₀ r z • v - planeBump q₀ r w • v‖ ≤
      (1 / 2 : ℝ) * ‖z - w‖ := fun z w ↦ by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc |planeBump q₀ r z - planeBump q₀ r w| * ‖v‖
        ≤ (‖z - w‖ / r) * (r / 2) :=
          mul_le_mul (abs_planeBump_sub_le q₀ hr z w) hv (norm_nonneg v)
            (div_nonneg (norm_nonneg _) hr.le)
      _ = (1 / 2 : ℝ) * ‖z - w‖ := by field_simp [hr.ne']
  let T : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) := fun y z ↦ y - planeBump q₀ r z • v
  have hT : ∀ y, ContractingWith (1 / 2 : ℝ≥0) (T y) := fun y ↦ by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have heq : T y z - T y w = -(planeBump q₀ r z • v - planeBump q₀ r w • v) := by
      dsimp [T]; abel
    rw [heq, norm_neg]
    exact hlip z w
  let g : ℝ × ℝ → ℝ × ℝ := fun y ↦ (hT y).fixedPoint (T y)
  have hright : ∀ y, f (g y) = y := fun y ↦ by
    have hfix : y - planeBump q₀ r (g y) • v = g y := (hT y).fixedPoint_isFixedPt
    change g y + planeBump q₀ r (g y) • v = y
    exact (eq_add_of_sub_eq hfix).symm
  have hleft : ∀ z, g (f z) = z := fun z ↦ by
    have hfix : IsFixedPt (T (f z)) z := by
      change f z - planeBump q₀ r z • v = z
      dsimp [f]; abel
    exact ((hT (f z)).fixedPoint_unique hfix).symm
  have hf_cont : Continuous f :=
    continuous_id.add ((continuous_planeBump q₀ r).smul continuous_const)
  have hg_cont : Continuous g := by
    refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : g y₁ = y₁ - planeBump q₀ r (g y₁) • v := ((hT y₁).fixedPoint_isFixedPt).symm
    have h2 : g y₂ = y₂ - planeBump q₀ r (g y₂) • v := ((hT y₂).fixedPoint_isFixedPt).symm
    have heq : g y₁ - g y₂ =
        (y₁ - y₂) - (planeBump q₀ r (g y₁) • v - planeBump q₀ r (g y₂) • v) := by
      conv_lhs => rw [h1, h2]
      abel
    have hle : ‖g y₁ - g y₂‖ ≤ ‖y₁ - y₂‖ + (1 / 2 : ℝ) * ‖g y₁ - g y₂‖ :=
      calc ‖g y₁ - g y₂‖
          = ‖(y₁ - y₂) - (planeBump q₀ r (g y₁) • v - planeBump q₀ r (g y₂) • v)‖ :=
            congrArg norm heq
        _ ≤ ‖y₁ - y₂‖ + ‖planeBump q₀ r (g y₁) • v - planeBump q₀ r (g y₂) • v‖ :=
            norm_sub_le _ _
        _ ≤ ‖y₁ - y₂‖ + (1 / 2 : ℝ) * ‖g y₁ - g y₂‖ :=
            add_le_add le_rfl (hlip (g y₁) (g y₂))
    norm_num
    linarith
  exact
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hf_cont
      continuous_invFun := hg_cont }

private lemma planeBumpHomeomorph_self (q₀ : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (v : ℝ × ℝ)
    (hv : ‖v‖ ≤ r / 2) : planeBumpHomeomorph q₀ r hr v hv q₀ = q₀ + v := by
  change q₀ + planeBump q₀ r q₀ • v = q₀ + v
  simp [planeBump]

private lemma planeBumpHomeomorph_eq_self (q₀ : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (v : ℝ × ℝ)
    (hv : ‖v‖ ≤ r / 2) {z : ℝ × ℝ} (hz : z ∉ Metric.ball q₀ r) :
    planeBumpHomeomorph q₀ r hr v hv z = z := by
  change z + planeBump q₀ r z • v = z
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
  have h1 : 1 ≤ ‖z - q₀‖ / r := (one_le_div hr).2 hz
  have h0 : planeBump q₀ r z = 0 := max_eq_left (by linarith)
  simp [h0]

/-- Glue a map that is continuous on an open set `W` and equals the identity outside a closed
subset `K ⊆ W` into a globally continuous map. -/
private lemma continuous_of_eq_id_outside_closed {X : Type*} [TopologicalSpace X]
    {W K : Set X} (hWo : IsOpen W) (hKc : IsClosed K) (hKW : K ⊆ W)
    {f : X → X} (hcontW : ContinuousOn f W) (hsupp : ∀ x ∉ K, f x = x) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxW : x ∈ W
  · exact hcontW.continuousAt (hWo.mem_nhds hxW)
  · have hxKc : x ∈ Kᶜ := fun hxK ↦ hxW (hKW hxK)
    refine continuousAt_id.congr ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hxKc] with y hy
    exact (hsupp y hy).symm

/-- Every completely metrizable space locally homeomorphic to `ℝ × ℝ` is countable dense
homogeneous. -/
private theorem cdh_of_locally_plane {X : Type*} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X]
    (hloc : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ Nonempty (W ≃ₜ (ℝ × ℝ))) :
    CountableDenseHomogeneousSpace X := by
  classical
  have _ : T2Space X := inferInstance
  refine cdh_of_local_bump_homeomorphs fun x U hUo hxU ↦ ?_
  obtain ⟨W, hWo, hxW, ⟨e⟩⟩ := hloc x
  let q₀ : ℝ × ℝ := e ⟨x, hxW⟩
  let U' : Set (ℝ × ℝ) := e.symm ⁻¹' (Subtype.val ⁻¹' (U ∩ W))
  have hU'o : IsOpen U' :=
    ((hUo.inter hWo).preimage continuous_subtype_val).preimage e.symm.continuous
  have hq₀U' : q₀ ∈ U' := by
    change (e.symm (e ⟨x, hxW⟩)).val ∈ U ∩ W
    simpa using ⟨hxU, hxW⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hU'o q₀ hq₀U'
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hclball : Metric.closedBall q₀ r ⊆ U' :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  let V : Set X := Subtype.val '' (e.symm '' Metric.ball q₀ (r / 2))
  have hVo : IsOpen V := hWo.isOpenMap_subtype_val _ (e.symm.isOpenMap _ Metric.isOpen_ball)
  have hxV : x ∈ V := ⟨⟨x, hxW⟩, ⟨q₀, Metric.mem_ball_self (half_pos hr), by simp [q₀]⟩, rfl⟩
  have hVU : V ⊆ U := by
    rintro z ⟨w, ⟨q, hq, rfl⟩, rfl⟩
    exact (hclball (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hq))).1
  refine ⟨V, hVo, hxV, hVU, fun y hy ↦ ?_⟩
  obtain ⟨w, ⟨q, hqball, rfl⟩, rfl⟩ := hy
  have hv : ‖q - q₀‖ ≤ r / 2 := (dist_eq_norm q q₀ ▸ Metric.mem_ball.1 hqball).le
  let hb : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := planeBumpHomeomorph q₀ r hr (q - q₀) hv
  have hb_fix : ∀ p ∉ Metric.ball q₀ r, hb p = p :=
    fun p hp ↦ planeBumpHomeomorph_eq_self q₀ r hr (q - q₀) hv hp
  have hb_symm_fix : ∀ p ∉ Metric.ball q₀ r, hb.symm p = p := fun p hp ↦
    hb.injective (by simpa using (hb_fix p hp).symm)
  let K : Set X := Subtype.val '' (e.symm '' Metric.closedBall q₀ r)
  have hKc : IsClosed K :=
    (((isCompact_closedBall q₀ r).image e.symm.continuous).image continuous_subtype_val).isClosed
  have hKW : K ⊆ W := by
    rintro z ⟨u, _, rfl⟩
    exact u.property
  have hKU : K ⊆ U := by
    rintro z ⟨u, ⟨p, hp, rfl⟩, rfl⟩
    exact (hclball hp).1
  let fwd : X → X := fun z ↦ if hz : z ∈ W then (e.symm (hb (e ⟨z, hz⟩))).val else z
  let bwd : X → X := fun z ↦ if hz : z ∈ W then (e.symm (hb.symm (e ⟨z, hz⟩))).val else z
  have hfwd_supp : ∀ z ∉ K, fwd z = z := by
    intro z hzK
    by_cases hzW : z ∈ W
    · have hnotball : e ⟨z, hzW⟩ ∉ Metric.ball q₀ r := fun hmem ↦
        hzK ⟨⟨z, hzW⟩, ⟨e ⟨z, hzW⟩, Metric.ball_subset_closedBall hmem, by simp⟩, rfl⟩
      simp [fwd, hzW, hb_fix _ hnotball]
    · simp [fwd, hzW]
  have hbwd_supp : ∀ z ∉ K, bwd z = z := by
    intro z hzK
    by_cases hzW : z ∈ W
    · have hnotball : e ⟨z, hzW⟩ ∉ Metric.ball q₀ r := fun hmem ↦
        hzK ⟨⟨z, hzW⟩, ⟨e ⟨z, hzW⟩, Metric.ball_subset_closedBall hmem, by simp⟩, rfl⟩
      simp [bwd, hzW, hb_symm_fix _ hnotball]
    · simp [bwd, hzW]
  have hfwd_contW : ContinuousOn fwd W := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp
      (e.symm.continuous.comp (hb.continuous.comp e.continuous))).congr fun z ↦ ?_
    change (e.symm (hb (e z))).val = fwd z.val
    simp [fwd, z.property]
  have hbwd_contW : ContinuousOn bwd W := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp
      (e.symm.continuous.comp (hb.symm.continuous.comp e.continuous))).congr fun z ↦ ?_
    change (e.symm (hb.symm (e z))).val = bwd z.val
    simp [bwd, z.property]
  have hfwd_cont : Continuous fwd :=
    continuous_of_eq_id_outside_closed hWo hKc hKW hfwd_contW hfwd_supp
  have hbwd_cont : Continuous bwd :=
    continuous_of_eq_id_outside_closed hWo hKc hKW hbwd_contW hbwd_supp
  have hleft : LeftInverse bwd fwd := by
    intro z
    by_cases hzW : z ∈ W
    · have hmemW : fwd z ∈ W := by
        simp only [fwd, hzW, ↓reduceDIte]
        exact (e.symm (hb (e ⟨z, hzW⟩))).property
      simp only [bwd, hmemW, ↓reduceDIte]
      have hsub : (⟨fwd z, hmemW⟩ : W) = e.symm (hb (e ⟨z, hzW⟩)) :=
        Subtype.ext (by simp [fwd, hzW])
      rw [hsub, e.apply_symm_apply, hb.symm_apply_apply, e.symm_apply_apply]
    · simp [fwd, bwd, hzW]
  have hright : RightInverse bwd fwd := by
    intro z
    by_cases hzW : z ∈ W
    · have hmemW : bwd z ∈ W := by
        simp only [bwd, hzW, ↓reduceDIte]
        exact (e.symm (hb.symm (e ⟨z, hzW⟩))).property
      simp only [fwd, hmemW, ↓reduceDIte]
      have hsub : (⟨bwd z, hmemW⟩ : W) = e.symm (hb.symm (e ⟨z, hzW⟩)) :=
        Subtype.ext (by simp [bwd, hzW])
      rw [hsub, e.apply_symm_apply, hb.apply_symm_apply, e.symm_apply_apply]
    · simp [fwd, bwd, hzW]
  let h : X ≃ₜ X :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }
  refine ⟨h, ?_, fun z hzU ↦ hfwd_supp z (fun hzK ↦ hzU (hKU hzK))⟩
  change fwd x = (e.symm q).val
  simp only [fwd, hxW, ↓reduceDIte]
  have hbq : hb q₀ = q := by
    dsimp only [hb]
    rw [planeBumpHomeomorph_self]
    abel
  change (e.symm (hb q₀)).val = (e.symm q).val
  rw [hbq]

end GeneralHelpers

/-! ### Part 2: The Hairy Ball Theorem on `S²` (Milnor's analytic proof) -/

section HairyBall

/-- The subalgebra of `C(S², ℝ)` consisting of restrictions of `C¹` functions on `ℝ³`. -/
private def smoothRestrictionSubalgebra : Subalgebra ℝ C(S², ℝ) where
  carrier := {g : C(S², ℝ) | ∃ F : E₃ → ℝ, ContDiff ℝ 1 F ∧ ∀ x : S², F x = g x}
  mul_mem' := by
    rintro g₁ g₂ ⟨F₁, hF₁, h1⟩ ⟨F₂, hF₂, h2⟩
    exact ⟨fun z ↦ F₁ z * F₂ z, hF₁.mul hF₂, fun x ↦ by simp [h1 x, h2 x]⟩
  one_mem' := ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl⟩
  add_mem' := by
    rintro g₁ g₂ ⟨F₁, hF₁, h1⟩ ⟨F₂, hF₂, h2⟩
    exact ⟨fun z ↦ F₁ z + F₂ z, hF₁.add hF₂, fun x ↦ by simp [h1 x, h2 x]⟩
  zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩

/-- `smoothRestrictionSubalgebra` separates points of `S²` via the three coordinate projections. -/
private lemma separatesPoints_smoothRestrictionSubalgebra :
    smoothRestrictionSubalgebra.SeparatesPoints := by
  intro x y hxy
  have hne : (x : E₃) ≠ (y : E₃) := fun h ↦ hxy (Subtype.ext h)
  have hcoord : ∃ i : Fin 3, (x : E₃) i ≠ (y : E₃) i := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  obtain ⟨i, hi⟩ := hcoord
  let g : C(S², ℝ) :=
    ⟨fun z : S² ↦ (z : E₃) i, (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩
  have hproj_cd : ContDiff ℝ 1 (fun z : E₃ ↦ z i) :=
    (EuclideanSpace.proj i : E₃ →L[ℝ] ℝ).contDiff
  refine ⟨g, ⟨g, ⟨fun z : E₃ ↦ z i, hproj_cd, fun _ ↦ rfl⟩, rfl⟩, hi⟩

/-- The polynomial `(1 + X²)³` is not the square of any real polynomial. -/
private lemma one_add_X_sq_cube_ne_sq (P : ℝ[X]) : ((1 : ℝ[X]) + X ^ 2) ^ 3 ≠ P ^ 2 := by
  intro h
  have hC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) h
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X] at hC
  let Q : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hfac : (1 : ℂ[X]) + X ^ 2 = (X - C Complex.I) * (X + C Complex.I) := by
    have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination hI
  have h1 : ((X - C Complex.I) ^ 3 * (X + C Complex.I) ^ 3 : ℂ[X]) = Q ^ 2 := by
    calc (X - C Complex.I) ^ 3 * (X + C Complex.I) ^ 3
        = ((X - C Complex.I) * (X + C Complex.I)) ^ 3 := (mul_pow _ _ 3).symm
      _ = ((1 : ℂ[X]) + X ^ 2) ^ 3 := by rw [← hfac]
      _ = Q ^ 2 := hC
  have hne1 : (X - C Complex.I : ℂ[X]) ^ 3 ≠ 0 := pow_ne_zero 3 (X_sub_C_ne_zero Complex.I)
  have hne2 : (X + C Complex.I : ℂ[X]) ^ 3 ≠ 0 := by
    have hX : (X + C Complex.I : ℂ[X]) = X - C (-Complex.I) := by simp [sub_neg_eq_add]
    rw [hX]
    exact pow_ne_zero 3 (X_sub_C_ne_zero (-Complex.I))
  have hQne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, zero_pow (by norm_num)] at h1
    exact mul_ne_zero hne1 hne2 h1
  have hmL : rootMultiplicity Complex.I ((X - C Complex.I) ^ 3 * (X + C Complex.I) ^ 3) = 3 := by
    rw [rootMultiplicity_mul (mul_ne_zero hne1 hne2), rootMultiplicity_X_sub_C_pow]
    have hzero : rootMultiplicity Complex.I ((X + C Complex.I : ℂ[X]) ^ 3) = 0 := by
      apply rootMultiplicity_eq_zero
      simp only [IsRoot.def, eval_pow, eval_add, eval_X, eval_C]
      refine pow_ne_zero 3 ?_
      intro h2I
      have him := congrArg Complex.im h2I
      norm_num at him
    omega
  have hmR : rootMultiplicity Complex.I (Q ^ 2) = 2 * rootMultiplicity Complex.I Q := by
    rw [sq, rootMultiplicity_mul (mul_ne_zero hQne hQne)]
    omega
  rw [h1, hmR] at hmL
  omega

/-- Expanding `det(I + t • M)` for a `3 × 3` real matrix `M` as a degree-3 polynomial in `t`. -/
private lemma det_one_add_smul_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (1 + t • M).det =
      1 +
      (M 0 0 + M 1 1 + M 2 2) * t +
      (M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 +
        M 1 1 * M 2 2 - M 1 2 * M 2 1) * t ^ 2 +
      M.det * t ^ 3 := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- Step 1 of Milnor's Hairy Ball proof: given a nowhere-vanishing continuous tangent vector field
on `S²`, construct a `C¹` degree-1 homogeneous tangential unit-length vector field `u` on the open
shell `U = {1/4 < ‖z‖ < 4}` that is Lipschitz on the closed shell `B = {1/3 ≤ ‖z‖ ≤ 3}`. -/
private theorem hairy_ball_smooth_approx (v : S² → E₃) (hv : Continuous v)
    (htan : ∀ x : S², inner ℝ (v x) (x : E₃) = 0) (hnone : ∀ x : S², v x ≠ 0) :
    ∃ (u : E₃ → E₃) (L : ℝ), 0 < L ∧
      ContDiffOn ℝ 1 u {z : E₃ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 4} ∧
      (∀ z : E₃, z ≠ 0 → inner ℝ (u z) z = 0) ∧
      (∀ z : E₃, z ≠ 0 → ‖u z‖ = ‖z‖) ∧
      (∀ x ∈ {z : E₃ | 1 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 3},
        ∀ y ∈ {z : E₃ | 1 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 3}, ‖u y - u x‖ ≤ L * ‖y - x‖) := by
  -- Normalize `v` to a unit tangent vector field `v₀`.
  let v₀ : S² → E₃ := fun x ↦ ‖v x‖⁻¹ • v x
  have hv₀_cont : Continuous v₀ := (hv.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hnone x)).smul hv
  have hv₀_norm : ∀ x : S², ‖v₀ x‖ = 1 := fun x ↦ by
    dsimp [v₀]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hnone x))]
  have hv₀_tan : ∀ x : S², inner ℝ (v₀ x) (x : E₃) = 0 := fun x ↦ by
    dsimp [v₀]
    rw [real_inner_smul_left, htan x, mul_zero]
  -- Approximate each coordinate of `v₀` on `S²` by a `C¹` function on `ℝ³` via Stone–Weierstrass.
  have happrox : ∀ i : Fin 3, ∃ F : E₃ → ℝ, ContDiff ℝ 1 F ∧
      ∀ x : S², |F (x : E₃) - v₀ x i| < 1 / 10 := by
    intro i
    let fi : C(S², ℝ) := ⟨fun x ↦ v₀ x i, (EuclideanSpace.proj i).continuous.comp hv₀_cont⟩
    obtain ⟨⟨g, ⟨F, hFcd, hFg⟩⟩, hdist⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        smoothRestrictionSubalgebra separatesPoints_smoothRestrictionSubalgebra fi (1 / 10)
        (by norm_num)
    refine ⟨F, hFcd, fun x ↦ ?_⟩
    have h1 : ‖(g - fi) x‖ ≤ ‖g - fi‖ := ContinuousMap.norm_coe_le_norm (g - fi) x
    have h2 : ‖g - fi‖ < 1 / 10 := by simpa [dist_eq_norm] using hdist
    have hx' : |g x - v₀ x i| < 1 / 10 := by
      have h3 : |g x - v₀ x i| = ‖(g - fi) x‖ := by rw [Real.norm_eq_abs]; rfl
      linarith
    rwa [← hFg x] at hx'
  choose pCoord hpCoord_cd hpCoord_approx using happrox
  let p : E₃ → E₃ := fun z ↦ ∑ i : Fin 3, pCoord i z • EuclideanSpace.single i (1 : ℝ)
  have hp_cd : ContDiff ℝ 1 p :=
    ContDiff.sum fun i _ ↦ (hpCoord_cd i).smul contDiff_const
  have hp_apply : ∀ (z : E₃) (i : Fin 3), p z i = pCoord i z := fun z i ↦ by
    simp [p, EuclideanSpace.single, Pi.single_apply]
  have hp_approx : ∀ x : S², ‖p (x : E₃) - v₀ x‖ < 1 / 4 := fun x ↦ by
    have hsq : ‖p (x : E₃) - v₀ x‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin 3, ‖(p (x : E₃) - v₀ x) i‖ ^ 2 < (1 / 10 : ℝ) ^ 2 := fun i ↦ by
        rw [PiLp.sub_apply, hp_apply, Real.norm_eq_abs, sq_abs]
        have hlt := hpCoord_approx i x
        nlinarith [abs_nonneg (pCoord i (x : E₃) - v₀ x i), neg_abs_le (pCoord i (x : E₃) - v₀ x i),
          le_abs_self (pCoord i (x : E₃) - v₀ x i)]
      have hsum : ∑ i : Fin 3, ‖(p (x : E₃) - v₀ x) i‖ ^ 2 < 3 * (1 / 10 : ℝ) ^ 2 := by
        simp only [Fin.sum_univ_three]
        linarith [hcoord 0, hcoord 1, hcoord 2]
      linarith
    nlinarith [norm_nonneg (p (x : E₃) - v₀ x)]
  -- Project tangentially to get a `C¹` vector field `w` on `ℝ³` with norm `≥ 1/2` on `S²`.
  let w : E₃ → E₃ := fun z ↦ p z - inner ℝ (p z) z • z
  have hw_cd : ContDiff ℝ 1 w := hp_cd.sub ((hp_cd.inner ℝ contDiff_id).smul contDiff_id)
  have hw_tan : ∀ x : S², inner ℝ (w (x : E₃)) (x : E₃) = 0 := fun x ↦ by
    dsimp [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x]
    ring
  have hw_norm_ge : ∀ x : S², (1 / 2 : ℝ) ≤ ‖w (x : E₃)‖ := fun x ↦ by
    have hinner : |inner ℝ (p (x : E₃)) (x : E₃)| < 1 / 4 := by
      have heq : inner ℝ (p (x : E₃)) (x : E₃) = inner ℝ (p (x : E₃) - v₀ x) (x : E₃) := by
        rw [inner_sub_left, hv₀_tan x, sub_zero]
      rw [heq]
      calc |inner ℝ (p (x : E₃) - v₀ x) (x : E₃)|
          ≤ ‖p (x : E₃) - v₀ x‖ * ‖(x : E₃)‖ := abs_real_inner_le_norm _ _
        _ = ‖p (x : E₃) - v₀ x‖ := by rw [norm_eq_of_mem_sphere x, mul_one]
        _ < 1 / 4 := hp_approx x
    have hdiff : ‖w (x : E₃) - v₀ x‖ < 1 / 2 := by
      have heq : w (x : E₃) - v₀ x =
          (p (x : E₃) - v₀ x) - inner ℝ (p (x : E₃)) (x : E₃) • (x : E₃) := by
        dsimp [w]; abel
      rw [heq]
      calc ‖(p (x : E₃) - v₀ x) - inner ℝ (p (x : E₃)) (x : E₃) • (x : E₃)‖
          ≤ ‖p (x : E₃) - v₀ x‖ + ‖inner ℝ (p (x : E₃)) (x : E₃) • (x : E₃)‖ := norm_sub_le _ _
        _ = ‖p (x : E₃) - v₀ x‖ + |inner ℝ (p (x : E₃)) (x : E₃)| * ‖(x : E₃)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ = ‖p (x : E₃) - v₀ x‖ + |inner ℝ (p (x : E₃)) (x : E₃)| := by
            rw [norm_eq_of_mem_sphere x, mul_one]
        _ < 1 / 4 + 1 / 4 := add_lt_add (hp_approx x) hinner
        _ = 1 / 2 := by norm_num
    have htri := norm_sub_norm_le (v₀ x) (w (x : E₃))
    rw [hv₀_norm x, norm_sub_rev (v₀ x) (w (x : E₃))] at htri
    linarith
  -- Extend homogeneously of degree 1 to the open shell `U = {1/4 < ‖z‖ < 4}`.
  let U : Set E₃ := {z : E₃ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 4}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let unitOf (z : E₃) : E₃ := ‖z‖⁻¹ • z
  have hunit_mem : ∀ z : E₃, z ≠ 0 → unitOf z ∈ S² := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm]
    dsimp [unitOf]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hw_unit_ne : ∀ z : E₃, z ≠ 0 → w (unitOf z) ≠ 0 := fun z hz ↦ by
    have hge := hw_norm_ge ⟨unitOf z, hunit_mem z hz⟩
    exact norm_ne_zero_iff.1 (by linarith)
  let u : E₃ → E₃ := fun z ↦ (‖z‖ / ‖w (unitOf z)‖) • w (unitOf z)
  have hu_tan : ∀ z : E₃, z ≠ 0 → inner ℝ (u z) z = 0 := fun z hz ↦ by
    dsimp [u]
    have h1 : inner ℝ (w (unitOf z)) (unitOf z) = 0 := hw_tan ⟨unitOf z, hunit_mem z hz⟩
    have hz_eq : z = ‖z‖ • unitOf z := by
      dsimp [unitOf]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
    have h2 : inner ℝ (w (unitOf z)) z = 0 := by
      calc inner ℝ (w (unitOf z)) z
          = inner ℝ (w (unitOf z)) (‖z‖ • unitOf z) := congrArg _ hz_eq
        _ = ‖z‖ * inner ℝ (w (unitOf z)) (unitOf z) := real_inner_smul_right _ _ _
        _ = 0 := by rw [h1, mul_zero]
    rw [real_inner_smul_left, h2, mul_zero]
  have hu_norm : ∀ z : E₃, z ≠ 0 → ‖u z‖ = ‖z‖ := fun z hz ↦ by
    dsimp [u]
    have hwn : 0 < ‖w (unitOf z)‖ := norm_pos_iff.2 (hw_unit_ne z hz)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg z) hwn.le),
      div_mul_cancel₀ _ hwn.ne']
  have hu_cd : ContDiffOn ℝ 1 u U := by
    intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith [hz.1])
    have hnorm_cd : ContDiffAt ℝ 1 (fun y : E₃ ↦ ‖y‖) z := contDiffAt_id.norm ℝ hz0
    have hunit_cd : ContDiffAt ℝ 1 unitOf z :=
      (hnorm_cd.inv (norm_ne_zero_iff.2 hz0)).smul contDiffAt_id
    have hw_comp : ContDiffAt ℝ 1 (fun y : E₃ ↦ w (unitOf y)) z :=
      hw_cd.contDiffAt.comp z hunit_cd
    have hwnorm_cd : ContDiffAt ℝ 1 (fun y : E₃ ↦ ‖w (unitOf y)‖) z :=
      hw_comp.norm ℝ (hw_unit_ne z hz0)
    have hwnorm_ne : ‖w (unitOf z)‖ ≠ 0 := norm_ne_zero_iff.2 (hw_unit_ne z hz0)
    exact ((hnorm_cd.div hwnorm_cd hwnorm_ne).smul hw_comp).contDiffWithinAt
  have hu_fderiv : ∀ z ∈ U, HasFDerivAt u (fderiv ℝ u z) z := fun z hz ↦
    ((hu_cd.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hDu_cont : ContinuousOn (fderiv ℝ u) U :=
    hu_cd.continuousOn_fderiv_of_isOpen hUo le_rfl
  let B' : Set E₃ := {z : E₃ | 7 / 24 ≤ ‖z‖ ∧ ‖z‖ ≤ 19 / 6}
  have hB'_sub : B' ⊆ U := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hB'_closed : IsClosed B' :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hB'_cmp : IsCompact B' :=
    (isCompact_closedBall (0 : E₃) (19 / 6)).of_isClosed_subset hB'_closed fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ B', ‖fderiv ℝ u z‖ ≤ M := by
    obtain ⟨M₀, hM₀⟩ := hB'_cmp.exists_bound_of_continuousOn
      ((hDu_cont.mono hB'_sub).norm)
    refine ⟨max M₀ 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have h1 := hM₀ z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨M, _, hM⟩ := hM_ex
  let L : ℝ := max M 144
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 144) (le_max_right _ _)
  refine ⟨u, L, hL_pos, hu_cd, hu_tan, hu_norm, fun x hx y hy ↦ ?_⟩
  by_cases hclose : ‖y - x‖ ≤ 1 / 24
  · have hball_sub : Metric.closedBall x (1 / 24) ⊆ B' := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have htri1 : ‖x‖ - ‖z‖ ≤ ‖z - x‖ := by
        have := norm_sub_norm_le x z; rw [norm_sub_rev] at this; exact this
      have htri2 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
        have := norm_add_le (z - x) x; rwa [sub_add_cancel, add_comm] at this
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hbound := (convex_closedBall x (1 / 24)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := u) (f' := fderiv ℝ u) (C := M)
      (fun z hz ↦ (hu_fderiv z (hB'_sub (hball_sub hz))).hasFDerivWithinAt)
      (fun z hz ↦ hM z (hball_sub hz))
      (Metric.mem_closedBall_self (by norm_num))
      (by rwa [Metric.mem_closedBall, dist_eq_norm])
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · push Not at hclose
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by linarith [hx.1])
    have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by linarith [hy.1])
    calc ‖u y - u x‖ ≤ ‖u y‖ + ‖u x‖ := norm_sub_le _ _
      _ = ‖y‖ + ‖x‖ := by rw [hu_norm y hy0, hu_norm x hx0]
      _ ≤ 6 := by linarith [hx.2, hy.2]
      _ ≤ 144 * ‖y - x‖ := by linarith
      _ ≤ L * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Step 2 of Milnor's Hairy Ball proof: for `|t| < ε`, the map `x ↦ x + t • u x` sends the shell
`A = {1/2 ≤ ‖z‖ ≤ 1}` bijectively onto `√(1 + t²) • A`. -/
private theorem hairy_ball_image_shell {u : E₃ → E₃} {L : ℝ}
    (hu_tan : ∀ z : E₃, z ≠ 0 → inner ℝ (u z) z = 0)
    (hu_norm : ∀ z : E₃, z ≠ 0 → ‖u z‖ = ‖z‖)
    (hu_lip : ∀ x ∈ {z : E₃ | 1 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 3},
      ∀ y ∈ {z : E₃ | 1 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 3}, ‖u y - u x‖ ≤ L * ‖y - x‖)
    {t : ℝ} (ht20 : |t| < 1 / 20) (htL : |t| * L ≤ 1 / 2) :
    InjOn (fun x : E₃ ↦ x + t • u x) {z : E₃ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧
      (fun x : E₃ ↦ x + t • u x) '' {z : E₃ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} =
        Real.sqrt (1 + t ^ 2) • {z : E₃ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  let A : Set E₃ := {z : E₃ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  let B : Set E₃ := {z : E₃ | 1 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 3}
  have hAB : A ⊆ B := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let f : E₃ → E₃ := fun x ↦ x + t • u x
  let r : ℝ := Real.sqrt (1 + t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_ge : 1 ≤ r := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hr_lt : r < 2 := by
    have : 1 + t ^ 2 < 2 ^ 2 := by have := abs_lt.1 ht20; nlinarith
    calc r = Real.sqrt (1 + t ^ 2) := rfl
      _ < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by positivity) this
      _ = 2 := by rw [Real.sqrt_sq (by norm_num)]
  have hf_norm : ∀ x : E₃, x ≠ 0 → ‖f x‖ = r * ‖x‖ := fun x hx ↦ by
    have hsq : ‖f x‖ ^ 2 = (r * ‖x‖) ^ 2 := by
      dsimp [f, r]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm x hx,
        real_inner_smul_right, real_inner_comm (u x) x, hu_tan x hx, mul_zero, mul_zero,
        add_zero, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    nlinarith [norm_nonneg (f x), mul_nonneg hr_pos.le (norm_nonneg x)]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hsub : y - x = -(t • (u y - u x)) := by
      have h1 : (y - x) + t • (u y - u x) = 0 := by
        rw [smul_sub]
        calc (y - x) + (t • u y - t • u x) = (y + t • u y) - (x + t • u x) := by abel
          _ = 0 := sub_eq_zero.2 hxy.symm
      exact eq_neg_of_add_eq_zero_left h1
    have hnorm : ‖y - x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ :=
      calc ‖y - x‖ = ‖-(t • (u y - u x))‖ := congrArg norm hsub
        _ = |t| * ‖u y - u x‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (L * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (hu_lip x (hAB hx) y (hAB hy)) (abs_nonneg t)
        _ = (|t| * L) * ‖y - x‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖y - x‖ := mul_le_mul_of_nonneg_right htL (norm_nonneg _)
    have h0 : ‖y - x‖ = 0 := by linarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by linarith [hx.1])
      refine ⟨r⁻¹ • f x, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]⟩
      have hnr : ‖r⁻¹ • f x‖ = ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), hf_norm x hx0,
          ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      exact ⟨by rw [hnr]; exact hx.1, by rw [hnr]; exact hx.2⟩
    · rintro _ ⟨z, hz, rfl⟩
      let y : E₃ := r • z
      have hy_norm : ‖y‖ = r * ‖z‖ := by
        dsimp [y]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      have hy_lo : 1 / 2 ≤ ‖y‖ := by rw [hy_norm]; nlinarith [hz.1]
      have hy_hi : ‖y‖ < 2 := by rw [hy_norm]; nlinarith [hz.2, hr_lt]
      have hB_closed : IsClosed B :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      have _ : CompleteSpace B := hB_closed.completeSpace_coe
      have hmaps : ∀ x : B, y - t • u x.val ∈ B := by
        intro x
        have hx0 : x.val ≠ 0 := norm_ne_zero_iff.1 (by linarith [x.property.1])
        have htu : ‖t • u x.val‖ = |t| * ‖x.val‖ := by
          rw [norm_smul, Real.norm_eq_abs, hu_norm x.val hx0]
        have htu_lt : ‖t • u x.val‖ < 3 / 20 := by
          rw [htu]; nlinarith [x.property.2, abs_nonneg t]
        have hlo : 1 / 3 ≤ ‖y - t • u x.val‖ := by
          have := norm_sub_norm_le y (t • u x.val)
          linarith
        have hhi : ‖y - t • u x.val‖ ≤ 3 :=
          (norm_sub_le y (t • u x.val)).trans (by linarith)
        exact ⟨hlo, hhi⟩
      let T : B → B := fun x ↦ ⟨y - t • u x.val, hmaps x⟩
      have hT : ContractingWith (1 / 2 : ℝ≥0) T := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        have heq : (T x₁).val - (T x₂).val = -(t • (u x₁.val - u x₂.val)) := by
          dsimp [T]; rw [smul_sub]; abel
        rw [heq, norm_neg, norm_smul, Real.norm_eq_abs]
        calc |t| * ‖u x₁.val - u x₂.val‖
            ≤ |t| * (L * ‖x₁.val - x₂.val‖) :=
              mul_le_mul_of_nonneg_left
                (hu_lip x₂.val x₂.property x₁.val x₁.property) (abs_nonneg t)
          _ = (|t| * L) * ‖x₁.val - x₂.val‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖x₁.val - x₂.val‖ := mul_le_mul_of_nonneg_right htL (norm_nonneg _)
      have hB_ne : Nonempty B :=
        ⟨⟨EuclideanSpace.single 0 (1 : ℝ), by
          have h1 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E₃)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]
            simp [EuclideanSpace.single]
          exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩⟩⟩
      let xB : B := hT.fixedPoint T
      have hfix : y - t • u xB.val = xB.val := congrArg Subtype.val hT.fixedPoint_isFixedPt
      have hfx : f xB.val = y := by
        dsimp [f]
        exact (eq_add_of_sub_eq hfix).symm
      have hx0 : xB.val ≠ 0 := norm_ne_zero_iff.1 (by linarith [xB.property.1])
      have hxn : r * ‖xB.val‖ = r * ‖z‖ := by
        rw [← hf_norm xB.val hx0, hfx, hy_norm]
      have hxn' : ‖xB.val‖ = ‖z‖ := mul_left_cancel₀ hr_pos.ne' hxn
      exact ⟨xB.val, ⟨hxn' ▸ hz.1, hxn' ▸ hz.2⟩, hfx⟩

/-- Step 3 of Milnor's Hairy Ball proof: change of variables yields a degree-3 polynomial identity
for `(Real.sqrt (1 + t²))³ * V` on a small interval `(-ε, ε)`. -/
private theorem hairy_ball_volume_poly {u : E₃ → E₃} {L : ℝ} (hL_pos : 0 < L)
    (hu_cd : ContDiffOn ℝ 1 u {z : E₃ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 4})
    (hu_tan : ∀ z : E₃, z ≠ 0 → inner ℝ (u z) z = 0)
    (hu_norm : ∀ z : E₃, z ≠ 0 → ‖u z‖ = ‖z‖)
    (hu_lip : ∀ x ∈ {z : E₃ | 1 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 3},
      ∀ y ∈ {z : E₃ | 1 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 3}, ‖u y - u x‖ ≤ L * ‖y - x‖) :
    ∃ (ε V c₁ c₂ c₃ : ℝ), 0 < ε ∧ 0 < V ∧
      ∀ t : ℝ, |t| < ε →
        (Real.sqrt (1 + t ^ 2)) ^ 3 * V = V + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 := by
  let U : Set E₃ := {z : E₃ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 4}
  let A : Set E₃ := {z : E₃ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAU : A ⊆ U := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hu_fderiv : ∀ z ∈ U, HasFDerivAt u (fderiv ℝ u z) z := fun z hz ↦
    ((hu_cd.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hDu_cont : ContinuousOn (fderiv ℝ u) U :=
    hu_cd.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hA_meas : MeasurableSet A := hA_closed.measurableSet
  have hA_cmp : IsCompact A :=
    (isCompact_closedBall (0 : E₃) 1).of_isClosed_subset hA_closed fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hA_vol_pos : 0 < volume A := by
    let x₀ : E₃ := (3 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    have hsingle0 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E₃)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [EuclideanSpace.single]
    have hx₀_norm : ‖x₀‖ = 3 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsingle0, mul_one]
    have hball_sub : Metric.ball x₀ (1 / 8) ⊆ A := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have htri1 : ‖x₀‖ - ‖z‖ ≤ ‖z - x₀‖ := by
        have := norm_sub_norm_le x₀ z; rw [norm_sub_rev] at this; exact this
      have htri2 : ‖z‖ ≤ ‖x₀‖ + ‖z - x₀‖ := by
        have := norm_add_le (z - x₀) x₀; rwa [sub_add_cancel, add_comm] at this
      exact ⟨by linarith, by linarith⟩
    exact (Metric.measure_ball_pos volume x₀ (by norm_num)).trans_le (measure_mono hball_sub)
  have hA_vol_lt : volume A < ⊤ := hA_cmp.measure_lt_top
  let V : ℝ := (volume A).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hA_vol_pos.ne' hA_vol_lt.ne
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let matU (x : E₃) : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (fderiv ℝ u x).toLinearMap
  have hmatU_entry : ∀ (x : E₃) (i j : Fin 3),
      matU x i j = (fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) i := fun x i j ↦ by
    simp [matU, b, LinearMap.toMatrix_apply]
  have hmatU_cont : ∀ i j : Fin 3, ContinuousOn (fun x ↦ matU x i j) A := fun i j ↦ by
    have h1 : ContinuousOn (fun x ↦ fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) A :=
      (ContinuousLinearMap.apply ℝ E₃
        (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn
        (hDu_cont.mono hAU)
    exact ((EuclideanSpace.proj i).continuous.comp_continuousOn h1).congr fun x _ ↦
      hmatU_entry x i j
  let a₁ : E₃ → ℝ := fun x ↦ matU x 0 0 + matU x 1 1 + matU x 2 2
  let a₂ : E₃ → ℝ := fun x ↦
    matU x 0 0 * matU x 1 1 - matU x 0 1 * matU x 1 0 +
    matU x 0 0 * matU x 2 2 - matU x 0 2 * matU x 2 0 +
    matU x 1 1 * matU x 2 2 - matU x 1 2 * matU x 2 1
  let a₃ : E₃ → ℝ := fun x ↦ (matU x).det
  have ha₁_cont : ContinuousOn a₁ A :=
    ((hmatU_cont 0 0).add (hmatU_cont 1 1)).add (hmatU_cont 2 2)
  have ha₂_cont : ContinuousOn a₂ A :=
    ((((((hmatU_cont 0 0).mul (hmatU_cont 1 1)).sub ((hmatU_cont 0 1).mul (hmatU_cont 1 0))).add
      ((hmatU_cont 0 0).mul (hmatU_cont 2 2))).sub ((hmatU_cont 0 2).mul (hmatU_cont 2 0))).add
      ((hmatU_cont 1 1).mul (hmatU_cont 2 2))).sub ((hmatU_cont 1 2).mul (hmatU_cont 2 1))
  have ha₃_cont : ContinuousOn a₃ A := by
    have heq : a₃ = fun x ↦
        matU x 0 0 * matU x 1 1 * matU x 2 2 - matU x 0 0 * matU x 1 2 * matU x 2 1 -
        matU x 0 1 * matU x 1 0 * matU x 2 2 + matU x 0 1 * matU x 1 2 * matU x 2 0 +
        matU x 0 2 * matU x 1 0 * matU x 2 1 - matU x 0 2 * matU x 1 1 * matU x 2 0 := by
      ext x; dsimp [a₃]; rw [Matrix.det_fin_three]
    rw [heq]
    exact (((((((hmatU_cont 0 0).mul (hmatU_cont 1 1)).mul (hmatU_cont 2 2)).sub
      (((hmatU_cont 0 0).mul (hmatU_cont 1 2)).mul (hmatU_cont 2 1))).sub
      (((hmatU_cont 0 1).mul (hmatU_cont 1 0)).mul (hmatU_cont 2 2))).add
      (((hmatU_cont 0 1).mul (hmatU_cont 1 2)).mul (hmatU_cont 2 0))).add
      (((hmatU_cont 0 2).mul (hmatU_cont 1 0)).mul (hmatU_cont 2 1))).sub
      (((hmatU_cont 0 2).mul (hmatU_cont 1 1)).mul (hmatU_cont 2 0))
  have ha₁_int : IntegrableOn a₁ A volume := ha₁_cont.integrableOn_compact hA_cmp
  have ha₂_int : IntegrableOn a₂ A volume := ha₂_cont.integrableOn_compact hA_cmp
  have ha₃_int : IntegrableOn a₃ A volume := ha₃_cont.integrableOn_compact hA_cmp
  have h1_int : IntegrableOn (fun _ : E₃ ↦ (1 : ℝ)) A volume :=
    continuousOn_const.integrableOn_compact hA_cmp
  obtain ⟨C₁, hC₁⟩ := hA_cmp.exists_bound_of_continuousOn ha₁_cont
  obtain ⟨C₂, hC₂⟩ := hA_cmp.exists_bound_of_continuousOn ha₂_cont
  obtain ⟨C₃, hC₃⟩ := hA_cmp.exists_bound_of_continuousOn ha₃_cont
  let Ctot : ℝ := max C₁ 0 + max C₂ 0 + max C₃ 0 + 1
  have hCtot_pos : 0 < Ctot := by
    dsimp [Ctot]
    linarith [le_max_right C₁ 0, le_max_right C₂ 0, le_max_right C₃ 0]
  let ε : ℝ := min (1 / 20) (min (1 / (2 * L)) (1 / (2 * Ctot)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_20 : ε ≤ 1 / 20 := min_le_left _ _
  have hε_L : ε * L ≤ 1 / 2 := by
    have hle : ε ≤ 1 / (2 * L) := (min_le_right _ _).trans (min_le_left _ _)
    calc ε * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right hle hL_pos.le
      _ = 1 / 2 := by field_simp [hL_pos.ne']
  have hε_C : ε * Ctot ≤ 1 / 2 := by
    have hle : ε ≤ 1 / (2 * Ctot) := (min_le_right _ _).trans (min_le_right _ _)
    calc ε * Ctot ≤ (1 / (2 * Ctot)) * Ctot := mul_le_mul_of_nonneg_right hle hCtot_pos.le
      _ = 1 / 2 := by field_simp [hCtot_pos.ne']
  refine ⟨ε, V, ∫ x in A, a₁ x ∂volume, ∫ x in A, a₂ x ∂volume, ∫ x in A, a₃ x ∂volume,
    hε_pos, hV_pos, fun t ht ↦ ?_⟩
  have ht20 : |t| < 1 / 20 := ht.trans_le hε_20
  have htL : |t| * L ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.le hL_pos.le).trans hε_L
  obtain ⟨hf_inj, hf_image⟩ := hairy_ball_image_shell hu_tan hu_norm hu_lip ht20 htL
  let f : E₃ → E₃ := fun x ↦ x + t • u x
  let r : ℝ := Real.sqrt (1 + t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hf_deriv : ∀ x ∈ A,
      HasFDerivWithinAt f (ContinuousLinearMap.id ℝ E₃ + t • fderiv ℝ u x) A x := fun x hx ↦
    ((hasFDerivAt_id x).add ((hu_fderiv x (hAU hx)).const_smul t)).hasFDerivWithinAt
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hA_meas hf_deriv hf_inj
    (fun _ ↦ (1 : ℝ))
  have hLHS : ∫ _ in f '' A, (1 : ℝ) ∂volume = r ^ 3 * V := by
    rw [hf_image, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.addHaar_smul volume r A, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      abs_of_pos (pow_pos hr_pos 3)]
  have hdet_eq : ∀ x ∈ A, (ContinuousLinearMap.id ℝ E₃ + t • fderiv ℝ u x).det =
      1 + a₁ x * t + a₂ x * t ^ 2 + a₃ x * t ^ 3 := fun x _ ↦ by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b
        (ContinuousLinearMap.id ℝ E₃ + t • fderiv ℝ u x).toLinearMap =
        1 + t • matU x := by
      simp [matU, map_add, map_smul]
    rw [hmat, det_one_add_smul_fin_three]
  have hdet_nonneg : ∀ x ∈ A, 0 ≤ (ContinuousLinearMap.id ℝ E₃ + t • fderiv ℝ u x).det := by
    intro x hx
    rw [hdet_eq x hx]
    have h1 : |a₁ x| ≤ max C₁ 0 :=
      (by simpa [Real.norm_eq_abs] using hC₁ x hx : |a₁ x| ≤ C₁).trans (le_max_left _ _)
    have h2 : |a₂ x| ≤ max C₂ 0 :=
      (by simpa [Real.norm_eq_abs] using hC₂ x hx : |a₂ x| ≤ C₂).trans (le_max_left _ _)
    have h3 : |a₃ x| ≤ max C₃ 0 :=
      (by simpa [Real.norm_eq_abs] using hC₃ x hx : |a₃ x| ≤ C₃).trans (le_max_left _ _)
    have ht1 : |t| ≤ 1 := by linarith
    have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have ht3 : |t| ^ 3 ≤ |t| := by nlinarith [abs_nonneg t]
    have hbound : |a₁ x * t + a₂ x * t ^ 2 + a₃ x * t ^ 3| ≤ 1 / 2 :=
      calc |a₁ x * t + a₂ x * t ^ 2 + a₃ x * t ^ 3|
          ≤ |a₁ x * t + a₂ x * t ^ 2| + |a₃ x * t ^ 3| := abs_add_le _ _
        _ ≤ |a₁ x * t| + |a₂ x * t ^ 2| + |a₃ x * t ^ 3| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |a₁ x| * |t| + |a₂ x| * |t| ^ 2 + |a₃ x| * |t| ^ 3 := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
        _ ≤ max C₁ 0 * |t| + max C₂ 0 * |t| + max C₃ 0 * |t| := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
            · exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans
                (mul_le_mul_of_nonneg_left ht2 (le_max_right C₂ 0))
            · exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans
                (mul_le_mul_of_nonneg_left ht3 (le_max_right C₃ 0))
        _ ≤ Ctot * |t| := by
            dsimp [Ctot]; nlinarith [abs_nonneg t]
        _ ≤ Ctot * ε := mul_le_mul_of_nonneg_left ht.le hCtot_pos.le
        _ ≤ 1 / 2 := by linarith
    linarith [neg_abs_le (a₁ x * t + a₂ x * t ^ 2 + a₃ x * t ^ 3)]
  have hRHS : ∫ x in A, |(ContinuousLinearMap.id ℝ E₃ + t • fderiv ℝ u x).det| • (1 : ℝ) ∂volume =
      V + (∫ x in A, a₁ x ∂volume) * t + (∫ x in A, a₂ x ∂volume) * t ^ 2 +
      (∫ x in A, a₃ x ∂volume) * t ^ 3 := by
    have hcongr : EqOn
        (fun x ↦ |(ContinuousLinearMap.id ℝ E₃ + t • fderiv ℝ u x).det| • (1 : ℝ))
        (fun x ↦ (1 : ℝ) + a₁ x * t + a₂ x * t ^ 2 + a₃ x * t ^ 3) A := fun x hx ↦ by
      dsimp only
      rw [smul_eq_mul, mul_one, abs_of_nonneg (hdet_nonneg x hx), hdet_eq x hx]
    rw [setIntegral_congr_fun hA_meas hcongr]
    have hi1 : IntegrableOn (fun x ↦ a₁ x * t) A volume := ha₁_int.mul_const t
    have hi2 : IntegrableOn (fun x ↦ a₂ x * t ^ 2) A volume := ha₂_int.mul_const (t ^ 2)
    have hi3 : IntegrableOn (fun x ↦ a₃ x * t ^ 3) A volume := ha₃_int.mul_const (t ^ 3)
    have h12 : IntegrableOn (fun x ↦ (1 : ℝ) + a₁ x * t) A volume := h1_int.add hi1
    have h123 : IntegrableOn (fun x ↦ (1 : ℝ) + a₁ x * t + a₂ x * t ^ 2) A volume := h12.add hi2
    rw [integral_add h123 hi3, integral_add h12 hi2, integral_add h1_int hi1,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      integral_mul_const, integral_mul_const, integral_mul_const]
  rw [hLHS, hRHS] at hcov
  exact hcov

/-- **The Hairy Ball Theorem on `S²`**: every continuous tangent vector field on the two-sphere
vanishes at some point (proved via Milnor's 1978 analytic proof). -/
theorem hairy_ball_sphere2 (v : S² → E₃) (hv : Continuous v)
    (htan : ∀ x : S², inner ℝ (v x) (x : E₃) = 0) :
    ∃ x : S², v x = 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨u, L, hL_pos, hu_cd, hu_tan, hu_norm, hu_lip⟩ :=
    hairy_ball_smooth_approx v hv htan hnone
  obtain ⟨ε, V, c₁, c₂, c₃, hε_pos, hV_pos, hvol_eq⟩ :=
    hairy_ball_volume_poly hL_pos hu_cd hu_tan hu_norm hu_lip
  let P : ℝ[X] := C 1 + C (c₁ / V) * X + C (c₂ / V) * X ^ 2 + C (c₃ / V) * X ^ 3
  have hroots : ∀ t ∈ Ioo (-ε) ε, (((1 : ℝ[X]) + X ^ 2) ^ 3 - P ^ 2).IsRoot t := by
    intro t ht
    have hve := hvol_eq t (abs_lt.2 ht)
    have hPeval : P.eval t = 1 + (c₁ / V) * t + (c₂ / V) * t ^ 2 + (c₃ / V) * t ^ 3 := by
      simp [P]
    have hdiv : (Real.sqrt (1 + t ^ 2)) ^ 3 = P.eval t := by
      rw [hPeval]
      have hVne : V ≠ 0 := hV_pos.ne'
      have : (Real.sqrt (1 + t ^ 2)) ^ 3 * V =
          (1 + (c₁ / V) * t + (c₂ / V) * t ^ 2 + (c₃ / V) * t ^ 3) * V := by
        rw [hve]; field_simp [hVne]
      exact mul_right_cancel₀ hVne this
    have hsq : (1 + t ^ 2) ^ 3 = (P.eval t) ^ 2 := by
      rw [← hdiv]
      calc (1 + t ^ 2) ^ 3 = (Real.sqrt (1 + t ^ 2) ^ 2) ^ 3 := by
            rw [Real.sq_sqrt (by positivity)]
        _ = (Real.sqrt (1 + t ^ 2) ^ 3) ^ 2 := by ring
    simp [IsRoot.def, hsq]
  have hQ0 : ((1 : ℝ[X]) + X ^ 2) ^ 3 - P ^ 2 = 0 := by
    by_contra hne
    have hfin : ({t : ℝ | (((1 : ℝ[X]) + X ^ 2) ^ 3 - P ^ 2).IsRoot t}).Finite :=
      (((1 : ℝ[X]) + X ^ 2) ^ 3 - P ^ 2).roots.toFinset.finite_toSet.subset fun t ht ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact ht
    exact (Set.Ioo_infinite (by linarith : -ε < ε)) (hfin.subset hroots)
  exact one_add_X_sq_cube_ne_sq P (sub_eq_zero.1 hQ0)

end HairyBall

/-! ### Part 3: Householder reflections, homogeneity, bihomogeneity, and non-rigidity -/

section Reflections

/-- Householder reflection of `ℝ³` across the hyperplane orthogonal to `d`. -/
private def householder (d : E₃) (z : E₃) : E₃ :=
  z - (2 * inner ℝ z d / ‖d‖ ^ 2) • d

private lemma householder_continuous (d : E₃) : Continuous (householder d) := by
  have h1 : Continuous (fun z : E₃ ↦ inner ℝ z d) := continuous_id.inner continuous_const
  exact continuous_id.sub (((continuous_const.mul h1).div_const _).smul continuous_const)

private lemma householder_smul (d : E₃) (a : ℝ) (z : E₃) :
    householder d (a • z) = a • householder d z := by
  dsimp [householder]
  rw [real_inner_smul_left, smul_sub, smul_smul]
  congr 2
  ring

private lemma householder_invol {d : E₃} (hd : d ≠ 0) (z : E₃) :
    householder d (householder d z) = z := by
  have hn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  dsimp [householder]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcoeff : 2 * (inner ℝ z d - 2 * inner ℝ z d / ‖d‖ ^ 2 * ‖d‖ ^ 2) / ‖d‖ ^ 2 =
      -(2 * inner ℝ z d / ‖d‖ ^ 2) := by
    field_simp [hn]; ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householder_norm {d : E₃} (hd : d ≠ 0) (z : E₃) :
    ‖householder d z‖ = ‖z‖ := by
  have hn : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  have hsq : ‖householder d z‖ ^ 2 = ‖z‖ ^ 2 := by
    dsimp [householder]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hn]
    ring
  nlinarith [norm_nonneg (householder d z), norm_nonneg z]

private lemma householder_swap_left {x y : S²} (hxy : x ≠ y) :
    householder ((x : E₃) - (y : E₃)) (x : E₃) = (y : E₃) := by
  have hd : (x : E₃) - (y : E₃) ≠ 0 := sub_ne_zero.2 fun h ↦ hxy (Subtype.ext h)
  have hn : ‖(x : E₃) - (y : E₃)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  have h2inner : 2 * inner ℝ (x : E₃) ((x : E₃) - (y : E₃)) = ‖(x : E₃) - (y : E₃)‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
    ring
  dsimp [householder]
  rw [h2inner, div_self hn, one_smul, sub_sub_cancel]

/-- Reflection homeomorphism of `S²` induced by a Householder reflection along `d ≠ 0`. -/
private def sphereReflection {d : E₃} (hd : d ≠ 0) : S² ≃ₜ S² where
  toFun z := ⟨householder d z.val, by
    rw [mem_sphere_zero_iff_norm, householder_norm hd, norm_eq_of_mem_sphere z]⟩
  invFun z := ⟨householder d z.val, by
    rw [mem_sphere_zero_iff_norm, householder_norm hd, norm_eq_of_mem_sphere z]⟩
  left_inv z := Subtype.ext (householder_invol hd z.val)
  right_inv z := Subtype.ext (householder_invol hd z.val)
  continuous_toFun := ((householder_continuous d).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((householder_continuous d).comp continuous_subtype_val).subtype_mk _

/-- The two-sphere `S²` is bihomogeneous. -/
theorem sphere_bihomogeneous : BihomogeneousSpace S² := by
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact ⟨Homeomorph.refl S², rfl, rfl⟩
  · have hd : (x : E₃) - (y : E₃) ≠ 0 := sub_ne_zero.2 fun h ↦ hxy (Subtype.ext h)
    refine ⟨sphereReflection hd, Subtype.ext (householder_swap_left hxy), ?_⟩
    have h1 : sphereReflection hd x = y := Subtype.ext (householder_swap_left hxy)
    calc sphereReflection hd y = sphereReflection hd (sphereReflection hd x) := by rw [h1]
      _ = x := (sphereReflection hd).left_inv x

/-- The two-sphere `S²` is homogeneous. -/
theorem sphere_homogeneous : HomogeneousSpace S² := by
  have _ : BihomogeneousSpace S² := sphere_bihomogeneous
  exact bihomogeneous_homogeneous

/-- The antipodal homeomorphism `x ↦ -x` of `S²`. -/
private def sphereAntipodal : S² ≃ₜ S² where
  toFun x := ⟨-(x : E₃), by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_of_mem_sphere x]⟩
  invFun x := ⟨-(x : E₃), by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_of_mem_sphere x]⟩
  left_inv x := Subtype.ext (neg_neg _)
  right_inv x := Subtype.ext (neg_neg _)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk
    (fun x ↦ by
      rw [mem_sphere_zero_iff_norm]
      change ‖-(x : E₃)‖ = 1
      rw [norm_neg, norm_eq_of_mem_sphere x])
  continuous_invFun := continuous_subtype_val.neg.subtype_mk
    (fun x ↦ by
      rw [mem_sphere_zero_iff_norm]
      change ‖-(x : E₃)‖ = 1
      rw [norm_neg, norm_eq_of_mem_sphere x])

private lemma sphereAntipodal_invol (x : S²) : sphereAntipodal (sphereAntipodal x) = x :=
  Subtype.ext (neg_neg _)

/-- The two-sphere `S²` is not rigid (witnessed by the antipodal map). -/
theorem sphere_not_rigid : ¬RigidSpace S² := by
  intro hrig
  obtain ⟨x⟩ := Sphere.nonempty
  have h1 : sphereAntipodal x = x := by rw [RigidSpace.out sphereAntipodal]; rfl
  have hx0 : (x : E₃) = 0 := by
    have hneg : -(x : E₃) = (x : E₃) := by
      have := congrArg Subtype.val h1
      simpa [sphereAntipodal] using this
    have : (2 : ℝ) • (x : E₃) = 0 := by
      rw [two_smul]
      exact (eq_neg_iff_add_eq_zero.1 hneg.symm)
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have hnorm := norm_eq_of_mem_sphere x
  rw [hx0, norm_zero] at hnorm
  norm_num at hnorm

/-- Reflection homeomorphism of `ℝP²` induced by a Householder reflection along `d ≠ 0`. -/
private def rp2Reflection {d : E₃} (hd : d ≠ 0) : RealProjectivePlane ≃ₜ RealProjectivePlane := by
  have hne : ∀ v : E₃, v ≠ 0 → householder d v ≠ 0 := fun v hv ↦ by
    rw [← norm_ne_zero_iff, householder_norm hd]
    exact norm_ne_zero_iff.2 hv
  let f : RealProjectivePlane → RealProjectivePlane :=
    Projectivization.lift
      (fun v ↦ Projectivization.mk ℝ (householder d v.val) (hne v.val v.property))
      (fun v w a ha ↦ by
        refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨(a : ℝ), ?_⟩
        rw [← householder_smul, ← ha])
  have hf_mk : ∀ (v : E₃) (hv : v ≠ 0),
      f (Projectivization.mk ℝ v hv) = Projectivization.mk ℝ (householder d v) (hne v hv) :=
    fun v hv ↦ rfl
  have hf_cont : Continuous f := by
    refine Projectivization.continuous_iff.2 ?_
    exact Projectivization.continuous_mk
      ((householder_continuous d).comp continuous_subtype_val)
      (fun v ↦ hne v.val v.property)
  have hf_invol : ∀ p : RealProjectivePlane, f (f p) = p := by
    intro p
    induction p using Projectivization.ind with | h v hv =>
    rw [hf_mk, hf_mk]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, by simp [householder_invol hd v]⟩
  exact
    { toFun := f
      invFun := f
      left_inv := hf_invol
      right_inv := hf_invol
      continuous_toFun := hf_cont
      continuous_invFun := hf_cont }

/-- The real projective plane `ℝP²` is bihomogeneous. -/
theorem realProjectivePlane_bihomogeneous : BihomogeneousSpace RealProjectivePlane := by
  refine ⟨fun p q ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq
    exact ⟨Homeomorph.refl RealProjectivePlane, rfl, rfl⟩
  · obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_ofSphere p
    obtain ⟨y, rfl⟩ := RealProjectivePlane.surjective_ofSphere q
    have hxy : x ≠ y := fun h ↦ hpq (congrArg RealProjectivePlane.ofSphere h)
    have hd : (x : E₃) - (y : E₃) ≠ 0 := sub_ne_zero.2 fun h ↦ hxy (Subtype.ext h)
    have h1 : rp2Reflection hd (RealProjectivePlane.ofSphere x) =
        RealProjectivePlane.ofSphere y := by
      change Projectivization.mk ℝ (householder ((x : E₃) - (y : E₃)) (x : E₃)) _ =
        Projectivization.mk ℝ (y : E₃) _
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
      simp [householder_swap_left hxy]
    refine ⟨rp2Reflection hd, h1, ?_⟩
    have hinvol : ∀ p, rp2Reflection hd (rp2Reflection hd p) = p := fun p ↦
      (rp2Reflection hd).left_inv p
    calc rp2Reflection hd (RealProjectivePlane.ofSphere y)
        = rp2Reflection hd (rp2Reflection hd (RealProjectivePlane.ofSphere x)) := by rw [h1]
      _ = RealProjectivePlane.ofSphere x := hinvol _

/-- The real projective plane `ℝP²` is homogeneous. -/
theorem realProjectivePlane_homogeneous : HomogeneousSpace RealProjectivePlane := by
  have _ : BihomogeneousSpace RealProjectivePlane := realProjectivePlane_bihomogeneous
  exact bihomogeneous_homogeneous

/-- The real projective plane `ℝP²` is not rigid. -/
theorem realProjectivePlane_not_rigid : ¬RigidSpace RealProjectivePlane := by
  intro _
  have _ : Nontrivial RealProjectivePlane := RealProjectivePlane.nontrivial
  obtain ⟨p, q, hpq⟩ := exists_pair_ne RealProjectivePlane
  obtain ⟨h, hh⟩ := realProjectivePlane_bihomogeneous.out p q
  have hid : h p = p := by rw [RigidSpace.out h]; rfl
  exact hpq (hid.symm.trans hh.1)

end Reflections

/-! ### Part 4: Remaining Polish-space properties of `S²` -/

section SphereProperties

/-- The two-sphere `S²` does not admit a topological group structure (corollary of the Hairy Ball
Theorem). -/
theorem sphere_not_admitsTopologicalGroupStructure : ¬AdmitsTopologicalGroupStructure S² := by
  rintro ⟨g, hg⟩
  let _ : Group S² := g
  have _ : IsTopologicalGroup S² := hg
  have _ : ConnectedSpace S² := Sphere.pathConnectedSpace.connectedSpace
  have _ : Nontrivial S² := Sphere.nontrivial
  let O : Set (S² × S²) := {p | ‖((p.1 * p.2 : S²) : E₃) - (p.2 : E₃)‖ < 1}
  have hOo : IsOpen O := by
    have h1 : Continuous (fun p : S² × S² ↦ ((p.1 * p.2 : S²) : E₃)) :=
      continuous_subtype_val.comp continuous_mul
    have h2 : Continuous (fun p : S² × S² ↦ (p.2 : E₃)) :=
      continuous_subtype_val.comp continuous_snd
    exact isOpen_lt (h1.sub h2).norm continuous_const
  have h1O : {(1 : S²)} ×ˢ (univ : Set S²) ⊆ O := by
    rintro ⟨a, x⟩ ⟨ha, _⟩
    have hae : a = 1 := ha
    subst hae
    change ‖(((1 : S²) * x : S²) : E₃) - (x : E₃)‖ < 1
    rw [one_mul, sub_self, norm_zero]
    exact zero_lt_one
  obtain ⟨U, V, hUo, _, h1U, hVuniv, hUO⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hOo h1O
  have hex : ∃ a ∈ U, a ≠ (1 : S²) := by
    by_contra hnone
    push Not at hnone
    have hUeq : U = {1} := Subset.antisymm (fun a ha ↦ hnone a ha) h1U
    have hclopen : IsClopen ({(1 : S²)} : Set S²) := ⟨isClosed_singleton, hUeq ▸ hUo⟩
    rcases isClopen_iff.1 hclopen with h0 | h1
    · exact (singleton_nonempty (1 : S²)).ne_empty h0
    · obtain ⟨y, hy⟩ := exists_ne (1 : S²)
      have : y ∈ ({(1 : S²)} : Set S²) := h1 ▸ trivial
      exact hy this
  obtain ⟨a, haU, hae⟩ := hex
  have hdist : ∀ x : S², ‖((a * x : S²) : E₃) - (x : E₃)‖ < 1 := fun x ↦ by
    have hmem : (a, x) ∈ O := hUO (mk_mem_prod haU (hVuniv (mem_univ x)))
    exact hmem
  let v : S² → E₃ :=
    fun x ↦ ((a * x : S²) : E₃) - inner ℝ ((a * x : S²) : E₃) (x : E₃) • (x : E₃)
  have hv_cont : Continuous v := by
    have hax : Continuous (fun x : S² ↦ ((a * x : S²) : E₃)) :=
      continuous_subtype_val.comp (continuous_mul.comp (continuous_const.prodMk continuous_id))
    have hin : Continuous (fun x : S² ↦ inner ℝ ((a * x : S²) : E₃) (x : E₃)) :=
      hax.inner continuous_subtype_val
    exact hax.sub (hin.smul continuous_subtype_val)
  have hv_tan : ∀ x : S², inner ℝ (v x) (x : E₃) = 0 := fun x ↦ by
    dsimp [v]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x]
    ring
  obtain ⟨x, hx⟩ := hairy_ball_sphere2 v hv_cont hv_tan
  set c : ℝ := inner ℝ ((a * x : S²) : E₃) (x : E₃)
  have heq : ((a * x : S²) : E₃) = c • (x : E₃) := sub_eq_zero.1 hx
  have hnorm : |c| = 1 := by
    have h1 := congrArg norm heq
    rw [norm_eq_of_mem_sphere (a * x), norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere x, mul_one] at h1
    exact h1.symm
  rcases abs_eq (zero_le_one' ℝ) |>.1 hnorm with hc | hc
  · have hax : a * x = x := Subtype.ext (by rwa [hc, one_smul] at heq)
    exact hae (mul_eq_right.1 hax)
  · have hax : ((a * x : S²) : E₃) = -(x : E₃) := by rwa [hc, neg_one_smul] at heq
    have hd : ‖((a * x : S²) : E₃) - (x : E₃)‖ = 2 := by
      rw [hax]
      have : -(x : E₃) - (x : E₃) = (-2 : ℝ) • (x : E₃) := by
        rw [neg_smul, two_smul]; abel
      rw [this, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere x]
      norm_num
    linarith [hdist x]

/-- The two-sphere `S²` is not contractible (deduced from Brouwer's fixed-point theorem on
`[0, 1]³`). -/
theorem sphere_not_contractible : ¬ContractibleSpace S² := by
  intro _
  obtain ⟨p₀, ⟨H⟩⟩ := id_nullhomotopic S²
  -- `H : ContinuousMap.Homotopy (ContinuousMap.id S²) (ContinuousMap.const S² p₀)`
  -- Map `y ∈ [-1, 1]³` (`Fin 3 → ℝ` with `‖y‖ ≤ 1`) to `S²` via `H(1 - ‖y‖, y / ‖y‖₂)` for `y ≠ 0`
  -- and `p₀` at `0`.
  let toE (y : Fin 3 → ℝ) : E₃ := WithLp.toLp 2 y
  have htoE_cont : Continuous toE := PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)
  have htoE_ne : ∀ y : Fin 3 → ℝ, y ≠ 0 → toE y ≠ 0 := fun y hy h0 ↦
    hy (funext fun i ↦ congrArg (fun v : E₃ ↦ v i) h0)
  let r : (Fin 3 → unitInterval) → S² := fun q ↦
    let y : Fin 3 → ℝ := fun i ↦ 2 * (q i : ℝ) - 1
    if hy : y = 0 then p₀
    else
      have hyn : 0 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 := by
        refine ⟨norm_nonneg y, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_⟩
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(q i).property.1], by linarith [(q i).property.2]⟩
      let t : unitInterval := ⟨1 - ‖y‖, by linarith [hyn.2], by linarith [hyn.1]⟩
      let u : S² := ⟨‖toE y‖⁻¹ • toE y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (htoE_ne y hy))]⟩
      H (t, u)
  have hr_cont : Continuous r := by
    let Y : (Fin 3 → unitInterval) → (Fin 3 → ℝ) := fun q i ↦ 2 * (q i : ℝ) - 1
    have hY_cont : Continuous Y :=
      continuous_pi fun i ↦
        (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
          continuous_const
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hYq : Y q = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hW_open : IsOpen (H ⁻¹' Metric.ball p₀ ε) :=
        Metric.isOpen_ball.preimage H.continuous
      have h1sub : {(1 : unitInterval)} ×ˢ (univ : Set S²) ⊆ H ⁻¹' Metric.ball p₀ ε := by
        rintro ⟨t, s⟩ ⟨ht, _⟩
        have ht1 : t = 1 := ht
        subst ht1
        change H (1, s) ∈ Metric.ball p₀ ε
        rw [H.apply_one]
        exact Metric.mem_ball_self hε
      obtain ⟨U, V, hUo, _, h1U, hVuniv, hUO⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ hW_open h1sub
      obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.1 hUo 1 (h1U rfl)
      have hnhds : {q' : Fin 3 → unitInterval | ‖Y q'‖ < δ} ∈ 𝓝 q := by
        have hopen : IsOpen {q' : Fin 3 → unitInterval | ‖Y q'‖ < δ} :=
          isOpen_lt hY_cont.norm continuous_const
        refine hopen.mem_nhds ?_
        change ‖Y q‖ < δ
        rw [hYq, norm_zero]
        exact hδpos
      filter_upwards [hnhds] with q' hq'
      have hrq : r q = p₀ := by dsimp [r]; simp [Y] at hYq; simp [hYq]
      rw [hrq]
      by_cases hYq' : Y q' = 0
      · have hrq' : r q' = p₀ := by dsimp [r]; simp [Y] at hYq'; simp [hYq']
        rw [hrq', dist_self]
        exact hε
      · have hyn : 0 ≤ ‖Y q'‖ ∧ ‖Y q'‖ ≤ 1 := by
          refine ⟨norm_nonneg _, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_⟩
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(q' i).property.1], by linarith [(q' i).property.2]⟩
        let t' : unitInterval := ⟨1 - ‖Y q'‖, by linarith [hyn.2], by linarith [hyn.1]⟩
        have ht'U : t' ∈ U := hδball (by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          change |(1 - ‖Y q'‖) - 1| < δ
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (norm_nonneg _)]
          exact hq')
        let u' : S² := ⟨‖toE (Y q')‖⁻¹ • toE (Y q'), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (htoE_ne (Y q') hYq'))]⟩
        have hmem := hUO (mk_mem_prod ht'U (hVuniv (mem_univ u')))
        have hrq' : r q' = H (t', u') := by
          dsimp only [r, Y, t', u']
          rw [dite_eq_right (fun h ↦ (hYq' h).elim)]
        rw [hrq']
        exact Metric.mem_ball.1 hmem
    · have hne_nhds : {q' : Fin 3 → unitInterval | Y q' ≠ 0} ∈ 𝓝 q :=
        (isOpen_ne.preimage hY_cont).mem_nhds hYq
      let rAux : (Fin 3 → unitInterval) → S² := fun q' ↦
        let t' : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (1 - ‖Y q'‖)
        let u' : S² := if h : Y q' = 0 then p₀ else ⟨‖toE (Y q')‖⁻¹ • toE (Y q'), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (htoE_ne (Y q') h))]⟩
        H (t', u')
      have hrAux_cont : ContinuousAt rAux q := by
        have ht_cont : ContinuousAt (fun q' ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (1 - ‖Y q'‖)) q :=
          (continuous_projIcc.comp (continuous_const.sub hY_cont.norm)).continuousAt
        have hu_cont : ContinuousAt (fun q' ↦ if h : Y q' = 0 then p₀ else
            (⟨‖toE (Y q')‖⁻¹ • toE (Y q'), by
              rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.2 (htoE_ne (Y q') h))]⟩ : S²)) q := by
          have hval : ContinuousAt (fun q' ↦ ‖toE (Y q')‖⁻¹ • toE (Y q')) q :=
            ((htoE_cont.comp hY_cont).norm.continuousAt.inv₀
              (norm_ne_zero_iff.2 (htoE_ne (Y q) hYq))).smul (htoE_cont.comp hY_cont).continuousAt
          have hval' : ContinuousAt (Subtype.val ∘ fun q' ↦ if h : Y q' = 0 then p₀ else
              (⟨‖toE (Y q')‖⁻¹ • toE (Y q'), by
                rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
                  inv_mul_cancel₀ (norm_ne_zero_iff.2 (htoE_ne (Y q') h))]⟩ : S²)) q := by
            refine hval.congr ?_
            filter_upwards [hne_nhds] with q' hq'
            simp [hq']
          exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 hval'
        exact H.continuous.continuousAt.comp (ht_cont.prodMk hu_cont)
      refine hrAux_cont.congr ?_
      filter_upwards [hne_nhds] with q' hq'
      have hyn : 0 ≤ ‖Y q'‖ ∧ ‖Y q'‖ ≤ 1 := by
        refine ⟨norm_nonneg _, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_⟩
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(q' i).property.1], by linarith [(q' i).property.2]⟩
      have hmemI : 1 - ‖Y q'‖ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hyn.2], by linarith [hyn.1]⟩
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - ‖Y q'‖) = ⟨1 - ‖Y q'‖, hmemI⟩ :=
        Set.projIcc_of_mem zero_le_one hmemI
      dsimp only [rAux, r, Y]
      rw [dite_eq_right (fun h ↦ (hq' h).elim), dite_eq_right (fun h ↦ (hq' h).elim), hproj]
  -- Now compose `r` with `s ↦ -s / ‖s‖_∞` (rescaled to `[0, 1]³`).
  let infNorm (s : S²) : ℝ := ‖(fun i : Fin 3 ↦ (s : E₃) i)‖
  have hinfNorm_pos : ∀ s : S², 0 < infNorm s := fun s ↦ by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have hs0 : (s : E₃) = 0 := PiLp.ext fun i ↦ congrFun h0 i
    have hn := norm_eq_of_mem_sphere s
    rw [hs0, norm_zero] at hn
    norm_num at hn
  have hinfNorm_cont : Continuous infNorm :=
    (continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous.comp continuous_subtype_val).norm
  let φ : S² → (Fin 3 → unitInterval) := fun s i ↦
    ⟨(1 - (s : E₃) i / infNorm s) / 2, by
      have hle : |(s : E₃) i| ≤ infNorm s := by
        have := norm_le_pi_norm (fun j : Fin 3 ↦ (s : E₃) j) i
        simpa [Real.norm_eq_abs, infNorm] using this
      have hpos : 0 < infNorm s := hinfNorm_pos s
      have hdiv : |(s : E₃) i / infNorm s| ≤ 1 := by
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        exact hle
      rw [abs_le] at hdiv
      exact ⟨by linarith, by linarith⟩⟩
  have hφ_cont : Continuous φ :=
    continuous_pi fun i ↦ Continuous.subtype_mk
      ((continuous_const.sub (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).div
        hinfNorm_cont fun s ↦ (hinfNorm_pos s).ne')).div_const 2) _
  obtain ⟨q, hq⟩ := (fixedPointProperty_fin_unitInterval 3).out (φ ∘ r) (hφ_cont.comp hr_cont)
  let y : Fin 3 → ℝ := fun i ↦ 2 * (q i : ℝ) - 1
  have hy_eq : ∀ i : Fin 3, y i = -((r q : E₃) i / infNorm (r q)) := fun i ↦ by
    have hqi : (φ (r q) i : ℝ) = (q i : ℝ) := congrArg (fun f : Fin 3 → unitInterval ↦ (f i : ℝ)) hq
    dsimp [φ, y] at hqi ⊢
    linarith
  have hy_norm : ‖y‖ = 1 := by
    have heq : y = (-(infNorm (r q))⁻¹) • (fun i : Fin 3 ↦ (r q : E₃) i) := by
      ext i; simp [hy_eq i, div_eq_inv_mul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 (hinfNorm_pos (r q))),
      inv_mul_cancel₀ (hinfNorm_pos (r q)).ne']
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hrq_eq : (r q : E₃) = ‖toE y‖⁻¹ • toE y := by
    have hrq' : r q = H (0, ⟨‖toE y‖⁻¹ • toE y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (htoE_ne y hy_ne))]⟩) := by
      dsimp only [r]
      rw [dite_eq_right (fun h ↦ (hy_ne h).elim)]
      congr 1
      apply Prod.ext
      · exact Subtype.ext (by simp [y, hy_norm])
      · rfl
    rw [hrq', H.apply_zero]
    rfl
  have hinf_eq : infNorm (r q) = ‖toE y‖⁻¹ := by
    dsimp [infNorm]
    have hfn : (fun i : Fin 3 ↦ (r q : E₃) i) = ‖toE y‖⁻¹ • y := by
      ext i; simp [hrq_eq, toE]
    rw [hfn, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), hy_norm, mul_one]
  have hy_neg : y = -y := by
    ext i
    rw [hy_eq i, hrq_eq, hinf_eq]
    have hne : ‖toE y‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (htoE_ne y hy_ne))
    simp only [PiLp.smul_apply, smul_eq_mul, Pi.neg_apply, toE]
    rw [mul_div_cancel_left₀ _ hne]
  have hy0 : y = 0 := by
    ext i
    have hi := congrFun hy_neg i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  exact hy_ne hy0

/-- The two-sphere `S²` does not have the fixed-point property (witnessed by the antipodal map). -/
theorem sphere_not_fixedPointProperty : ¬FixedPointProperty S² := by
  intro hfp
  obtain ⟨x, hx⟩ := hfp.out sphereAntipodal sphereAntipodal.continuous
  have hx0 : (x : E₃) = 0 := by
    have hneg : -(x : E₃) = (x : E₃) := by
      have := congrArg Subtype.val hx
      simpa [sphereAntipodal] using this
    have : (2 : ℝ) • (x : E₃) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hneg.symm
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have hnorm := norm_eq_of_mem_sphere x
  rw [hx0, norm_zero] at hnorm
  norm_num at hnorm

/-- The two-sphere `S²` is countable dense homogeneous. -/
theorem sphere_countableDenseHomogeneous : CountableDenseHomogeneousSpace S² := by
  refine cdh_of_locally_plane fun x ↦ ?_
  obtain ⟨e⟩ := Sphere.nonempty_onePoint_plane_homeomorph
  let x₀ : S² := e (OnePoint.some (0, 0))
  obtain ⟨h, hh⟩ := sphere_homogeneous.out x₀ x
  let pInf : S² := h (e OnePoint.infty)
  let W : Set S² := {pInf}ᶜ
  have hWo : IsOpen W := isClosed_singleton.isOpen_compl
  have hxW : x ∈ W := by
    rw [mem_compl_iff, mem_singleton_iff, ← hh]
    intro heq
    have := e.injective (h.injective heq)
    exact OnePoint.coe_ne_infty _ this
  let f : (ℝ × ℝ) → W := fun q ↦ ⟨h (e (OnePoint.some q)), fun hmem ↦ by
    have := e.injective (h.injective hmem)
    exact OnePoint.coe_ne_infty _ this⟩
  have hf_cont : Continuous f :=
    (h.continuous.comp (e.continuous.comp OnePoint.continuous_coe)).subtype_mk _
  have hpre_ne : ∀ z : W, e.symm (h.symm z.val) ≠ OnePoint.infty := fun z heq ↦
    z.property (by simpa [pInf] using congrArg (fun w ↦ h (e w)) heq)
  let g : W → (ℝ × ℝ) := fun z ↦
    match e.symm (h.symm z.val) with
    | none => (0, 0)
    | some q => q
  have hg_left : LeftInverse g f := fun q ↦ by
    dsimp [g, f]
    simp
  have hg_right : RightInverse g f := fun z ↦ by
    apply Subtype.ext
    dsimp [g, f]
    cases hval : e.symm (h.symm z.val) with
    | infty => exact (hpre_ne z hval).elim
    | coe q =>
      have := congrArg (fun w ↦ h (e w)) hval
      simpa using this.symm
  have hg_cont : Continuous g := by
    have hcomp : OnePoint.some ∘ g = fun z : W ↦ e.symm (h.symm z.val) := by
      funext z
      dsimp [g]
      cases hval : e.symm (h.symm z.val) with
      | infty => exact (hpre_ne z hval).elim
      | coe q => rfl
    exact OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2
      (hcomp.symm ▸ e.symm.continuous.comp (h.symm.continuous.comp continuous_subtype_val))
  let eW : W ≃ₜ (ℝ × ℝ) :=
    { toFun := g
      invFun := f
      left_inv := hg_right
      right_inv := hg_left
      continuous_toFun := hg_cont
      continuous_invFun := hf_cont }
  exact ⟨W, hWo, hxW, ⟨eW⟩⟩

/-- The two-sphere `S²` is finite-dimensional. -/
theorem sphere_finiteDimensional : FiniteDimensionalSpace S² := by
  obtain ⟨e⟩ := Sphere.nonempty_onePoint_plane_homeomorph
  let p₁ : S² := e OnePoint.infty
  let p₂ : S² := sphereAntipodal p₁
  let O : Fin 2 → Set S² := fun k ↦
    if k = 0 then {x : S² | 1 / 2 < dist x p₁} else {x : S² | 1 / 2 < dist x p₂}
  let F : Fin 2 → Set S² := fun k ↦
    if k = 0 then {x : S² | 1 / 2 ≤ dist x p₁} else {x : S² | 1 / 2 ≤ dist x p₂}
  have hOo : ∀ k, IsOpen (O k) := fun k ↦ by
    fin_cases k <;> exact isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hOF : ∀ k, O k ⊆ F k := fun k x hx ↦ by
    fin_cases k
    · exact le_of_lt (show 1 / 2 < dist x p₁ from by simpa [O] using hx)
    · exact le_of_lt (show 1 / 2 < dist x p₂ from by simpa [O] using hx)
  have hOcov : (⋃ k, O k) = univ := eq_univ_of_forall fun x ↦ by
    have hp12 : dist p₁ p₂ = 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : (p₁ : E₃) - (p₂ : E₃) = (2 : ℝ) • (p₁ : E₃) := by
        dsimp [p₂, sphereAntipodal]; rw [sub_neg_eq_add, two_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere p₁, mul_one]
    have htri : (2 : ℝ) ≤ dist x p₁ + dist x p₂ := by
      rw [← hp12, dist_comm x p₁]
      exact dist_triangle p₁ x p₂
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases h1 : 1 / 2 < dist x p₁
    · exact mem_iUnion.2 ⟨0, by simpa [O] using h1⟩
    · refine mem_iUnion.2 ⟨1, ?_⟩
      simp only [O, h10, ↓reduceIte, mem_ofPred_eq]
      linarith
  have hF0_dim : FiniteDimensionalSpace (F 0) := by
    have hF0_closed : IsClosed (F 0) :=
      isClosed_le continuous_const (continuous_id.dist continuous_const)
    have _ : CompactSpace (F 0) := isCompact_iff_compactSpace.1 hF0_closed.isCompact
    have hne : ∀ x : F 0, e.symm x.val ≠ OnePoint.infty := fun x h ↦ by
      have hx1 : x.val = p₁ := by simpa [p₁] using congrArg e h
      have hge : 1 / 2 ≤ dist x.val p₁ := by simpa [F] using x.property
      rw [hx1, dist_self] at hge
      linarith
    let emb : F 0 → (ℝ × ℝ) := fun x ↦
      match e.symm x.val with
      | none => (0, 0)
      | some q => q
    have hemb_comp : OnePoint.some ∘ emb = fun x : F 0 ↦ e.symm x.val := by
      funext x; dsimp [emb]
      cases hval : e.symm x.val with
      | infty => exact (hne x hval).elim
      | coe q => rfl
    have hemb_cont : Continuous emb :=
      OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2
        (hemb_comp.symm ▸ e.symm.continuous.comp continuous_subtype_val)
    have hemb_inj : Injective emb := fun x y hxy ↦ by
      have := congrArg OnePoint.some hxy
      change (OnePoint.some ∘ emb) x = (OnePoint.some ∘ emb) y at this
      rw [hemb_comp] at this
      exact Subtype.ext (e.symm.injective this)
    have _ : FiniteDimensionalSpace (ℝ × ℝ) := plane_finiteDimensional
    exact finiteDimensionalSpace_of_isClosedEmbedding (hemb_cont.isClosedEmbedding hemb_inj)
  have hF1_dim : FiniteDimensionalSpace (F 1) := by
    have hswap : ∀ x : S², dist (sphereAntipodal x) p₁ = dist x p₂ := fun x ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have h1 : (sphereAntipodal x : E₃) = -(x : E₃) := rfl
      have h2 : (p₂ : E₃) = -(p₁ : E₃) := rfl
      rw [h1, h2, sub_neg_eq_add, show -(x : E₃) - (p₁ : E₃) = -((x : E₃) + (p₁ : E₃)) by abel,
        norm_neg]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hmap01 : ∀ x : F 0, sphereAntipodal x.val ∈ F 1 := fun x ↦ by
      simp only [F, h10, ↓reduceIte, mem_ofPred_eq]
      rw [← hswap (sphereAntipodal x.val), sphereAntipodal_invol]
      simpa [F] using x.property
    have hmap10 : ∀ x : F 1, sphereAntipodal x.val ∈ F 0 := fun x ↦ by
      simp only [F, ↓reduceIte, mem_ofPred_eq]
      rw [hswap]
      simpa [F, h10] using x.property
    let e01 : F 0 ≃ₜ F 1 :=
      { toFun := fun x ↦ ⟨sphereAntipodal x.val, hmap01 x⟩
        invFun := fun x ↦ ⟨sphereAntipodal x.val, hmap10 x⟩
        left_inv := fun x ↦ Subtype.ext (sphereAntipodal_invol x.val)
        right_inv := fun x ↦ Subtype.ext (sphereAntipodal_invol x.val)
        continuous_toFun :=
          (sphereAntipodal.continuous.comp continuous_subtype_val).subtype_mk hmap01
        continuous_invFun :=
          (sphereAntipodal.continuous.comp continuous_subtype_val).subtype_mk hmap10 }
    exact (TopologyByExample.Homeomorph.finiteDimensionalSpace_iff e01).1 hF0_dim
  refine finiteDimensional_of_finite_open_closed_cover O F hOo hOF hOcov fun k ↦ ?_
  fin_cases k
  · exact hF0_dim
  · exact hF1_dim

/-- The two-sphere `S²` is countable-dimensional. -/
theorem sphere_countableDimensional : CountableDimensionalSpace S² := by
  have _ : FiniteDimensionalSpace S² := sphere_finiteDimensional
  exact finiteDimensional_secondCountable_regular_countableDimensional

/-- The two-sphere `S²` is weakly infinite-dimensional. -/
theorem sphere_weaklyInfiniteDimensional : WeaklyInfiniteDimensionalSpace S² := by
  have _ : CountableDimensionalSpace S² := sphere_countableDimensional
  exact countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional

/-- The two-sphere `S²` has no countable dispersion set. -/
theorem sphere_not_hasCountableDispersionSet : ¬HasCountableDispersionSet S² := fun _ ↦
  not_dimAtMostOneSpace_sphere sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne

end SphereProperties

/-! ### Part 5: Affine charts, covering-lift lemma, and properties of `ℝP²` -/

section RealProjectivePlaneProperties

/-- Auxiliary index map placing `1` at coordinate `i` and `(q.1, q.2)` at the remaining two
coordinates of `Fin 3`. -/
private def insertOneVec (i : Fin 3) (q : ℝ × ℝ) : E₃ :=
  WithLp.toLp 2 (match i with
    | ⟨0, _⟩ => ![1, q.1, q.2]
    | ⟨1, _⟩ => ![q.1, 1, q.2]
    | ⟨2, _⟩ => ![q.1, q.2, 1])

private lemma insertOneVec_ne_zero (i : Fin 3) (q : ℝ × ℝ) : insertOneVec i q ≠ 0 := by
  intro h
  have hi := congrArg (fun v : E₃ ↦ v i) h
  fin_cases i <;> simp [insertOneVec] at hi

private lemma continuous_insertOneVec (i : Fin 3) : Continuous (insertOneVec i) := by
  fin_cases i <;>
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_) <;>
    fin_cases j <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, continuous_const, continuous_fst,
      continuous_snd]

private lemma proj_insertOneVec_self (i : Fin 3) (q : ℝ × ℝ) :
    RealProjectivePlane.proj
      (Projectivization.mk ℝ (insertOneVec i q) (insertOneVec_ne_zero i q)) i i =
      1 / ‖insertOneVec i q‖ ^ 2 := by
  rw [RealProjectivePlane.proj_mk]
  dsimp [RealProjectivePlane.projMatrix]
  fin_cases i <;> simp [insertOneVec]

/-- The two coordinates other than `i` in `Fin 3`. -/
private def otherCoord1 (i : Fin 3) : Fin 3 :=
  match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0

private def otherCoord2 (i : Fin 3) : Fin 3 :=
  match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1

/-- The `i`-th standard affine chart domain `{p : ℝP² | 0 < proj p i i}`. -/
private def rp2ChartDomain (i : Fin 3) : Set RealProjectivePlane :=
  {p : RealProjectivePlane | 0 < RealProjectivePlane.proj p i i}

private lemma isOpen_rp2ChartDomain (i : Fin 3) : IsOpen (rp2ChartDomain i) :=
  isOpen_lt continuous_const
    ((continuous_apply i).comp ((continuous_apply i).comp RealProjectivePlane.continuous_proj))

private lemma sum_proj_diag (p : RealProjectivePlane) :
    ∑ i : Fin 3, RealProjectivePlane.proj p i i = 1 := by
  induction p using Projectivization.ind with | h v hv =>
  rw [RealProjectivePlane.proj_mk]
  have hnorm : ∑ i : Fin 3, v i * v i = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [RealProjectivePlane.projMatrix, ← Finset.sum_div, hnorm]
  exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))

private lemma exists_mem_rp2ChartDomain (p : RealProjectivePlane) :
    ∃ i : Fin 3, p ∈ rp2ChartDomain i := by
  by_contra h
  push Not at h
  have hle : ∀ i : Fin 3, RealProjectivePlane.proj p i i ≤ 0 := fun i ↦ by
    have hi := h i
    simp only [rp2ChartDomain, mem_ofPred_eq, not_lt] at hi
    exact hi
  have hsum : ∑ i : Fin 3, RealProjectivePlane.proj p i i ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hle i
  linarith [sum_proj_diag p]

/-- Homeomorphism between the `i`-th affine chart domain `{p : ℝP² | 0 < proj p i i}` and
`ℝ × ℝ`. -/
private def rp2ChartHomeomorph (i : Fin 3) : rp2ChartDomain i ≃ₜ (ℝ × ℝ) := by
  let toF : rp2ChartDomain i → (ℝ × ℝ) := fun p ↦
    (RealProjectivePlane.proj p.val i (otherCoord1 i) / RealProjectivePlane.proj p.val i i,
     RealProjectivePlane.proj p.val i (otherCoord2 i) / RealProjectivePlane.proj p.val i i)
  let invF : (ℝ × ℝ) → rp2ChartDomain i := fun q ↦
    ⟨Projectivization.mk ℝ (insertOneVec i q) (insertOneVec_ne_zero i q), by
      change 0 < RealProjectivePlane.proj _ i i
      rw [proj_insertOneVec_self]
      exact div_pos zero_lt_one (pow_pos (norm_pos_iff.2 (insertOneVec_ne_zero i q)) 2)⟩
  have hleft : LeftInverse invF toF := fun p ↦ by
    apply Subtype.ext
    rcases p with ⟨p, hp⟩
    induction p using Projectivization.ind with | h v hv =>
    have hvi : v i ≠ 0 := by
      intro h0
      have hpos : 0 < RealProjectivePlane.proj (Projectivization.mk ℝ v hv) i i := hp
      rw [RealProjectivePlane.proj_mk] at hpos
      simp [RealProjectivePlane.projMatrix, h0] at hpos
    have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
    have hratio : ∀ j : Fin 3,
        RealProjectivePlane.proj (Projectivization.mk ℝ v hv) i j /
          RealProjectivePlane.proj (Projectivization.mk ℝ v hv) i i = v j / v i := fun j ↦ by
      rw [RealProjectivePlane.proj_mk]
      dsimp [RealProjectivePlane.projMatrix]
      field_simp [hvi, hnorm]
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨(v i)⁻¹, ?_⟩
    apply PiLp.ext
    intro j
    simp only [toF, hratio, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [insertOneVec, otherCoord1, otherCoord2, WithLp.ofLp_toLp,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        div_eq_inv_mul] at hvi ⊢ <;>
      exact inv_mul_cancel₀ hvi
  have hright : RightInverse invF toF := fun q ↦ by
    dsimp [toF, invF]
    rw [RealProjectivePlane.proj_mk]
    dsimp [RealProjectivePlane.projMatrix]
    apply Prod.ext <;> fin_cases i <;>
      simp [insertOneVec, otherCoord1, otherCoord2]
  have hto_cont : Continuous toF := by
    have hpi : ∀ j : Fin 3,
        Continuous (fun p : rp2ChartDomain i ↦ RealProjectivePlane.proj p.val i j) :=
      fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp
        (RealProjectivePlane.continuous_proj.comp continuous_subtype_val))
    have hne : ∀ p : rp2ChartDomain i, RealProjectivePlane.proj p.val i i ≠ 0 :=
      fun p ↦ (p.property : 0 < RealProjectivePlane.proj p.val i i).ne'
    exact ((hpi (otherCoord1 i)).div (hpi i) hne).prodMk ((hpi (otherCoord2 i)).div (hpi i) hne)
  have hinv_cont : Continuous invF :=
    (Projectivization.continuous_mk
      (continuous_insertOneVec i) (insertOneVec_ne_zero i)).subtype_mk _
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }

/-! #### Projection-matrix homotopy lifting for `S² → ℝP²` -/

/-- Apply the `3 × 3` projection matrix of `p : ℝP²` to a vector `y : ℝ³`. -/
private def projApply (p : RealProjectivePlane) (y : E₃) : E₃ :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ ∑ j : Fin 3, RealProjectivePlane.proj p i j * y j)

private lemma continuous_projApply :
    Continuous (fun q : RealProjectivePlane × E₃ ↦ projApply q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hterm : ∀ j : Fin 3,
      Continuous (fun q : RealProjectivePlane × E₃ ↦ RealProjectivePlane.proj q.1 i j * q.2 j) :=
    fun j ↦
      (((continuous_apply j).comp ((continuous_apply i).comp
        RealProjectivePlane.continuous_proj)).comp continuous_fst).mul
        ((EuclideanSpace.proj j).continuous.comp continuous_snd)
  simp_rw [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

private lemma projApply_ofSphere (x : S²) (y : E₃) :
    projApply (RealProjectivePlane.ofSphere x) y = inner ℝ (x : E₃) y • (x : E₃) := by
  apply PiLp.ext
  intro i
  simp only [projApply, RealProjectivePlane.ofSphere, RealProjectivePlane.proj_mk,
    RealProjectivePlane.projMatrix, norm_eq_of_mem_sphere x, one_pow, div_one, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  change ∑ j : Fin 3, (x : E₃) i * (x : E₃) j * y j = (∑ j : Fin 3, y j * (x : E₃) j) * (x : E₃) i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma projApply_self (y : S²) :
    projApply (RealProjectivePlane.ofSphere y) (y : E₃) = (y : E₃) := by
  rw [projApply_ofSphere, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow, one_smul]

private lemma projApply_ne_zero_of_proj_close {y : S²} {p : RealProjectivePlane}
    (hclose : dist (RealProjectivePlane.proj p)
      (RealProjectivePlane.proj (RealProjectivePlane.ofSphere y)) < 1 / 10) :
    projApply p (y : E₃) ≠ 0 := by
  intro h0
  have hdiff_le : ∀ i : Fin 3, |(projApply p (y : E₃) - (y : E₃)) i| ≤ 3 / 10 := fun i ↦ by
    have hsub : (projApply p (y : E₃) - (y : E₃)) i =
        ∑ j : Fin 3, (RealProjectivePlane.proj p i j -
          RealProjectivePlane.proj (RealProjectivePlane.ofSphere y) i j) * (y : E₃) j := by
      rw [PiLp.sub_apply]
      conv_lhs => rhs; rw [← projApply_self y]
      simp only [projApply, ← Finset.sum_sub_distrib, sub_mul]
    rw [hsub]
    calc |∑ j : Fin 3, (RealProjectivePlane.proj p i j -
            RealProjectivePlane.proj (RealProjectivePlane.ofSphere y) i j) * (y : E₃) j|
        ≤ ∑ j : Fin 3, |(RealProjectivePlane.proj p i j -
            RealProjectivePlane.proj (RealProjectivePlane.ofSphere y) i j) * (y : E₃) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, (1 / 10 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have h1 : |RealProjectivePlane.proj p i j -
              RealProjectivePlane.proj (RealProjectivePlane.ofSphere y) i j| < 1 / 10 := by
            have hd1 : dist (RealProjectivePlane.proj p i)
                (RealProjectivePlane.proj (RealProjectivePlane.ofSphere y) i) < 1 / 10 :=
              (dist_le_pi_dist _ _ i).trans_lt hclose
            have hd2 : dist (RealProjectivePlane.proj p i j)
                (RealProjectivePlane.proj (RealProjectivePlane.ofSphere y) i j) < 1 / 10 :=
              (dist_le_pi_dist _ _ j).trans_lt hd1
            rwa [Real.dist_eq] at hd2
          have h2 : |(y : E₃) j| ≤ 1 := by
            have := PiLp.norm_apply_le (y : E₃) j
            rwa [Real.norm_eq_abs, norm_eq_of_mem_sphere y] at this
          nlinarith [abs_nonneg (RealProjectivePlane.proj p i j -
            RealProjectivePlane.proj (RealProjectivePlane.ofSphere y) i j), abs_nonneg ((y : E₃) j)]
      _ = 3 / 10 := by norm_num
  have hnorm_lt : ‖projApply p (y : E₃) - (y : E₃)‖ < 1 := by
    have hsq : ‖projApply p (y : E₃) - (y : E₃)‖ ^ 2 < 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 3,
          ‖(projApply p (y : E₃) - (y : E₃)) i‖ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        have := hdiff_le i
        nlinarith [abs_nonneg ((projApply p (y : E₃) - (y : E₃)) i),
          le_abs_self ((projApply p (y : E₃) - (y : E₃)) i),
          neg_abs_le ((projApply p (y : E₃) - (y : E₃)) i)]
      simp only [Fin.sum_univ_three]
      linarith [hterm 0, hterm 1, hterm 2]
    nlinarith [norm_nonneg (projApply p (y : E₃) - (y : E₃))]
  rw [h0, zero_sub, norm_neg, norm_eq_of_mem_sphere y] at hnorm_lt
  linarith

/-- Single-step canonical lift of `p : ℝP²` near `ofSphere y₀`: normalize `(proj p) y₀`. -/
private def liftStep (y₀ : S²) (p : RealProjectivePlane) : S² :=
  if h : projApply p (y₀ : E₃) ≠ 0 then
    ⟨‖projApply p (y₀ : E₃)‖⁻¹ • projApply p (y₀ : E₃), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩
  else y₀

private lemma liftStep_ofSphere_self (y₀ : S²) :
    liftStep y₀ (RealProjectivePlane.ofSphere y₀) = y₀ := by
  apply Subtype.ext
  simp [liftStep, projApply_self, norm_eq_of_mem_sphere y₀]

private lemma ofSphere_liftStep_of_ne {y₀ : S²} {p : RealProjectivePlane}
    (hne : projApply p (y₀ : E₃) ≠ 0) :
    RealProjectivePlane.ofSphere (liftStep y₀ p) = p := by
  obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_ofSphere p
  have hval : (liftStep y₀ (RealProjectivePlane.ofSphere x) : E₃) =
      (‖inner ℝ (x : E₃) (y₀ : E₃) • (x : E₃)‖⁻¹ * inner ℝ (x : E₃) (y₀ : E₃)) • (x : E₃) := by
    dsimp only [liftStep]
    rw [dite_eq_left hne]
    change ‖projApply (RealProjectivePlane.ofSphere x) (y₀ : E₃)‖⁻¹ •
      projApply (RealProjectivePlane.ofSphere x) (y₀ : E₃) = _
    rw [projApply_ofSphere, smul_smul]
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, hval.symm⟩

/-- Clamping onto `[0, 1]` is `1`-Lipschitz. -/
private lemma abs_projIcc_sub_le (a b : ℝ) :
    |(Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ) - (Set.projIcc (0 : ℝ) 1 zero_le_one b : ℝ)| ≤
      |a - b| := by
  have hmin : ∀ x y : ℝ, |min 1 x - min 1 y| ≤ |x - y| := fun x y ↦ by
    rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_right hy]
  rw [Set.coe_projIcc, Set.coe_projIcc, max_comm 0, max_comm 0]
  exact (abs_max_sub_max_le_abs _ _ _).trans (hmin a b)

/-- A map that is `ContinuousOn` each member of a finite closed cover is globally continuous. -/
private lemma continuous_of_finite_closed_cover {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} {S : Fin n → Set X} {f : X → Y}
    (hS_closed : ∀ k, IsClosed (S k)) (hcov : (⋃ k, S k) = univ)
    (hcont : ∀ k, ContinuousOn f (S k)) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hCc
  have heq : f ⁻¹' C = ⋃ k, (S k ∩ f ⁻¹' C) := by
    rw [← iUnion_inter, hcov, univ_inter]
  rw [heq]
  refine isClosed_iUnion_of_finite fun k ↦ ?_
  have hpre : IsClosed ((S k).domRestrict f ⁻¹' C) :=
    hCc.preimage (continuousOn_iff_continuous_domRestrict.1 (hcont k))
  have himg : Subtype.val '' ((S k).domRestrict f ⁻¹' C) = S k ∩ f ⁻¹' C := by
    ext p
    simp only [mem_image, mem_preimage, mem_inter_iff]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ ⟨q.property, hq⟩, fun ⟨hpS, hpC⟩ ↦ ⟨⟨p, hpS⟩, hpC, rfl⟩⟩
  rw [← himg]
  exact (hS_closed k).isClosedEmbedding_subtypeVal.isClosedMap _ hpre

/-- **Homotopy lifting lemma for `S² → ℝP²`**: for any compact metric space `K`, any continuous
homotopy `H : I × K → ℝP²` and continuous initial lift `h₀ : K → S²` at `t = 0` lift continuously
to `Hlift : I × K → S²`. -/
private theorem exists_continuous_homotopy_lift {K : Type*} [MetricSpace K] [CompactSpace K]
    (H : unitInterval × K → RealProjectivePlane) (hH : Continuous H)
    (h₀ : K → S²) (hh₀ : Continuous h₀)
    (hinit : ∀ x : K, RealProjectivePlane.ofSphere (h₀ x) = H (0, x)) :
    ∃ Hlift : unitInterval × K → S², Continuous Hlift ∧
      (∀ p, RealProjectivePlane.ofSphere (Hlift p) = H p) ∧
      (∀ x, Hlift (0, x) = h₀ x) := by
  have hunif : UniformContinuous (RealProjectivePlane.proj ∘ H) :=
    CompactSpace.uniformContinuous_of_continuous (RealProjectivePlane.continuous_proj.comp hH)
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif (1 / 10) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max 1 N₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 (le_max_left 1 N₀))
  have hstep_lt : 1 / (N : ℝ) < δ := by
    have hgt : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.2 (le_max_right 1 N₀))
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hδpos).1 hgt
    linarith
  let gridT (k : ℕ) : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / (N : ℝ))
  have hgridT_close : ∀ (k : ℕ) (t : unitInterval),
      (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) →
      ∀ x : K, dist (RealProjectivePlane.proj (H (t, x)))
        (RealProjectivePlane.proj (H (gridT k, x))) < 1 / 10 := by
    intro k t hlo hhi x
    have hk_le : (k : ℝ) / (N : ℝ) ≤ 1 := hlo.trans t.property.2
    have hk_nn : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNpos.le
    have hgk : (gridT k : ℝ) = (k : ℝ) / (N : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hk_nn, hk_le⟩)
    refine hδ ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq, hgk,
      abs_of_nonneg (sub_nonneg.2 hlo)]
    have hsub : (t : ℝ) - (k : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      have : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
      linarith
    exact hsub.trans_lt hstep_lt
  have hgridT_succ_close : ∀ (k : ℕ) (x : K),
      dist (RealProjectivePlane.proj (H (gridT (k + 1), x)))
        (RealProjectivePlane.proj (H (gridT k, x))) < 1 / 10 := by
    intro k x
    refine hδ ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    have hlip := abs_projIcc_sub_le (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ((k : ℝ) / (N : ℝ))
    have heq : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
      push_cast; ring
    rw [heq, abs_of_pos (div_pos zero_lt_one hNpos)] at hlip
    exact hlip.trans_lt hstep_lt
  -- Build the grid lifts `g k : K → S²` by recursion on `k`.
  let g : ℕ → K → S² := Nat.rec h₀ fun k prev x ↦ liftStep (prev x) (H (gridT (k + 1), x))
  have hg_props : ∀ k : ℕ, Continuous (g k) ∧
      ∀ x : K, RealProjectivePlane.ofSphere (g k x) = H (gridT k, x) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hh₀, fun x ↦ ?_⟩
      have hg0 : gridT 0 = 0 := Subtype.ext (by simp [gridT])
      rw [hg0]
      exact hinit x
    | succ k ih =>
      have hne : ∀ x : K, projApply (H (gridT (k + 1), x)) (g k x).val ≠ 0 := fun x ↦ by
        refine projApply_ne_zero_of_proj_close ?_
        rw [ih.2 x]
        exact hgridT_succ_close k x
      refine ⟨?_, fun x ↦ ofSphere_liftStep_of_ne (hne x)⟩
      have hpair : Continuous (fun x : K ↦ projApply (H (gridT (k + 1), x)) (g k x).val) :=
        continuous_projApply.comp
          ((hH.comp (continuous_const.prodMk continuous_id)).prodMk
            (continuous_subtype_val.comp ih.1))
      have hnorm : Continuous (fun x : K ↦ ‖projApply (H (gridT (k + 1), x)) (g k x).val‖⁻¹ •
          projApply (H (gridT (k + 1), x)) (g k x).val) :=
        (hpair.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hne x)).smul hpair
      refine (hnorm.subtype_mk fun x ↦ by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))]).congr fun x ↦ ?_
      apply Subtype.ext
      change _ = (liftStep (g k x) (H (gridT (k + 1), x)) : E₃)
      simp [liftStep, hne x]
  -- Define `Hlift (t, x)` on `[k/N, (k+1)/N] × K` via `liftStep (g k x) (H (t, x))`.
  let idx (t : unitInterval) : ℕ := min (N - 1) ⌊(t : ℝ) * (N : ℝ)⌋₊
  let Hlift : unitInterval × K → S² := fun p ↦ liftStep (g (idx p.1) p.2) (H p)
  have hidx_bounds : ∀ t : unitInterval,
      (idx t : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((idx t : ℝ) + 1) / (N : ℝ) := by
    intro t
    have hN1 : 1 ≤ N := le_max_left 1 N₀
    have htnn : 0 ≤ (t : ℝ) * (N : ℝ) := mul_nonneg t.property.1 hNpos.le
    by_cases hlt : ⌊(t : ℝ) * (N : ℝ)⌋₊ ≤ N - 1
    · have hidx : idx t = ⌊(t : ℝ) * (N : ℝ)⌋₊ := min_eq_right hlt
      rw [hidx]
      exact ⟨(div_le_iff₀ hNpos).2 (Nat.floor_le htnn),
        (le_div_iff₀ hNpos).2 (Nat.lt_floor_add_one _).le⟩
    · push Not at hlt
      have hidx : idx t = N - 1 := min_eq_left (by omega)
      rw [hidx]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hN1
      rw [hcast]
      refine ⟨(div_le_iff₀ hNpos).2 ?_, ?_⟩
      · have hfl : (N : ℝ) ≤ (⌊(t : ℝ) * (N : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast (by omega : N ≤ ⌊(t : ℝ) * (N : ℝ)⌋₊)
        linarith [Nat.floor_le htnn]
      · rw [sub_add_cancel, div_self hNpos.ne']
        exact t.property.2
  have hpiece_eq : ∀ (k : ℕ) (p : unitInterval × K),
      (k : ℝ) / (N : ℝ) ≤ (p.1 : ℝ) → (p.1 : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) →
      Hlift p = liftStep (g k p.2) (H p) := by
    intro k p hlo hhi
    rcases p with ⟨t, x⟩
    have hbi := hidx_bounds t
    by_cases heq : idx t = k
    · simp [Hlift, heq]
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hcast : ((idx t : ℝ) + 1) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (hlt : idx t + 1 ≤ k)) hNpos.le
        have hp1 : (t : ℝ) = (k : ℝ) / (N : ℝ) := le_antisymm (hbi.2.trans hcast) hlo
        have hsucc_eq : idx t + 1 = k := by
          have h1 : ((idx t : ℝ) + 1) / (N : ℝ) = (k : ℝ) / (N : ℝ) :=
            le_antisymm hcast (hp1 ▸ hbi.2)
          have h2 : (idx t : ℝ) + 1 = (k : ℝ) := by
            simpa [div_mul_cancel₀ _ hNpos.ne'] using congrArg (· * (N : ℝ)) h1
          exact_mod_cast h2
        have hpg : t = gridT k := Subtype.ext (by
          rw [hp1]
          exact (congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one ⟨hp1 ▸ t.property.1, hp1 ▸ t.property.2⟩)).symm)
        have hlhs : liftStep (g (idx t) x) (H (t, x)) = g k x := by
          set m := idx t
          have hmk : m + 1 = k := hsucc_eq
          have htm : t = gridT (m + 1) := hmk.symm ▸ hpg
          rw [← hmk, htm]
        change liftStep (g (idx t) x) (H (t, x)) = liftStep (g k x) (H (t, x))
        rw [hlhs, hpg, ← (hg_props k).2 x, liftStep_ofSphere_self]
      · have hcast : ((k : ℝ) + 1) / (N : ℝ) ≤ (idx t : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (hgt : k + 1 ≤ idx t)) hNpos.le
        have hp1 : (t : ℝ) = ((k : ℝ) + 1) / (N : ℝ) := le_antisymm hhi (hcast.trans hbi.1)
        have hsucc_eq : k + 1 = idx t := by
          have h1 : ((k : ℝ) + 1) / (N : ℝ) = (idx t : ℝ) / (N : ℝ) :=
            le_antisymm hcast (hp1 ▸ hbi.1)
          have h2 : (k : ℝ) + 1 = (idx t : ℝ) := by
            simpa [div_mul_cancel₀ _ hNpos.ne'] using congrArg (· * (N : ℝ)) h1
          exact_mod_cast h2
        have hpg : t = gridT (k + 1) := Subtype.ext (by
          rw [hp1]
          have hcast' : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) = ((k : ℝ) + 1) / (N : ℝ) := by
            push_cast; ring
          rw [← hcast'] at hp1 ⊢
          exact (congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one ⟨hp1 ▸ t.property.1, hp1 ▸ t.property.2⟩)).symm)
        calc Hlift (t, x)
            = liftStep (g (idx t) x) (H (t, x)) := rfl
          _ = liftStep (g (k + 1) x) (H (gridT (k + 1), x)) := by rw [← hsucc_eq, hpg]
          _ = liftStep (g (k + 1) x) (RealProjectivePlane.ofSphere (g (k + 1) x)) := by
              rw [(hg_props (k + 1)).2 x]
          _ = g (k + 1) x := liftStep_ofSphere_self _
          _ = liftStep (g k x) (H (gridT (k + 1), x)) := rfl
          _ = liftStep (g k x) (H (t, x)) := by rw [hpg]
  -- Prove continuity of `Hlift` via the finite closed cover `S k = [k/N, (k+1)/N] × K`.
  let S (k : Fin N) : Set (unitInterval × K) :=
    {p | (k.val : ℝ) / (N : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ ((k.val : ℝ) + 1) / (N : ℝ)}
  have hS_closed : ∀ k : Fin N, IsClosed (S k) := fun k ↦
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
  have hS_contOn : ∀ k : Fin N, ContinuousOn Hlift (S k) := fun k ↦ by
    have hne : ∀ p ∈ S k, projApply (H p) (g k.val p.2).val ≠ 0 := fun p hp ↦ by
      refine projApply_ne_zero_of_proj_close ?_
      rw [(hg_props k.val).2 p.2]
      exact hgridT_close k.val p.1 hp.1 hp.2 p.2
    have hpair : Continuous (fun p : unitInterval × K ↦ projApply (H p) (g k.val p.2).val) :=
      continuous_projApply.comp
        (hH.prodMk (continuous_subtype_val.comp ((hg_props k.val).1.comp continuous_snd)))
    have hnormOn : ContinuousOn
        (fun p : unitInterval × K ↦
          ‖projApply (H p) (g k.val p.2).val‖⁻¹ • projApply (H p) (g k.val p.2).val) (S k) :=
      ((hpair.norm.continuousOn.inv₀ fun p hp ↦ norm_ne_zero_iff.2 (hne p hp)).smul
        hpair.continuousOn)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ((continuousOn_iff_continuous_domRestrict.1 hnormOn).congr
      fun p ↦ ?_) _
    change _ = (Hlift p.val : E₃)
    rw [hpiece_eq k.val p.val p.property.1 p.property.2]
    simp [liftStep, hne p.val p.property]
  have hcov : (⋃ k : Fin N, S k) = univ := eq_univ_of_forall fun p ↦ by
    have hN1 : 1 ≤ N := le_max_left 1 N₀
    have hle : idx p.1 ≤ N - 1 := min_le_left _ _
    exact mem_iUnion.2 ⟨⟨idx p.1, by omega⟩, hidx_bounds p.1⟩
  refine ⟨Hlift, continuous_of_finite_closed_cover hS_closed hcov hS_contOn, fun p ↦ ?_, fun x ↦ ?_⟩
  · have hbi := hidx_bounds p.1
    refine ofSphere_liftStep_of_ne (projApply_ne_zero_of_proj_close ?_)
    rw [(hg_props (idx p.1)).2 p.2]
    exact hgridT_close (idx p.1) p.1 hbi.1 hbi.2 p.2
  · have hidx0 : idx 0 = 0 := by simp [idx]
    change liftStep (g (idx 0) x) (H (0, x)) = h₀ x
    rw [hidx0, ← hinit x]
    exact liftStep_ofSphere_self (h₀ x)

/-- Upper (`sgn = 1`) and lower (`sgn = -1`) hemisphere maps from the Euclidean closed unit disk
`D² ⊆ EuclideanSpace ℝ (Fin 2)` into `S²`. -/
private def hemiMap (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : S² :=
  ⟨WithLp.toLp 2 ![z.val 0, z.val 1, sgn * Real.sqrt (1 - z.val 0 ^ 2 - z.val 1 ^ 2)], by
    have hnorm : ‖z.val‖ ≤ 1 := by
      simpa [dist_zero_right] using Metric.mem_closedBall.1 z.property
    have hsq : z.val 0 ^ 2 + z.val 1 ^ 2 ≤ 1 := by
      have h1 : ‖z.val‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.val]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3,
        ‖(WithLp.toLp 2 ![z.val 0, z.val 1,
          sgn * Real.sqrt (1 - z.val 0 ^ 2 - z.val 1 ^ 2)] : E₃) i‖ ^ 2 = 1 := by
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change z.val 0 ^ 2 + z.val 1 ^ 2 + (sgn * Real.sqrt (1 - z.val 0 ^ 2 - z.val 1 ^ 2)) ^ 2 = 1
      rw [mul_pow, hsgn, one_mul, Real.sq_sqrt (by linarith)]
      ring
    rw [hsum, Real.sqrt_one]⟩

private lemma continuous_hemiMap (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    Continuous (hemiMap sgn hsgn) := by
  refine Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · exact (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val
  · exact (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val
  · exact continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_const.sub
        (((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).pow 2)).sub
        (((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val).pow 2)))

/-- Projection of a point of `S²` onto the Euclidean closed unit disk `D²`. -/
private def sphereProjDisk (x : S²) : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![(x : E₃) 0, (x : E₃) 1], by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![(x : E₃) 0, (x : E₃) 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hx : ‖(x : E₃)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hx
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hx ⊢
      change (x : E₃) 0 ^ 2 + (x : E₃) 1 ^ 2 ≤ 1
      nlinarith [sq_nonneg ((x : E₃) 2)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(x : E₃) 0, (x : E₃) 1] : EuclideanSpace ℝ (Fin 2))]⟩

private lemma continuous_sphereProjDisk : Continuous sphereProjDisk := by
  refine Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · exact (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val
  · exact (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val

private lemma hemiMap_pos_sphereProjDisk {x : S²} (hx : 0 ≤ (x : E₃) 2) :
    hemiMap 1 (by norm_num) (sphereProjDisk x) = x := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · rfl
  · change 1 * Real.sqrt (1 - (x : E₃) 0 ^ 2 - (x : E₃) 1 ^ 2) = (x : E₃) 2
    have h1 : ‖(x : E₃)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [one_mul, show 1 - (x : E₃) 0 ^ 2 - (x : E₃) 1 ^ 2 = (x : E₃) 2 ^ 2 by linarith,
      Real.sqrt_sq hx]

private lemma hemiMap_neg_sphereProjDisk {x : S²} (hx : (x : E₃) 2 ≤ 0) :
    hemiMap (-1) (by norm_num) (sphereProjDisk x) = x := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · rfl
  · change -1 * Real.sqrt (1 - (x : E₃) 0 ^ 2 - (x : E₃) 1 ^ 2) = (x : E₃) 2
    have h1 : ‖(x : E₃)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [show 1 - (x : E₃) 0 ^ 2 - (x : E₃) 1 ^ 2 = (-(x : E₃) 2) ^ 2 by linarith,
      Real.sqrt_sq (by linarith)]
    ring

/-- **Covering-lift theorem for `S² → ℝP²`**: every continuous map `S² → ℝP²` lifts continuously
through the antipodal quotient map `RealProjectivePlane.ofSphere : S² → ℝP²`. -/
theorem exists_continuous_lift_ofSphere (g : S² → RealProjectivePlane) (hg : Continuous g) :
    ∃ glift : S² → S², Continuous glift ∧
      ∀ x : S², RealProjectivePlane.ofSphere (glift x) = g x := by
  classical
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have _ : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- Lift `g ∘ hemiMap sgn` on the closed unit disk `D` by radial contraction to `0`.
  have hlift_hemi : ∀ (sgn : ℝ) (hsgn : sgn ^ 2 = 1),
      ∃ f : D → S², Continuous f ∧
        ∀ z : D, RealProjectivePlane.ofSphere (f z) = g (hemiMap sgn hsgn z) := by
    intro sgn hsgn
    let scale : unitInterval × D → D := fun p ↦ ⟨(p.1 : ℝ) • p.2.val, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg p.1.property.1]
      have hz : ‖p.2.val‖ ≤ 1 := by
        simpa [dist_zero_right] using Metric.mem_closedBall.1 p.2.property
      nlinarith [p.1.property.1, p.1.property.2, norm_nonneg p.2.val]⟩
    have hscale_cont : Continuous scale :=
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    let z0 : D := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨q₀, hq₀⟩ := RealProjectivePlane.surjective_ofSphere (g (hemiMap sgn hsgn z0))
    obtain ⟨Hlift, hHlift_cont, hHlift_lift, _⟩ := exists_continuous_homotopy_lift
      (fun p : unitInterval × D ↦ g (hemiMap sgn hsgn (scale p)))
      (hg.comp ((continuous_hemiMap sgn hsgn).comp hscale_cont))
      (fun _ ↦ q₀) continuous_const (fun z ↦ by
        have hs0 : scale (0, z) = z0 := Subtype.ext (by simp [scale, z0])
        rw [hs0, hq₀])
    refine ⟨fun z ↦ Hlift (1, z),
      hHlift_cont.comp (continuous_const.prodMk continuous_id), fun z ↦ ?_⟩
    have hs1 : scale (1, z) = z := Subtype.ext (by simp [scale])
    rw [hHlift_lift (1, z), hs1]
  obtain ⟨fPos, hfPos_cont, hfPos_lift⟩ := hlift_hemi 1 (by norm_num)
  obtain ⟨fNeg, hfNeg_cont, hfNeg_lift⟩ := hlift_hemi (-1) (by norm_num)
  let gPos : S² → S² := fPos ∘ sphereProjDisk
  let gNeg : S² → S² := fNeg ∘ sphereProjDisk
  have hgPos_cont : Continuous gPos := hfPos_cont.comp continuous_sphereProjDisk
  have hgNeg_cont : Continuous gNeg := hfNeg_cont.comp continuous_sphereProjDisk
  -- The equator `Eq = {x ∈ S² | x 2 = 0}` is connected (continuous image of `Circle`).
  let eqMap : Circle → S² := fun z ↦
    ⟨WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply] at this
        nlinarith [this]
      have hsum : ∑ i : Fin 3,
          ‖(WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im, 0] : E₃) i‖ ^ 2 = 1 := by
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        change (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + (0 : ℝ) ^ 2 = 1
        linarith
      rw [hsum, Real.sqrt_one]⟩
  have heqMap_cont : Continuous eqMap := by
    refine Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const
  let EqSet : Set S² := {x : S² | (x : E₃) 2 = 0}
  have hEq_range : EqSet = range eqMap := by
    ext x
    constructor
    · intro hx2
      change (x : E₃) 2 = 0 at hx2
      have h1 : (x : E₃) 0 ^ 2 + (x : E₃) 1 ^ 2 = 1 := by
        have hn : ‖(x : E₃)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
        simp only [Real.norm_eq_abs, sq_abs, hx2] at hn
        linarith
      let z : Circle := ⟨⟨(x : E₃) 0, (x : E₃) 1⟩, by
        rw [show ({ re := (x : E₃) 0, im := (x : E₃) 1 } : ℂ) ∈ Submonoid.unitSphere ℂ ↔
            ‖({ re := (x : E₃) 0, im := (x : E₃) 1 } : ℂ)‖ = 1 by simp [Submonoid.unitSphere]]
        rw [Complex.norm_def, Complex.normSq_mk]
        rw [show (x : E₃) 0 * (x : E₃) 0 + (x : E₃) 1 * (x : E₃) 1 = 1 by nlinarith,
          Real.sqrt_one]⟩
      refine ⟨z, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      fin_cases i <;> simp [eqMap, z, hx2]
    · rintro ⟨z, rfl⟩
      rfl
  have hEq_conn : IsPreconnected EqSet := by
    rw [hEq_range]
    exact isPreconnected_range heqMap_cont
  have hEq_either : ∀ x ∈ EqSet, gNeg x = gPos x ∨ gNeg x = sphereAntipodal (gPos x) := by
    intro x hx2
    have h1 : RealProjectivePlane.ofSphere (gPos x) = g x := by
      dsimp [gPos]
      rw [hfPos_lift, hemiMap_pos_sphereProjDisk (le_of_eq hx2.symm)]
    have h2 : RealProjectivePlane.ofSphere (gNeg x) = g x := by
      dsimp [gNeg]
      rw [hfNeg_lift, hemiMap_neg_sphereProjDisk (le_of_eq hx2)]
    rcases (RealProjectivePlane.ofSphere_eq_iff (gNeg x) (gPos x)).1 (h2.trans h1.symm) with h | h
    · exact Or.inl h
    · exact Or.inr (Subtype.ext h)
  -- Split `EqSet` into the two disjoint closed sets `{gNeg = gPos}` and `{gNeg = -gPos}`.
  let C₁ : Set S² := {x : S² | gNeg x = gPos x}
  let C₂ : Set S² := {x : S² | gNeg x = sphereAntipodal (gPos x)}
  have hC₁_closed : IsClosed C₁ := isClosed_eq hgNeg_cont hgPos_cont
  have hC₂_closed : IsClosed C₂ :=
    isClosed_eq hgNeg_cont (sphereAntipodal.continuous.comp hgPos_cont)
  have hC_disj : EqSet ∩ (C₁ ∩ C₂) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, C₁, C₂, mem_ofPred_eq]
    rintro ⟨_, h1, h2⟩
    have hanti : sphereAntipodal (gPos x) = gPos x := h2.symm.trans h1
    have hneg : -(gPos x : E₃) = (gPos x : E₃) := congrArg Subtype.val hanti
    have hx0 : (gPos x : E₃) = 0 := by
      have : (2 : ℝ) • (gPos x : E₃) = 0 := by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hneg.symm
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have hn := norm_eq_of_mem_sphere (gPos x)
    rw [hx0, norm_zero] at hn
    norm_num at hn
  have hsign : (∀ x ∈ EqSet, gNeg x = gPos x) ∨
      (∀ x ∈ EqSet, sphereAntipodal (gNeg x) = gPos x) := by
    have hsub := isPreconnected_iff_subset_of_disjoint_closed.1 hEq_conn C₁ C₂
      hC₁_closed hC₂_closed hEq_either hC_disj
    rcases hsub with h1 | h2
    · exact Or.inl fun x hx ↦ h1 hx
    · refine Or.inr fun x hx ↦ ?_
      have h2x : gNeg x = sphereAntipodal (gPos x) := h2 hx
      rw [h2x, sphereAntipodal_invol]
  -- Glue `gPos` on `{x 2 ≥ 0}` and `gNeg'` (either `gNeg` or `-gNeg`) on `{x 2 ≤ 0}`.
  let gNeg' : S² → S² := if ∀ x ∈ EqSet, gNeg x = gPos x then gNeg else sphereAntipodal ∘ gNeg
  have hgNeg'_cont : Continuous gNeg' := by
    dsimp [gNeg']; split_ifs
    · exact hgNeg_cont
    · exact sphereAntipodal.continuous.comp hgNeg_cont
  have hgNeg'_lift : ∀ x : S², (x : E₃) 2 ≤ 0 → RealProjectivePlane.ofSphere (gNeg' x) = g x := by
    intro x hx
    have hbase : RealProjectivePlane.ofSphere (gNeg x) = g x := by
      dsimp [gNeg]; rw [hfNeg_lift, hemiMap_neg_sphereProjDisk hx]
    dsimp [gNeg']; split_ifs
    · exact hbase
    · change RealProjectivePlane.ofSphere (sphereAntipodal (gNeg x)) = g x
      rw [← hbase]
      exact (RealProjectivePlane.ofSphere_eq_iff _ _).2 (Or.inr rfl)
  have hg_agree : ∀ x : S², (x : E₃) 2 = 0 → gNeg' x = gPos x := by
    intro x hx
    dsimp [gNeg']; split_ifs with h
    · exact h x hx
    · exact (hsign.resolve_left h) x hx
  let glift : S² → S² := fun x ↦ if 0 ≤ (x : E₃) 2 then gPos x else gNeg' x
  have hglift_cont : Continuous glift := by
    let Hpos : Set S² := {x : S² | 0 ≤ (x : E₃) 2}
    let Hneg : Set S² := {x : S² | (x : E₃) 2 ≤ 0}
    have hHpos_c : IsClosed Hpos :=
      isClosed_le continuous_const ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val)
    have hHneg_c : IsClosed Hneg :=
      isClosed_le ((EuclideanSpace.proj 2).continuous.comp continuous_subtype_val) continuous_const
    rw [continuous_iff_isClosed]
    intro C hCc
    have heq : glift ⁻¹' C = (Hpos ∩ gPos ⁻¹' C) ∪ (Hneg ∩ gNeg' ⁻¹' C) := by
      ext x
      simp only [mem_preimage, mem_union, mem_inter_iff, Hpos, Hneg, mem_ofPred_eq]
      by_cases h0 : 0 ≤ (x : E₃) 2
      · simp only [glift, h0, ↓reduceIte, true_and]
        constructor
        · exact Or.inl
        · rintro (h | ⟨hle, hneg⟩)
          · exact h
          · have heq0 : (x : E₃) 2 = 0 := le_antisymm hle h0
            rwa [hg_agree x heq0] at hneg
      · have hle : (x : E₃) 2 ≤ 0 := le_of_not_ge h0
        simp [glift, h0, hle]
    rw [heq]
    exact (hHpos_c.inter (hCc.preimage hgPos_cont)).union (hHneg_c.inter (hCc.preimage hgNeg'_cont))
  refine ⟨glift, hglift_cont, fun x ↦ ?_⟩
  by_cases h0 : 0 ≤ (x : E₃) 2
  · simp only [glift, h0, ↓reduceIte]
    change RealProjectivePlane.ofSphere (fPos (sphereProjDisk x)) = g x
    rw [hfPos_lift, hemiMap_pos_sphereProjDisk h0]
  · simp only [glift, h0, ↓reduceIte]
    exact hgNeg'_lift x (le_of_not_ge h0)

/-- **The real projective plane `ℝP²` has the fixed-point property** (corollary of the covering-lift
theorem and the Hairy Ball Theorem on `S²`). -/
theorem realProjectivePlane_fixedPointProperty : FixedPointProperty RealProjectivePlane := by
  refine ⟨fun f hf ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨glift, hglift_cont, hglift_lift⟩ :=
    exists_continuous_lift_ofSphere (f ∘ RealProjectivePlane.ofSphere)
      (hf.comp RealProjectivePlane.continuous_ofSphere)
  let v : S² → E₃ := fun x ↦ (glift x : E₃) - inner ℝ (glift x : E₃) (x : E₃) • (x : E₃)
  have hv_cont : Continuous v := by
    have hgl : Continuous (fun x : S² ↦ (glift x : E₃)) := continuous_subtype_val.comp hglift_cont
    have hin : Continuous (fun x : S² ↦ inner ℝ (glift x : E₃) (x : E₃)) :=
      hgl.inner continuous_subtype_val
    exact hgl.sub (hin.smul continuous_subtype_val)
  have hv_tan : ∀ x : S², inner ℝ (v x) (x : E₃) = 0 := fun x ↦ by
    dsimp [v]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x]
    ring
  obtain ⟨x, hx⟩ := hairy_ball_sphere2 v hv_cont hv_tan
  set c : ℝ := inner ℝ (glift x : E₃) (x : E₃)
  have heq : (glift x : E₃) = c • (x : E₃) := sub_eq_zero.1 hx
  have hnorm : |c| = 1 := by
    have h1 := congrArg norm heq
    rw [norm_eq_of_mem_sphere (glift x), norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere x, mul_one] at h1
    exact h1.symm
  have hsame : RealProjectivePlane.ofSphere (glift x) = RealProjectivePlane.ofSphere x := by
    rw [RealProjectivePlane.ofSphere_eq_iff]
    rcases abs_eq (zero_le_one' ℝ) |>.1 hnorm with hc | hc
    · exact Or.inl (Subtype.ext (by rwa [hc, one_smul] at heq))
    · exact Or.inr (by rwa [hc, neg_one_smul] at heq)
  rw [hglift_lift x] at hsame
  exact hnone (RealProjectivePlane.ofSphere x) hsame

/-- The real projective plane `ℝP²` is not contractible (lifting a contraction through `S² → ℝP²`
would contract `S²`). -/
theorem realProjectivePlane_not_contractible : ¬ContractibleSpace RealProjectivePlane := by
  intro _
  apply sphere_not_contractible
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨p₀, ⟨H⟩⟩ := id_nullhomotopic RealProjectivePlane
  obtain ⟨Hlift, hHlift_cont, hHlift_lift, hHlift_zero⟩ := exists_continuous_homotopy_lift
    (fun q : unitInterval × S² ↦ H (q.1, RealProjectivePlane.ofSphere q.2))
    (H.continuous.comp (continuous_fst.prodMk
      (RealProjectivePlane.continuous_ofSphere.comp continuous_snd)))
    id continuous_id (fun x ↦ by simp [H.apply_zero])
  obtain ⟨q₀, hq₀⟩ := RealProjectivePlane.surjective_ofSphere p₀
  have _ : PathConnectedSpace S² := Sphere.pathConnectedSpace
  have hconst : ∀ x : S², Hlift (1, x) = q₀ ∨ Hlift (1, x) = sphereAntipodal q₀ := fun x ↦ by
    have h1 : RealProjectivePlane.ofSphere (Hlift (1, x)) = RealProjectivePlane.ofSphere q₀ := by
      rw [hHlift_lift (1, x), H.apply_one, hq₀]; rfl
    rcases (RealProjectivePlane.ofSphere_eq_iff _ _).1 h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Subtype.ext h)
  let A₁ : Set S² := {x : S² | Hlift (1, x) = q₀}
  let A₂ : Set S² := {x : S² | Hlift (1, x) = sphereAntipodal q₀}
  have hA₁c : IsClosed A₁ :=
    isClosed_eq (hHlift_cont.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hA₂c : IsClosed A₂ :=
    isClosed_eq (hHlift_cont.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hA_disj : (univ : Set S²) ∩ (A₁ ∩ A₂) = ∅ := by
    ext x
    simp only [univ_inter, mem_inter_iff, mem_empty_iff_false, iff_false, A₁, A₂, mem_ofPred_eq]
    rintro ⟨h1, h2⟩
    have hanti : sphereAntipodal q₀ = q₀ := h2.symm.trans h1
    have hneg : -(q₀ : E₃) = (q₀ : E₃) := by
      have := congrArg Subtype.val hanti
      simpa [sphereAntipodal] using this
    have hx0 : (q₀ : E₃) = 0 := by
      have : (2 : ℝ) • (q₀ : E₃) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hneg.symm
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have hn := norm_eq_of_mem_sphere q₀
    rw [hx0, norm_zero] at hn
    norm_num at hn
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_univ A₁ A₂
    hA₁c hA₂c (fun x _ ↦ hconst x) hA_disj
  rcases hsub with h1 | h2
  · refine ⟨q₀, ⟨{ toContinuousMap := ⟨Hlift, hHlift_cont⟩
                   map_zero_left := hHlift_zero
                   map_one_left := fun x ↦ h1 (mem_univ x) }⟩⟩
  · refine ⟨sphereAntipodal q₀, ⟨{ toContinuousMap := ⟨Hlift, hHlift_cont⟩
                                   map_zero_left := hHlift_zero
                                   map_one_left := fun x ↦ h2 (mem_univ x) }⟩⟩

/-- The real projective plane `ℝP²` does not admit a topological group structure. -/
theorem realProjectivePlane_not_admitsTopologicalGroupStructure :
    ¬AdmitsTopologicalGroupStructure RealProjectivePlane := fun _ ↦ by
  have _ : FixedPointProperty RealProjectivePlane := realProjectivePlane_fixedPointProperty
  have _ : Subsingleton RealProjectivePlane :=
    admitsTopologicalGroupStructure_fixedPointProperty_subsingleton
  have _ : Nontrivial RealProjectivePlane := RealProjectivePlane.nontrivial
  exact false_of_nontrivial_of_subsingleton RealProjectivePlane

/-- The real projective plane `ℝP²` is countable dense homogeneous. -/
theorem realProjectivePlane_countableDenseHomogeneous :
    CountableDenseHomogeneousSpace RealProjectivePlane := by
  have _ : CompactSpace RealProjectivePlane := RealProjectivePlane.compactSpace
  have _ : MetrizableSpace RealProjectivePlane := RealProjectivePlane.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric RealProjectivePlane
  refine cdh_of_locally_plane fun p ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_rp2ChartDomain p
  exact ⟨rp2ChartDomain i, isOpen_rp2ChartDomain i, hi, ⟨rp2ChartHomeomorph i⟩⟩

/-- The real projective plane `ℝP²` does not have covering dimension at most `1`. -/
theorem realProjectivePlane_not_dimAtMostOne : ¬DimAtMostOneSpace RealProjectivePlane := by
  intro _
  have _ : T2Space RealProjectivePlane := RealProjectivePlane.t2Space
  let f : unitInterval × unitInterval → RealProjectivePlane := fun q ↦
    ((rp2ChartHomeomorph 0).symm ((q.1 : ℝ), (q.2 : ℝ))).val
  have hf_cont : Continuous f :=
    continuous_subtype_val.comp ((rp2ChartHomeomorph 0).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have hf_inj : Injective f := fun q₁ q₂ h ↦ by
    have h1 : ((q₁.1 : ℝ), (q₁.2 : ℝ)) = ((q₂.1 : ℝ), (q₂.2 : ℝ)) :=
      (rp2ChartHomeomorph 0).symm.injective (Subtype.ext h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  exact not_dimAtMostOneSpace_unitInterval_sq
    (dimAtMostOneSpace_of_isClosedEmbedding (hf_cont.isClosedEmbedding hf_inj))

/-- The real projective plane `ℝP²` is finite-dimensional. -/
theorem realProjectivePlane_finiteDimensional : FiniteDimensionalSpace RealProjectivePlane := by
  have _ : CompactSpace RealProjectivePlane := RealProjectivePlane.compactSpace
  have _ : T2Space RealProjectivePlane := RealProjectivePlane.t2Space
  let O : Fin 3 → Set RealProjectivePlane := fun i ↦ {p | 1 / 4 < RealProjectivePlane.proj p i i}
  let F : Fin 3 → Set RealProjectivePlane := fun i ↦ {p | 1 / 4 ≤ RealProjectivePlane.proj p i i}
  have hOo : ∀ i, IsOpen (O i) := fun i ↦
    isOpen_lt continuous_const
      ((continuous_apply i).comp ((continuous_apply i).comp RealProjectivePlane.continuous_proj))
  have hOF : ∀ i, O i ⊆ F i := fun i p hp ↦
    le_of_lt (show 1 / 4 < RealProjectivePlane.proj p i i from hp)
  have hOcov : (⋃ i, O i) = univ := eq_univ_of_forall fun p ↦ by
    by_contra h
    simp only [mem_iUnion, not_exists, O, mem_ofPred_eq, not_lt] at h
    have hsum : ∑ i : Fin 3, RealProjectivePlane.proj p i i ≤ 3 / 4 := by
      have : ∑ i : Fin 3, RealProjectivePlane.proj p i i ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ h i
      linarith [show (∑ _i : Fin 3, (1 / 4 : ℝ)) = 3 / 4 by norm_num]
    linarith [sum_proj_diag p]
  refine finiteDimensional_of_finite_open_closed_cover O F hOo hOF hOcov fun i ↦ ?_
  have hFc : IsClosed (F i) :=
    isClosed_le continuous_const
      ((continuous_apply i).comp ((continuous_apply i).comp RealProjectivePlane.continuous_proj))
  have _ : CompactSpace (F i) := isCompact_iff_compactSpace.1 hFc.isCompact
  have hFsub : ∀ p : F i, p.val ∈ rp2ChartDomain i := fun p ↦ by
    change 0 < RealProjectivePlane.proj p.val i i
    linarith [show (1 / 4 : ℝ) ≤ RealProjectivePlane.proj p.val i i from p.property]
  let emb : F i → (ℝ × ℝ) := fun p ↦ rp2ChartHomeomorph i ⟨p.val, hFsub p⟩
  have hemb_cont : Continuous emb :=
    (rp2ChartHomeomorph i).continuous.comp (continuous_subtype_val.subtype_mk hFsub)
  have hemb_inj : Injective emb := fun p q h ↦
    Subtype.ext (congrArg (fun u : rp2ChartDomain i ↦ u.val) ((rp2ChartHomeomorph i).injective h))
  have _ : FiniteDimensionalSpace (ℝ × ℝ) := plane_finiteDimensional
  exact finiteDimensionalSpace_of_isClosedEmbedding (hemb_cont.isClosedEmbedding hemb_inj)

/-- The real projective plane `ℝP²` is countable-dimensional. -/
theorem realProjectivePlane_countableDimensional :
    CountableDimensionalSpace RealProjectivePlane := by
  have _ : CompactSpace RealProjectivePlane := RealProjectivePlane.compactSpace
  have _ : MetrizableSpace RealProjectivePlane := RealProjectivePlane.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric RealProjectivePlane
  have _ : FiniteDimensionalSpace RealProjectivePlane := realProjectivePlane_finiteDimensional
  exact finiteDimensional_secondCountable_regular_countableDimensional

/-- The real projective plane `ℝP²` is weakly infinite-dimensional. -/
theorem realProjectivePlane_weaklyInfiniteDimensional :
    WeaklyInfiniteDimensionalSpace RealProjectivePlane := by
  have _ : CompactSpace RealProjectivePlane := RealProjectivePlane.compactSpace
  have _ : MetrizableSpace RealProjectivePlane := RealProjectivePlane.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric RealProjectivePlane
  have _ : CountableDimensionalSpace RealProjectivePlane := realProjectivePlane_countableDimensional
  exact countableDimensional_secondCountable_completelyNormal_weaklyInfiniteDimensional

/-- The real projective plane `ℝP²` has no countable dispersion set. -/
theorem realProjectivePlane_not_hasCountableDispersionSet :
    ¬HasCountableDispersionSet RealProjectivePlane := fun _ ↦ by
  have _ : CompactSpace RealProjectivePlane := RealProjectivePlane.compactSpace
  have _ : MetrizableSpace RealProjectivePlane := RealProjectivePlane.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric RealProjectivePlane
  exact realProjectivePlane_not_dimAtMostOne
    sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne

end RealProjectivePlaneProperties

end TopologyByExample.PolishSpaces
