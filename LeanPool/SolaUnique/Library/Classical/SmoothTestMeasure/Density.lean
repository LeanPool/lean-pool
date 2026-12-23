/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Defs
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Density of smooth tests in `C₀`

For bounded open `Ω ⊆ ℝⁿ` and either problem `P`, the span `smoothTestSubmodule P Ω hΩ` of the
restrictions of the smooth tests `P.IsSmoothTest Ω` to the carrier `P.carrier Ω` is dense in
`C₀(P.carrier Ω, ℝ)` for the sup norm (`PLaplace.dense_smooth_testSpace`).

* Dirichlet: a function of `C₀(Ω)` is truncated at a small level, so that it vanishes outside a
  compact subset of `Ω`; extended by zero it is continuous on `ℝⁿ`, and its mollification by a
  normed `ContDiffBump` of small radius is a `C^∞_c(Ω)` function uniformly close to it.
* Neumann: the carrier `closure Ω` is compact, and the restrictions of ambient `C^∞` functions
  form a subalgebra of `C(closure Ω, ℝ)` that separates points (through the coordinates), hence
  is dense by the Stone–Weierstrass theorem.
-/

public section

open MeasureTheory
open scoped ZeroAtInfty

namespace PLaplace

section M1Helpers

open Metric Set Filter Function Topology ContinuousLinearMap
open scoped Convolution ContDiff Pointwise

/-- A pointwise bound on two functions of `C₀(X, ℝ)` bounds their distance. -/
theorem M1_dist_le_of_forall {X : Type*} [TopologicalSpace X] {f g : C₀(X, ℝ)} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, dist (f x) (g x) ≤ C) : dist f g ≤ C := by
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  exact (BoundedContinuousFunction.dist_le hC).2 fun x => h x

/-- A continuous function on `ℝⁿ` vanishing outside a compact subset `K` of an open set `U` is
uniformly approximated by smooth functions with compact support inside `U` (mollification). -/
theorem M1_exists_smooth_approx {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) {g : (Fin n → ℝ) → ℝ}
    (hg : Continuous g) (hgK : ∀ x, x ∉ K → g x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      ∀ x, dist (φ x) (g x) ≤ ε := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hgc : HasCompactSupport g := HasCompactSupport.intro hK hgK
  obtain ⟨δ, hδ, hgδ⟩ :=
    Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) ε hε
  have hR : 0 < min δ r := lt_min hδ hr
  let b : ContDiffBump (0 : Fin n → ℝ) := ⟨min δ r / 2, min δ r, half_pos hR, half_lt_self hR⟩
  refine ⟨b.normed volume ⋆[lsmul ℝ ℝ, volume] g, ?_, ?_, ?_, ?_⟩
  · exact b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed
      hg.locallyIntegrable
  · exact b.hasCompactSupport_normed.convolution _ hgc
  · have hsub : support (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) ⊆
        closedBall (0 : Fin n → ℝ) r + K := by
      refine (support_convolution_subset _).trans (add_subset_add ?_ ?_)
      · rw [b.support_normed_eq]
        exact ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _))
      · intro x hx
        by_contra h
        exact hx (hgK x h)
    have hcl : IsCompact (closedBall (0 : Fin n → ℝ) r + K) := (isCompact_closedBall 0 r).add hK
    refine (closure_minimal hsub hcl.isClosed).trans ?_
    rintro _ ⟨a, ha, k, hk, rfl⟩
    apply hrU
    refine mem_cthickening_of_dist_le _ k r K hk ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    simpa using ha
  · intro x
    refine b.dist_normed_convolution_le hg.aestronglyMeasurable fun y hy => ?_
    exact (hgδ (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _))).le

/-- The Dirichlet case of `PLaplace.dense_smooth_testSpace`. -/
theorem M1_dense_dirichlet {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    Dense (smoothTestSubmodule .dirichlet Ω hΩ : Set C₀(Problem.carrier .dirichlet Ω, ℝ)) := by
  classical
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  set η := ε / 3 with hη_def
  have hη : 0 < η := by positivity
  -- truncation at level `η`
  let c : ℝ → ℝ := fun t => t - max (-η) (min t η)
  have hc : Continuous c := by fun_prop
  have hc_dist : ∀ t, dist t (c t) ≤ η := by
    intro t
    have h1 : max (-η) (min t η) ≤ η := max_le (by linarith) (min_le_right _ _)
    have h2 : -η ≤ max (-η) (min t η) := le_max_left _ _
    rw [Real.dist_eq, abs_le]
    simp only [c]
    constructor <;> linarith
  have hc_zero : ∀ t, |t| < η → c t = 0 := by
    intro t ht
    rw [abs_lt] at ht
    simp only [c]
    rw [min_eq_left ht.2.le, max_eq_right ht.1.le, sub_self]
  -- a compact set outside of which `|f| < η`
  obtain ⟨K, hK, hKf⟩ :=
    Filter.mem_cocompact.1 (f.zero_at_infty' (Metric.ball_mem_nhds (0 : ℝ) hη))
  set K' : Set (Fin n → ℝ) := Subtype.val '' K with hK'_def
  have hK' : IsCompact K' := hK.image continuous_subtype_val
  have hK'Ω : K' ⊆ (Ω : Set (Fin n → ℝ)) := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  -- the truncation of `f`, extended by zero
  let g : (Fin n → ℝ) → ℝ := fun y =>
    if h : y ∈ (Ω : Set (Fin n → ℝ)) then c (f ⟨y, h⟩) else 0
  have hgK : ∀ y, y ∉ K' → g y = 0 := by
    intro y hy
    simp only [g]
    split_ifs with h
    · apply hc_zero
      have hyK : (⟨y, h⟩ : Problem.carrier .dirichlet Ω) ∈ Kᶜ := fun h' => hy ⟨_, h', rfl⟩
      have := hKf hyK
      simpa [Real.dist_eq] using this
    · rfl
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ (Ω : Set (Fin n → ℝ))
    · have hon : ContinuousOn g (Ω : Set (Fin n → ℝ)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (Ω : Set (Fin n → ℝ)).domRestrict g = fun x => c (f x) := by
          funext x
          exact dite_eq_left x.2
        rw [this]
        exact hc.comp f.continuous
      exact hon.continuousAt (Ω.isOpen.mem_nhds hy)
    · have hyK : y ∈ K'ᶜ := fun h => hy (hK'Ω h)
      have : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hyK] with z hz using hgK z hz
      exact continuousAt_const.congr this.symm
  -- mollify
  obtain ⟨φ, hφ, hφcs, hφΩ, hφg⟩ :=
    M1_exists_smooth_approx Ω.isOpen hK' hK'Ω hg hgK hη
  have hφc : Continuous φ := hφ.continuous
  have hψcs : HasCompactSupport (fun x : Problem.carrier .dirichlet Ω => φ x) := by
    have hT : IsCompact (Subtype.val ⁻¹' tsupport φ : Set (Problem.carrier .dirichlet Ω)) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
      convert hφcs.isCompact using 1
      exact Set.inter_eq_right.2 hφΩ
    exact hT.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage φ continuous_subtype_val)
  let ψ : C₀(Problem.carrier .dirichlet Ω, ℝ) :=
    { toFun := fun x => φ x
      continuous_toFun := hφc.comp continuous_subtype_val
      zero_at_infty' := hψcs.is_zero_at_infty }
  refine ⟨ψ, Submodule.subset_span ⟨φ, ⟨hφ, hφcs, hφΩ⟩, fun x => rfl⟩, ?_⟩
  refine lt_of_le_of_lt (M1_dist_le_of_forall (C := 2 * η) (by positivity) fun x => ?_)
    (by rw [hη_def]; linarith)
  have hgx : g x = c (f x) := dite_eq_left x.2
  calc dist (f x) (ψ x) ≤ dist (f x) (g x) + dist (g x) (ψ x) := dist_triangle _ _ _
    _ ≤ η + η := by
        gcongr
        · rw [hgx]; exact hc_dist _
        · rw [dist_comm]; exact hφg x
    _ = 2 * η := by ring

/-- The Neumann case of `PLaplace.dense_smooth_testSpace`. -/
theorem M1_dense_neumann {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    Dense (smoothTestSubmodule .neumann Ω hΩ : Set C₀(Problem.carrier .neumann Ω, ℝ)) := by
  have : CompactSpace (Problem.carrier .neumann Ω) :=
    isCompact_iff_compactSpace.1 hΩ.isCompact_closure
  let A : Subalgebra ℝ C(Problem.carrier .neumann Ω, ℝ) :=
    { carrier := {g | ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x, g x = φ x}
      mul_mem' := by
        rintro a b ⟨φ, hφ, ha⟩ ⟨ψ, hψ, hb⟩
        exact ⟨φ * ψ, hφ.mul hψ, fun x => by simp [ha, hb]⟩
      add_mem' := by
        rintro a b ⟨φ, hφ, ha⟩ ⟨ψ, hψ, hb⟩
        exact ⟨φ + ψ, hφ.add hψ, fun x => by simp [ha, hb]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => by simp⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : Fin n → ℝ) ≠ y := fun h => hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨_, ⟨⟨fun z => (z : Fin n → ℝ) i, (continuous_apply i).comp continuous_subtype_val⟩,
      ⟨fun z => z i, contDiff_apply ℝ (fun _ : Fin n => ℝ) i, fun _ => rfl⟩, rfl⟩, hi⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hF : (f : C(Problem.carrier .neumann Ω, ℝ)) ∈
      closure (A : Set C(Problem.carrier .neumann Ω, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨G, ⟨φ, hφ, hG⟩, hdist⟩ := Metric.mem_closure_iff.1 hF ε hε
  refine ⟨ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty G,
    Submodule.subset_span ⟨φ, hφ, fun x => hG x⟩, ?_⟩
  refine lt_of_le_of_lt (M1_dist_le_of_forall dist_nonneg fun x => ?_) hdist
  exact ContinuousMap.dist_apply_le_dist (f := (f : C(Problem.carrier .neumann Ω, ℝ))) (g := G) x

end M1Helpers

/-- For bounded open `Ω`, the restrictions of `C^∞_c(Ω)` are sup-norm dense in `C₀(Ω)`, and the
restrictions of ambient `C^∞` functions are dense in `C(closure Ω) = C₀(closure Ω)`. -/
theorem dense_smooth_testSpace {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    Dense (smoothTestSubmodule P Ω hΩ : Set C₀(P.carrier Ω, ℝ)) := by
  cases P
  · exact M1_dense_dirichlet Ω hΩ
  · exact M1_dense_neumann Ω hΩ

end PLaplace

end
