/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.SectionLimit
public import LeanPool.C182DirectionalRank.C182Rank.PhysicalFeatureSequential
public import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

/-! The unnormalized Fredholm limit along *every* finite subset, even for
uncountable basis labels. Only countably many continuous coefficient functions
are active on a separable observation site. Thus the global directed limit is
not incorrectly justified by dominated convergence on a non-countably-based filter. -/

@[expose] public section

noncomputable section
open MeasureTheory C182Rank Filter Finset
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace C182Fredholm
variable {E X I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]

theorem countable_active_coordinates (b : HilbertBasis I ℂ E) (e : X → E)
    (hc : ∀ i, Continuous (frameCoefficient b e i)) :
    ∃ U : Set I, U.Countable ∧ ∀ j, j ∉ U → frameCoefficient b e j = 0 := by
  classical
  obtain ⟨D,hD,hden⟩ := TopologicalSpace.exists_countable_dense X
  let U := ⋃ p : D, Function.support (fun i => frameCoefficient b e i (p : X))
  refine ⟨U,?_,?_⟩
  · let _ := hD.to_subtype
    refine Set.countable_iUnion fun p => ?_
    have h : Summable (fun j => ‖frameCoefficient b e j (p : X)‖^2) :=
      summable_of_sum_le (fun _ => sq_nonneg _) (fun s => frameCoefficient_bessel b e s p)
    have eq : Function.support (fun j => ‖frameCoefficient b e j (p : X)‖^2) =
        Function.support (fun i => frameCoefficient b e i (p : X)) := by ext; simp
    exact eq ▸ h.countable_support
  · intro j hj
    refine Continuous.ext_on hden (hc j) continuous_const ?_
    intro y hy
    by_contra hn
    exact hj (Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hn⟩)

theorem directed_feature_det [MeasurableSpace X] [DecidableEq I]
    (μ : Measure X) [IsFiniteMeasure μ] (b : HilbertBasis I ℂ E) (e : X → E)
    (hc : ∀ i, Continuous (frameCoefficient b e i))
    (hi : ∀ i j, Integrable (fun x => frameCoefficient b e i x * conj (frameCoefficient b e j x)) μ)
    (C : ℝ) (hb : ∀ s y, (∑ j ∈ s, ‖frameCoefficient b e j y‖ ^ 2) ≤ C) :
    Tendsto (fun s : Finset I => (1 - sectionGram μ (frameCoefficient b e) s).det.re) atTop
      (𝓝 (∑' n, (-1 : ℝ)^n * coefficient μ (fun y z => ⟪e y,e z⟫_ℂ) n)) := by
  classical
  obtain ⟨U,hU,hz⟩ := countable_active_coordinates b e hc
  let _ := hU.to_subtype
  let φ := frameCoefficient b e
  let f (i : U) := φ i.val
  let pre (s : Finset I) : Finset U := s.preimage Subtype.val Subtype.val_injective.injOn
  have hpre : Tendsto pre atTop atTop := tendsto_finset_preimage_atTop_atTop Subtype.val_injective
  have hkeq (s : Finset I) : sectionKernel f (pre s) = sectionKernel φ s := by
    funext y z
    rw [sectionKernel_eq_sum, sectionKernel_eq_sum]
    exact Finset.sum_preimage (Subtype.val : U → I) s _ (fun j => conj (φ j y) * φ j z) <|
      fun j _ hj => by
        have hn : j ∉ U := fun hj' => hj ⟨⟨j,hj'⟩,rfl⟩
        simp [φ,hz j hn]
  have hco (s : Finset U) (y : X) : (∑ j ∈ s, ‖f j y‖^2) ≤ C := by
    simpa only [Finset.sum_map, Function.Embedding.coe_subtype, f,φ] using
      hb (s.map (Function.Embedding.subtype (· ∈ U))) y
  have hk (n : ℕ) (p : Fin n → X) :
      Tendsto (fun s : Finset U => corr (sectionKernel f s) p) atTop
        (𝓝 (corr (fun y z => ⟪e y,e z⟫_ℂ) p)) := by
    have entry (y z : X) : Tendsto (fun s : Finset U => sectionKernel f s y z) atTop (𝓝 ⟪e y,
        e z⟫_ℂ) := by
      let h (i : I) := conj (φ i y) * φ i z
      have sumall : HasSum h ⟪e y,e z⟫_ℂ := by
        simpa only [h,φ,frameCoefficient,inner_conj_symm] using b.hasSum_inner_mul_inner (e y) (e z)
      have sub : Function.support h ⊆ U := by
        intro i hne
        by_contra hn
        exact hne (by simp [h,φ,hz i hn])
      have ss := (hasSum_subtype_iff_of_support_subset sub).mpr sumall
      simp_rw [sectionKernel_eq_sum]
      exact ss
    have hmat : Tendsto (fun s : Finset U => Matrix.of fun i j => sectionKernel f s (p i) (p j))
        atTop (𝓝 (Matrix.of fun i j => ⟪e (p i), e (p j)⟫_ℂ)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => entry (p i) (p j)
    exact continuous_id.matrix_det.continuousAt.tendsto.comp hmat
  have hlim := section_det_tendsto μ f id (fun i j => hi _ _) C hco _ hk
  have he (s : Finset I) :
      (1 - sectionGram μ f (pre s)).det.re = (1 - sectionGram μ φ s).det.re := by
    have h1 := finite_kernel_hole μ (fun j : pre s => f j.val) (fun i j => hi _ _)
    have h2 := finite_kernel_hole μ (fun j : s => φ j.val) (fun i j => hi _ _)
    change HasSum (fun n => (-1 : ℝ)^n * coefficient μ (sectionKernel f (pre s)) n) _ at h1
    rw [hkeq] at h1
    exact h1.unique h2
  simpa only [Function.comp_def,id_eq,he] using hlim.comp hpre

end C182Fredholm
