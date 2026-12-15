/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187NodalTiling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Separable

/-! Restriction of absolutely continuous slices by the actual nodal domains in configuration
    space. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C187

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
variable {ψ : X → ℝ} {γ : ℝ → X}

/-- Endpoints of a zero-free segment along a continuous curve lie in the same selected
nodal union, or are both outside it. -/
theorem mem_nodalUnion_endpoints_iff_of_zeroFree (hψ : Continuous ψ) (hγ : Continuous γ)
    (S : Set (NodalDomains ψ)) {x y : ℝ} (hfree : ∀ t ∈ uIcc x y, ψ (γ t) ≠ 0) :
    γ x ∈ nodalUnion ψ S ↔ γ y ∈ nodalUnion ψ S := by
  have hopen : IsOpen {w : X | ψ w ≠ 0} := isOpen_ne_fun hψ continuous_const
  let : LocallyConnectedSpace {w : X // ψ w ≠ 0} := hopen.locallyConnectedSpace
  let : PreconnectedSpace (uIcc x y) := Subtype.preconnectedSpace isPreconnected_uIcc
  let lifted (t : uIcc x y) : {w : X // ψ w ≠ 0} := ⟨γ t, hfree t t.property⟩
  have hlifted : Continuous lifted :=
    (hγ.comp continuous_subtype_val).subtype_mk (fun t ↦ hfree t t.property)
  have heq := (ConnectedComponents.continuous_coe.comp hlifted).isConst_of_preconnectedSpace
    ⟨x, left_mem_uIcc⟩ ⟨y, right_mem_uIcc⟩
  simp only [Function.comp_apply] at heq
  rw [mem_nodalUnion (lifted ⟨x, left_mem_uIcc⟩),
    mem_nodalUnion (lifted ⟨y, right_mem_uIcc⟩), heq]

private theorem nodalLine_segment_reduction (hψ : Continuous ψ) (hγ : Continuous γ)
    (S : Set (NodalDomains ψ)) (x y : ℝ) :
    ∃ p q : ℝ, p ∈ uIcc x y ∧ q ∈ uIcc x y ∧
      dist ((γ ⁻¹' nodalUnion ψ S).indicator (ψ ∘ γ) x)
        ((γ ⁻¹' nodalUnion ψ S).indicator (ψ ∘ γ) y) = dist (ψ (γ p)) (ψ (γ q)) := by
  classical
  by_cases hx : γ x ∈ nodalUnion ψ S
  · by_cases hy : γ y ∈ nodalUnion ψ S
    · exact ⟨x, y, left_mem_uIcc, right_mem_uIcc, by simp [hx, hy]⟩
    · have hz : ∃ z ∈ uIcc x y, ψ (γ z) = 0 := by
        by_contra! hfree
        exact hy ((mem_nodalUnion_endpoints_iff_of_zeroFree hψ hγ S hfree).mp hx)
      obtain ⟨z, hzmem, hzero⟩ := hz
      exact ⟨x, z, left_mem_uIcc, hzmem, by simp [hx, hy, hzero]⟩
  · by_cases hy : γ y ∈ nodalUnion ψ S
    · have hz : ∃ z ∈ uIcc x y, ψ (γ z) = 0 := by
        by_contra! hfree
        exact hx ((mem_nodalUnion_endpoints_iff_of_zeroFree hψ hγ S hfree).mpr hy)
      obtain ⟨z, hzmem, hzero⟩ := hz
      exact ⟨z, y, hzmem, right_mem_uIcc, by simp [hx, hy, hzero]⟩
    · exact ⟨x, x, left_mem_uIcc, left_mem_uIcc, by simp [hx, hy]⟩

/-- Zero extension over the selected actual nodal domains preserves absolute continuity
on every absolutely continuous slice. Each disjoint test segment can be shortened
to recover the masked endpoint difference as an unmasked endpoint difference. -/
theorem absolutelyContinuousOnInterval_nodalLineRestriction
    (hψ : Continuous ψ) (hγ : Continuous γ) (S : Set (NodalDomains ψ)) {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval (ψ ∘ γ) a b) :
    AbsolutelyContinuousOnInterval ((γ ⁻¹' nodalUnion ψ S).indicator (ψ ∘ γ)) a b := by
  classical
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_test⟩ := hf ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨n, I⟩ hI hlen
  choose p q hp hq heq using fun i : ℕ ↦
    nodalLine_segment_reduction hψ hγ S (I i).1 (I i).2
  let J (i : ℕ) : ℝ × ℝ := (p i, q i)
  have hsubset (i : ℕ) : uIcc (p i) (q i) ⊆ uIcc (I i).1 (I i).2 :=
    uIcc_subset_uIcc (hp i) (hq i)
  have hJ : (n, J) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
    refine ⟨fun i hi ↦ ?_, hI.2.mono (fun i ↦ uIoc_subset_uIoc_of_uIcc_subset_uIcc (hsubset i))⟩
    have hI_sub := uIcc_subset_uIcc (hI.1 i hi).1 (hI.1 i hi).2
    exact ⟨hI_sub (hp i), hI_sub (hq i)⟩
  have hlenJ : ∑ i ∈ Finset.range n, dist (J i).1 (J i).2 < δ :=
    (Finset.sum_le_sum fun i _ ↦ Real.dist_le_of_mem_uIcc (hp i) (hq i)).trans_lt hlen
  have hsum := hδ_test (n, J) hJ hlenJ
  change (∑ i ∈ Finset.range n, dist (ψ (γ (p i))) (ψ (γ (q i)))) < ε at hsum
  simpa only [heq] using hsum

private theorem derivative_eq_zero_on_accumulating_set {f : ℝ → ℝ} {Z : Set ℝ} {x d : ℝ}
    (hx : x ∈ Z) (hacc : 𝓝[Z \ {x}] x ≠ ⊥) (hf : HasDerivAt f d x)
    (hzero : ∀ y ∈ Z, f y = 0) : d = 0 := by
  let : NeBot (𝓝[Z \ {x}] x) := ⟨hacc⟩
  have hslope := hf.tendsto_slope.mono_left
    (nhdsWithin_mono x (show Z \ {x} ⊆ {x}ᶜ from fun _ hy ↦ hy.2))
  have hside : slope f x =ᶠ[𝓝[Z \ {x}] x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [slope, hzero x hx, hzero y hy.1]
  exact tendsto_nhds_unique hslope (tendsto_const_nhds.congr' hside.symm)

/-- A selected nodal restriction has the restricted a.e. derivative along each slice.
At an accumulating zero, differentiability forces the restricted derivative to vanish.
The isolated zeros are countable, hence Lebesgue null. -/
theorem ae_hasDerivAt_nodalLineRestriction
    (hψ : Continuous ψ) (hγ : Continuous γ) (S : Set (NodalDomains ψ)) {a b : ℝ} {g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval (ψ ∘ γ) a b)
    (hg : ∀ᵐ t : ℝ, t ∈ uIcc a b → HasDerivAt (ψ ∘ γ) (g t) t) :
    ∀ᵐ t : ℝ, t ∈ uIcc a b →
      HasDerivAt ((γ ⁻¹' nodalUnion ψ S).indicator (ψ ∘ γ))
        ((γ ⁻¹' nodalUnion ψ S).indicator g t) t := by
  let U := γ ⁻¹' nodalUnion ψ S
  let Z := {t : ℝ | ψ (γ t) = 0}
  let v := U.indicator (ψ ∘ γ)
  have hdiff : ∀ᵐ t : ℝ, t ∈ uIcc a b → DifferentiableAt ℝ v t :=
    (absolutelyContinuousOnInterval_nodalLineRestriction hψ hγ S hf).ae_differentiableAt
  have hisolated := (countable_ofPred_isolated_within (s := Z)).ae_notMem
    (volume : Measure ℝ)
  have hzero (t : ℝ) (ht : t ∈ Z) : v t = 0 := by
    classical
    by_cases hU : t ∈ U
    · exact (indicator_of_mem hU (ψ ∘ γ)).trans ht
    · exact indicator_of_notMem hU _
  filter_upwards [hg, hdiff, hisolated] with t ht' ht_diff ht_nonisolated ht
  change HasDerivAt v (U.indicator g t) t
  by_cases hU : t ∈ U
  · rw [indicator_of_mem hU]
    refine (ht' ht).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_nodalUnion hψ S).preimage hγ).mem_nhds hU] with y hy
    exact indicator_of_mem hy _
  · rw [indicator_of_notMem hU]
    by_cases hZ : t ∈ Z
    · have hacc : 𝓝[Z \ {t}] t ≠ ⊥ := fun h ↦ ht_nonisolated ⟨hZ, h⟩
      have heq := derivative_eq_zero_on_accumulating_set hZ hacc
        (ht_diff ht).hasDerivAt hzero
      simpa only [heq] using (ht_diff ht).hasDerivAt
    · let z : {x : X // ψ x ≠ 0} := ⟨γ t, hZ⟩
      have hz : γ t ∈ nodalUnion ψ Sᶜ :=
        (mem_nodalUnion z).mpr (fun hs ↦ hU ((mem_nodalUnion z).mpr hs))
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_nodalUnion hψ Sᶜ).preimage hγ).mem_nhds hz] with y hy
      obtain ⟨w, hw, hw_eq⟩ := hy
      apply indicator_of_notMem
      intro hUy
      have hwy : w.val ∈ nodalUnion ψ S := hw_eq ▸ hUy
      exact hw ((mem_nodalUnion w).mp hwy)

/-- The masked derivative identity holds a.e. on the whole line, by exhausting
the line with a countable sequence of bounded intervals. -/
theorem ae_hasDerivAt_nodalLineRestriction_univ
    (hψ : Continuous ψ) (hγ : Continuous γ) (S : Set (NodalDomains ψ)) {g : ℝ → ℝ}
    (hf : ∀ a b, AbsolutelyContinuousOnInterval (ψ ∘ γ) a b)
    (hg : ∀ᵐ t : ℝ, HasDerivAt (ψ ∘ γ) (g t) t) :
    ∀ᵐ t : ℝ,
      HasDerivAt ((γ ⁻¹' nodalUnion ψ S).indicator (ψ ∘ γ))
        ((γ ⁻¹' nodalUnion ψ S).indicator g t) t := by
  have hinterval (n : ℕ) : ∀ᵐ t : ℝ, t ∈ uIcc (-(n : ℝ)) (n : ℝ) →
      HasDerivAt ((γ ⁻¹' nodalUnion ψ S).indicator (ψ ∘ γ))
        ((γ ⁻¹' nodalUnion ψ S).indicator g t) t :=
    ae_hasDerivAt_nodalLineRestriction hψ hγ S (hf _ _) (hg.mono fun _ hx _ ↦ hx)
  filter_upwards [ae_all_iff.mpr hinterval] with t ht
  obtain ⟨n, hn⟩ := exists_nat_ge |t|
  apply ht n
  rw [uIcc_of_le (by simp)]
  exact abs_le.mp hn

end C187

end
