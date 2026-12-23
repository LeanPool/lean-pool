/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth tests in the zero-trace space
-/

public section

namespace PLaplace

section

open MeasureTheory
open scoped ContDiff ENNReal
open Filter Topology Metric Set

/-- The classes of `C^∞_c(Ω)` tests: the generating set of `zeroTraceSubspace Ω r`. -/
@[expose] def smoothSobolevTests {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) [Fact
    (1 ≤ r)] :
    Set (SobolevSpace Ω r) :=
  {w | ∃ φ : (Fin n → ℝ) → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
    w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)}

/-- The generating set of `zeroTraceSubspace` contains its span. -/
theorem span_smoothSobolevTests_subset {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] :
    (Submodule.span ℝ (smoothSobolevTests Ω r) : Set (SobolevSpace Ω r)) ⊆ smoothSobolevTests Ω
        r := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_, ?_⟩
    · rw [sobolev_value_zero]
      exact Lp.coeFn_zero _ _ _
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (Fin n → ℝ)))] with x hx
      rw [sobolev_grad_zero, hx]
      funext i
      simp
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, hc, hs, hv, hg⟩ := hx
    obtain ⟨ψ, hψ, hc', hs', hv', hg'⟩ := hy
    refine ⟨fun z => φ z + ψ z, hφ.add hψ, hc.add hc',
      (tsupport_add φ ψ).trans (union_subset hs hs'), ?_, ?_⟩
    · rw [sobolev_value_add]
      filter_upwards [Lp.coeFn_add x.value y.value, hv, hv'] with z h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
    · rw [sobolev_grad_add]
      filter_upwards [Lp.coeFn_add x.grad y.grad, hg, hg'] with z h1 h2 h3
      rw [h1, Pi.add_apply, WithLp.ofLp_add, h2, h3,
        show (fun z => φ z + ψ z) = φ + ψ from rfl,
        fderiv_add (hφ.differentiable (by simp) z) (hψ.differentiable (by simp) z)]
      rfl
  | smul c x _ hx =>
    obtain ⟨φ, hφ, hc, hs, hv, hg⟩ := hx
    refine ⟨fun z => c * φ z, contDiff_const.mul hφ, hc.mul_left,
      tsupport_mul_subset_right.trans hs, ?_, ?_⟩
    · rw [sobolev_value_smul]
      filter_upwards [Lp.coeFn_smul c x.value, hv] with z h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    · rw [sobolev_grad_smul]
      filter_upwards [Lp.coeFn_smul c x.grad, hg] with z h1 h2
      rw [h1, Pi.smul_apply, WithLp.ofLp_smul, h2,
        fderiv_const_mul (hφ.differentiable (by simp) z)]
      rfl

/-- The zero-trace space is the closed span of smooth compactly supported tests. -/
theorem zeroTraceSubspace_eq_closure_span_tests {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (r : ℝ) [Fact (1 ≤ r)] :
    zeroTraceSubspace Ω r = (Submodule.span ℝ (smoothSobolevTests Ω r)).topologicalClosure :=
  rfl

/-- The class of a test `φ ∈ C^∞_c(Ω)` is an element of `W^{1,r}_0(Ω)` with value `φ` and gradient
`∇φ`; its weak-gradient identity is integration by parts on `ℝⁿ`. -/
theorem exists_zeroTrace_of_smooth_compactSupport {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n →
    ℝ)) (r : ℝ) [Fact (1 ≤ r)]
    (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ v : SobolevSpace Ω r, v ∈ zeroTraceSubspace Ω r ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  obtain ⟨v, hv, hg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := r) hφ hc
  exact ⟨v, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨φ, hφ, hc, hs, hv, hg⟩), hv, hg⟩

/-- A smooth cutoff: `0 ≤ χ ≤ 1`, compact support in `G`, `χ = 1` on an open neighbourhood of
`K`. -/
theorem exists_smooth_cutoff_eq_one {n : ℕ} {G K : Set (Fin n → ℝ)} (hG : IsOpen G) (hK :
    IsCompact K)
    (hKG : K ⊆ G) :
    ∃ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ G ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ G ∧ ∀ x ∈ U, χ x = 1 := by
  obtain ⟨δ, hδ, hδG⟩ := hK.exists_thickening_subset_open hG hKG
  have h4 : 0 < δ / 4 := by positivity
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ / 2) (E := K)) (isClosed_cthickening (δ := δ / 4) (E := K))
    (cthickening_subset_thickening' (half_pos hδ) (by linarith) K)
  have hts : tsupport χ ⊆ cthickening (δ / 2) K := by
    rw [tsupport, hχs]
    exact closure_thickening_subset_cthickening _ _
  have htG : cthickening (δ / 2) K ⊆ G :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hδG
  refine ⟨χ, hχ, hK.cthickening.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans htG,
    fun x => hχr (Set.mem_range_self x), thickening (δ / 4) K, isOpen_thickening,
    self_subset_thickening h4 K, ?_, fun x hx => (hχ1 x).1 (thickening_subset_cthickening _ _ hx)⟩
  exact (thickening_subset_cthickening _ _).trans
    ((cthickening_mono (by linarith) K).trans htG)

end

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Every element of the span of the smooth generators is the class of one smooth test. -/
theorem exists_smooth_of_mem_span_tests {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {w : SobolevSpace Ω p}
    (hw : w ∈ Submodule.span ℝ {w : SobolevSpace Ω p | ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1)}) :
    ∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1) :=
  span_smoothSobolevTests_subset hw

end

end PLaplace

end
