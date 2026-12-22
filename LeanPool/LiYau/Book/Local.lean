/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import LeanPool.LiYau.Book.Parts

/-! # Uniqueness of the weak gradient and strong locality -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
variable {φ : Flat d → ℝ}

theorem detect {F : Flat d → Flat d} {U : Set (Flat d)} (o : IsOpen U)
    (m : MemLp F 2 (half d))
    (h : ∀ (v : Flat d) (φ : Flat d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ u, φ u * inner ℝ (F u) v ∂half d) = 0) :
    ∀ᵐ u ∂half d, u ∈ U → F u = 0 := by
  have e (v : Flat d) : ∀ᵐ u ∂half d, u ∈ U → inner ℝ (F u) v = 0 :=
    o.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((m.inner_const (𝕜 := ℝ) v).locallyIntegrable (by norm_num)).locallyIntegrableOn U) (h v)
  filter_upwards [ae_all_iff.mpr (fun n => e (TopologicalSpace.denseSeq (Flat d) n))] with u hu a
  apply ext_inner_right ℝ
  intro v
  refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) (TopologicalSpace.denseRange_denseSeq _ v)
  rintro _ ⟨n,rfl⟩
  exact (hu n a).trans (inner_zero_left _).symm

theorem zero_on (a : Space N d) {U : Set (Point N d)} (o : IsOpen U) (r : ℝ)
    (e : ∀ᵐ x ∂μ N d, x ∈ U → (form N d).j a x = r) :
    ∀ᵐ x ∂μ N d, x ∈ U → slopeL N d a x = 0 := by
  refine pages_ae.mpr fun i => ?_
  have h : ∀ᵐ u ∂half d, u ∈ upper d ∩ (fold i) ⁻¹' U → slopeL N d a (fold i u) = 0 := by
    refine detect ((upper_open d).inter (o.preimage (fold_cont i))) (pull_mem i _) ?_
    intro v φ c k s
    have j := s.trans inter_subset_left
    rw [weak_parts a i c k j v]
    refine Eq.trans ?_ ((lip_parts (LipschitzWith.const r) c k j v).symm.trans ?_)
    · apply integral_congr_ae
      filter_upwards [pages_ae.mp e i] with u hu
      by_cases t : u ∈ tsupport φ
      · rw [hu (s t).2]
      simp [fderiv_of_notMem_tsupport ℝ t]
    simp [gradient_fun_const]
  filter_upwards [h,ae_restrict_mem (upper_open d).measurableSet] with u hu hv a
  exact hu ⟨hv,a⟩


theorem injective (N d : ℕ) : Function.Injective (form N d).j := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a e
  have q := zero_on a isOpen_univ 0 (by
    rw [e]
    filter_upwards [Lp.coeFn_zero ℝ 2 (μ N d)] with x hx _
    exact hx)
  have z : slopeL N d a = 0 := by
    apply Lp.ext
    filter_upwards [q,Lp.coeFn_zero (Flat d) 2 (μ N d)] with x hx hy
    exact (hx trivial).trans hy.symm
  have b := graph_norm a
  rw [energy_self,z,e,norm_zero,norm_zero] at b
  exact norm_eq_zero.mp (by nlinarith)

theorem local_energy {U : Set (Point N d)} (o : IsOpen U) {a b : Space N d}
    (t : (form N d).Test U b) (r : ℝ) (e : ∀ᵐ x ∂μ N d, x ∈ U → (form N d).j a x = r) :
    (form N d).energy a b = 0 := by
  obtain ⟨K,k,s,y⟩ := t
  rw [pairing,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [zero_on a o r e,zero_on b k.isClosed.isOpen_compl 0 y] with x hx hy
  by_cases j : x ∈ K
  · rw [hx (s j),inner_zero_left];rfl
  rw [hy j,inner_zero_right];rfl

end
end LiYau.Book
