/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Subunit
public import LeanPool.LiYau.Vector.ContactLip
public import LeanPool.LiYau.Vector.Cost

/-! # Short constant controls parametrized on the unit interval -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}
open LiYau.Envelope
variable {K T : Set X} {L : ι → ℝ} {γ : ℝ → X} {u w : ℝ}
variable {σ : ℝ → ℝ} {a b : ℝ}

variable {α : ι → ℝ}


theorem smooth_along {U : Set ℝ} (o : IsOpen U) (h : ∀ t ∈ U, Velocity V γ t α)
    (c : CMDiff ∞ φ) : ContDiffOn ℝ 1 (φ ∘ γ) U := by
  let v := combine V (fun i _ => α i) (fun _ => contMDiff_const)
  have d (t) (ht : t ∈ U) : HasDerivAt (φ ∘ γ) (push φ v (γ t)) t := by
    change HasDerivAt (φ ∘ γ) (mvfderiv I φ (γ t) (∑ i, α i • (V i).val (γ t))) t
    exact hasDerivAt_comp_of_hasMFDerivAt (h t ht) ((c (γ t)).mdifferentiableAt (by simp))
  have b : ContinuousOn (push φ v ∘ γ) U :=
    (push_smooth c v).continuous.comp_continuousOn fun t ht =>
      (HasMFDerivAt.continuousAt (h t ht)).continuousWithinAt
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n:=0) o).mpr
    ⟨fun s i => (d s i).differentiableAt.differentiableWithinAt,by simp,
      contDiffOn_zero.mpr (b.congr fun s i => (d s i).deriv)⟩

theorem Velocity.rescale {t : ℝ} (h : Velocity V γ (r * t) α) (j : (∑ i, α i ^ 2) ≤ 1)
    (p : 0 ≤ r) : HasSpeed V (fun u => γ (r*u)) t r := by
  have b : HasDerivAt (fun s => r*s) r t := by simpa using (hasDerivAt_id' t).const_mul r
  refine ⟨_,?_,SpeedLE.control V (γ (r*t)) j p⟩
  apply (HasMFDerivAt.comp t h b.hasFDerivAt.hasMFDerivAt).congr_mfderiv
  ext
  change ((1:ℝ)*r) • (∑ i, α i • (V i).val (γ (r*t))) =
    (1:ℝ) • r • (∑ i, α i • (V i).val (γ (r*t)))
  rw [one_mul,one_smul]

theorem short_path (h : ∀ᶠ t in 𝓝 0, Velocity V γ t α) (j : (∑ i, α i ^ 2) ≤ 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ACPath V (fun t => γ (r*t)) (fun _ => r) 0 1 := by
  obtain ⟨δ,p,l⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with r hr hδ
  have m : MapsTo (fun t => r*t) (Icc (0:ℝ) 1) (ball 0 δ) := by
    intro t ht
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (le_of_lt hr) ht.1)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (le_of_lt hr) ht.2) hδ
  refine ⟨zero_le_one,?_,?_,intervalIntegrable_const,
    Eventually.of_forall fun t ht => Velocity.rescale (l (m ht)) j (le_of_lt hr)⟩
  · have c : ContinuousOn γ (ball 0 δ) :=
      fun t ht => (HasMFDerivAt.continuousAt (l ht)).continuousWithinAt
    exact c.comp (continuous_const.mul continuous_id).continuousOn m
  intro n φ c
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le zero_le_one]
  exact (smooth_along isOpen_ball (fun _ ht => l ht) c).comp
    (contDiff_const.mul contDiff_id).contDiffOn m

end VectorForm
end
end LiYau
