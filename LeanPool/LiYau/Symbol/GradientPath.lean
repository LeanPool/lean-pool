/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Path

/-! # Distance-Lipschitz functions satisfy the test inequality -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable {y : X} {γ : ℝ → X} {σ : ℝ → ℝ} {a b u w t r : ℝ}

theorem dual_estimate (x : X) (ξ η : TangentSpace I x →L[ℝ] ℝ)
    (j : ξ (A.map x ξ) ≤ 1) : 2 * |ξ (A.map x η)| ≤ 1 + η (A.map x η) := by
  have b := A.nonneg x (ξ+η)
  have c := A.nonneg x (ξ-η)
  simp only [map_add,map_sub,add_apply,sub_apply,A.symm x η ξ] at b c
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul,abs_le]
  constructor <;> linarith

variable {A}
theorem short_gradient (c : CMDiff ∞ g)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), Velocity (fun _ : Unit => A.grad c) γ t (fun _ => -1))
    (p : 1 + A.pair g g (γ 0) < 2*a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), A.ACPath (fun t => γ (r*t)) (fun _ => r*a) 0 1 := by
  have v := VectorForm.short_path h (by simp)
  have j : ∀ᶠ t in 𝓝 (0:ℝ), 1 + A.pair g g (γ t) < 2*a :=
    (HasMFDerivAt.continuousAt h.self_of_nhds).eventually
      ((continuous_const.add (A.pair_continuous c c)).continuousAt.eventually (gt_mem_nhds p))
  obtain ⟨δ,q,l⟩ := Metric.mem_nhds_iff.mp (h.and j)
  filter_upwards [v,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds q)]
    with r b pr i
  refine ⟨b.ordered,b.continuous,b.ac,intervalIntegrable_const,Eventually.of_forall ?_⟩
  intro t m
  have n : dist (r*t) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (le_of_lt pr) m.1)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (le_of_lt pr) m.2) i
  have H : Velocity (fun _ : Unit => A.grad c) γ (r*t) (fun _ => -1) := (l n).1
  have J : 1 + A.pair g g (γ (r*t)) < 2*a := (l n).2
  let Z := ∑ _ : Unit, (-1:ℝ) • (A.grad c).val (γ (r*t))
  refine ⟨r • Z,?_,?_⟩
  · have d : HasDerivAt (fun s => r*s) r t := by simpa using (hasDerivAt_id' t).const_mul r
    apply (HasMFDerivAt.comp t H d.hasFDerivAt.hasMFDerivAt).congr_mfderiv
    ext
    change ((1:ℝ)*r) • Z = (1:ℝ) • r • Z
    rw [one_mul,one_smul]
  intro ξ m
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos pr]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt pr)
  have direction : Z = -(A.grad c).val (γ (r * t)) := by simp [Z]
  rw [direction, map_neg, abs_neg]
  have e := A.dual_estimate _ ξ (mvfderiv I g _) m
  change 1 + mvfderiv I g _ (A.map _ (mvfderiv I g _)) < _ at J
  change |ξ (A.map _ (mvfderiv I g _))| ≤ _
  linarith only [e.trans_lt J]

theorem SubunitDistance.contact [I.Boundaryless] [FiniteDimensional ℝ E]
    (h : A.SubunitDistance) (l : LipschitzWith 1 f) : A.Contact f := by
  intro x g c q
  by_contra! R
  obtain ⟨a,p,b⟩ := exists_between (show (1+A.pair g g x)/2 < A.pair g g x by linarith)
  obtain ⟨γ,rfl,e⟩ := curve (fun _ : Unit => A.grad c) (fun _ => -1) x
  have D : HasDerivAt (g ∘ γ) (-A.pair g g (γ 0)) 0 := by
    simpa [VectorForm.horizontal,grad,pair] using Velocity.apply e.self_of_nhds c
  apply b.not_ge
  apply neg_le_neg_iff.mp
  apply ge_of_tendsto D.tendsto_slope_zero_right
  have d : ∀ᶠ t in 𝓝 (0:ℝ), (f-g) (γ t) ≤ (f-g) (γ 0) :=
    (HasMFDerivAt.continuousAt e.self_of_nhds).eventually q
  filter_upwards [short_gradient c e (a:=a) (by linarith),self_mem_nhdsWithin,
    d.filter_mono nhdsWithin_le_nhds] with t ht k j
  have i : dist (γ 0) (γ t) ≤ t*a := (h _ _).1
    ⟨_,_,ht,by simp,by simp,by simp⟩
  have z := l.dist_le_mul (γ 0) (γ t)
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at z
  rw [smul_eq_mul,zero_add,le_inv_mul_iff₀ (show 0 < t from k)]
  simp only [Pi.sub_apply,Function.comp_apply] at j ⊢
  linarith [(le_abs_self _).trans (z.trans i)]

end DiffusionSymbol
end
end LiYau
