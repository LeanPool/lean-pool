/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Caloric

/-! # The auxiliary solution is caloric on every subcylinder -/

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
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
variable {D T : Set (ℝ × X)} {m : ℝ}

theorem horizontal_linear (v : Field I X) (c : CMDiffAt ∞ f x) (d : CMDiffAt ∞ g x) (m : ℝ) :
    horizontal v (fun y => f y + m*g y) x = horizontal v f x + m * horizontal v g x := by
  change horizontal v (f + (fun _ => m)*g) x = _
  unfold horizontal
  rw [mvfderiv_add (c.mdifferentiableAt (by simp))
    (((contMDiffAt_const (c:=m)).mul d).mdifferentiableAt (by simp)),
    mvfderiv_mul mdifferentiableAt_const (d.mdifferentiableAt (by simp))]
  simp [mvfderiv_const]

omit [IsManifold I ∞ X] in
theorem Joint.linear (h : Joint I u t x) (j : Joint I w t x) (m : ℝ) :
    Joint I (fun s y => u s y + m*w s y) t x :=
  (h.and j).mono fun _ hz => hz.1.add (contMDiffAt_const.mul hz.2)

theorem laplace_linear (h : Joint I u t x) (j : Joint I w t x)
    (V : ι → Field I X) (A : ι → X → ℝ) (m : ℝ) :
    laplace V A (fun y => u t y + m*w t y) x =
      laplace V A (u t) x + m * laplace V A (w t) x := by
  simp only [laplace,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : horizontal (V i) (fun y => u t y + m*w t y) =ᶠ[𝓝 x]
      fun y => diff (V i) u t y + m * diff (V i) w t y := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto x).eventually
      (h.and j)] with y hy
    exact horizontal_linear _ (hy.1.comp _ (contMDiffAt_const.prodMk contMDiffAt_id))
      (hy.2.comp _ (contMDiffAt_const.prodMk contMDiffAt_id)) _
  rw [horizontal_congr _ e,horizontal_linear _ (h.diff _).space (j.diff _).space,
    horizontal_linear _ h.space j.space]
  unfold diff
  ring

theorem Caloric.linear (h : Caloric V A u D) (j : Caloric V A w D) (m : ℝ) :
    Caloric V A (fun s y => u s y + m*w s y) D := by
  intro q i
  filter_upwards [((h q i).and (j q i)).eventually_nhds] with ⟨s,y⟩ hs
  have a : Joint I u s y := hs.mono fun _ hz => hz.1.1
  have b : Joint I w s y := hs.mono fun _ hz => hz.2.1
  refine ⟨(a.linear b m).self_of_nhds,?_⟩
  have l := (a.time.add ((b.time).const_mul m)).deriv
  rw [hs.self_of_nhds.1.2,hs.self_of_nhds.2.2,← laplace_linear a b] at l
  exact l

theorem Caloric.auxiliary [I.Boundaryless] (h : Caloric V A u D) (m : ℝ) :
    Caloric V A (fun s y => dt u s y + m*u s y) D :=
  h.time.linear h m

end VectorForm
end
end LiYau
