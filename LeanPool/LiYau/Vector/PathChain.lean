/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Reachable
public import LeanPool.LiYau.Vector.Center

/-! # A space-time chain rule for horizontal curves -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  {t s R r b δ M α C : ℝ} {u w : ℝ → X → ℝ} {x y z : X} {D : Set (ℝ × X)}
  {γ : ℝ → X} {a : ι → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)

omit [Fintype ι] [IsManifold I ∞ X] in
theorem diagonal_derivative {F : ℝ × ℝ → ℝ} (c : DifferentiableAt ℝ F (t, t))
    (p : HasDerivAt (fun s => F (s, t)) α t) (q : HasDerivAt (fun s => F (t, s)) b t) :
    HasDerivAt (fun s => F (s,s)) (α+b) t := by
  have d := hasDerivAt_id' t
  have e := hasDerivAt_const t t
  have j := c.hasFDerivAt
  have a := (j.comp_hasDerivAt_of_eq t (d.prodMk e) rfl).unique p
  have b := (j.comp_hasDerivAt_of_eq t (e.prodMk d) rfl).unique q
  have g := j.comp_hasDerivAt_of_eq t (d.prodMk d) rfl
  rw [← a,← b,← map_add,Prod.mk_add_mk,add_zero,zero_add]
  exact g

theorem Velocity.apply_at {f : X → ℝ} (h : Velocity V γ t a) (c : ContMDiffAt I S ∞ f (γ t)) :
    HasDerivAt (f ∘ γ) (∑ i, a i * horizontal (V i) f (γ t)) t := by
  have derivative := hasDerivAt_comp_of_hasMFDerivAt h (c.mdifferentiableAt (by simp))
  simpa only [horizontal, map_sum, map_smul, smul_eq_mul] using derivative


theorem Velocity.diagonal (h : Velocity V γ t a) (c : Joint I u (s + α * t) (γ t)) :
    HasDerivAt (fun r => u (s+α*r) (γ r))
      (dt u (s+α*t) (γ t) * α + ∑ i, a i * horizontal (V i) (u (s+α*t)) (γ t)) t := by
  let F : ℝ × ℝ → ℝ := fun z => u (s+α*z.1) (γ z.2)
  have f : HasDerivAt (fun r => s+α*r) α t := by
    simpa using ((hasDerivAt_id' t).const_mul α).const_add s
  have i : MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) P
      (fun z => (s+α*z.1,γ z.2)) (t,t) :=
    (f.differentiableAt.mdifferentiableAt.comp (t, t) (f := Prod.fst)
      (g := fun r => s + α * r) differentiableAt_fst.mdifferentiableAt).prodMk
      (h.mdifferentiableAt.comp (t,t) differentiableAt_snd.mdifferentiableAt)
  have d : DifferentiableAt ℝ F (t,t) :=
    ((c.self_of_nhds.mdifferentiableAt (by simp)).comp (t,t) (g:=u.uncurry) i).differentiableAt
  exact diagonal_derivative d (c.time.comp t (h:=fun r => s+α*r) f) (h.apply_at c.space)

end
end LiYau.VectorForm
