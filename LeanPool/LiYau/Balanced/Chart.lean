/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Neighborhood
public import LeanPool.LiYau.Balanced.Square
public import LeanPool.LiYau.Balanced.Reflection

/-! # Building a midpoint cost and taking square roots in a local chart -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau
noncomputable section
namespace Balanced
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]

open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {P : E → X} {Q : X → E}

theorem chart (p : P 0 = 1) (q : Q 1 = 0)
    (a : ContinuousAt P 0) (b : ∀ᶠ x in 𝓝 (1 : X), ContinuousAt Q x ∧ P (Q x) = x)
    (j : ∀ᶠ v in 𝓝 (0 : E), Q (P v) = v)
    (c : ContDiffAt ℝ ∞ (fun w : E × E × E => Q (P w.2.1 * (P w.1)⁻¹ * P w.2.2)) 0) :
    LocalCost X ∧ ∀ U ∈ 𝓝 (1:X), (fun z => z*z) '' U ∈ 𝓝 (1:X) := by
  let M := fun w : E × E × E => Q (P w.2.1 * (P w.1)⁻¹ * P w.2.2)
  have u : Tendsto Q (𝓝 1) (𝓝 0) := q ▸ b.self_of_nhds.1.tendsto
  have g : Tendsto P (𝓝 0) (𝓝 1) := p ▸ a.tendsto
  constructor
  · have s := reflection M c (by
      filter_upwards [continuousAt_snd.tendsto.eventually j] with ⟨x,y⟩ h
      simpa [M,mul_assoc] using h)
    refine ⟨fun x => ‖Q x‖^2,by simp [q],?_,?_⟩
    · filter_upwards [b] with x hx
      refine ⟨hx.1.norm.pow 2,fun e => sq_pos_of_pos (norm_pos_iff.mpr ?_)⟩
      intro i
      exact e (hx.2.symm.trans ((congrArg P i).trans p))
    have y : Tendsto (fun w : X × X => w.2 * w.1⁻¹ * w.2) (𝓝 (1,1)) (𝓝 1) := by
      simpa using (show ContinuousAt (fun w : X × X => w.2*w.1⁻¹*w.2) (1,1) by fun_prop).tendsto
    have r := (continuousAt_fst (p:=((1:X),(1:X)))).tendsto
    have t := (continuousAt_snd (p:=((1:X),(1:X)))).tendsto
    have l := (u.comp t).prodMk_nhds ((u.comp r).prodMk_nhds (u.comp y))
    filter_upwards [r.eventually b,t.eventually b,y.eventually b,l.eventually s]
      with ⟨x,z⟩ i₁ i₂ i₃ h e
    change M (Q z,Q x,Q (z*x⁻¹*z)) = Q z → Q x ≠ Q z → _ at h
    apply h
    · have h₁ : P (Q x) = x := i₁.2
      have h₂ : P (Q z) = z := i₂.2
      have h₃ : P (Q (z*x⁻¹*z)) = z*x⁻¹*z := i₃.2
      unfold M
      simp only [h₁,h₂,h₃]
      congr 1
      group
    · exact fun a => e (i₁.2.symm.trans ((congrArg P a).trans i₂.2))
  · let D := fun v : E × E => M (0,v)
    have d : ContDiffAt ℝ ∞ D 0 := c.comp (f:=fun v => (0,v)) _
      (contDiffAt_const.prodMk contDiffAt_id)
    have e := square D d (by filter_upwards [j] with x h; simp [D,M,p,h])
    intro U hU
    have G : Tendsto (fun x => P x*P x) (𝓝 0) (𝓝 1) := by simpa using g.mul g
    have z : (fun x => D (x,x)) '' (P ⁻¹' U ∩ (fun x => P x*P x) ⁻¹' {w | P (Q w) = w}) ∈ 𝓝 0 := by
      rw [← e]
      exact image_mem_map (inter_mem (g hU) (G (b.mono fun _ h => h.2)))
    filter_upwards [u z,b] with y hy i
    obtain ⟨x,k,h⟩ := hy
    have m : Q (P x*P x) = Q y := by simpa [D,M,p] using h
    exact ⟨P x,k.1,k.2.symm.trans ((congrArg P m).trans i.2)⟩

end Balanced
end
end LiYau
