/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Rapid

/-! # Smooth families evaluated at arbitrary scale-dependent parameters -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → E → F} {g : ℝ → E → G}

/-- Dependence on the frequency is arbitrary through a compact set of parameters.
The parameter space can change under sums and compositions. -/
def Family (f : ℝ → E → F) : Prop :=
  ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (L : Set P) (a : ℝ → P) (h : P × E → F),
    IsCompact L ∧ (∀ r, a r ∈ L) ∧ ContDiff ℝ ∞ h ∧ ∀ r x, f r x = h (a r,x)

theorem Family.const {h : E → F} (c : ContDiff ℝ ∞ h) : Family (fun _ => h) :=
  ⟨ℝ,inferInstance,inferInstance,{0},fun _ => 0,h ∘ Prod.snd,isCompact_singleton,
    fun _ => mem_singleton _,c.comp contDiff_snd,fun _ _ => rfl⟩

theorem Family.smooth (c : Family f) (r : ℝ) : ContDiff ℝ ∞ (f r) := by
  obtain ⟨P,_,_,L,a,h,k,l,b,e⟩ := c
  rw [funext (e r)]
  exact b.comp (f:=fun x : E => (a r,x)) (by fun_prop)

theorem Family.bound (c : Family f) (K : TopologicalSpace.Compacts E) :
    ∃ B : ℝ, ∀ r x, x ∈ K → ‖f r x‖ ≤ B := by
  obtain ⟨P,_,_,L,a,h,k,l,b,e⟩ := c
  obtain ⟨B,m⟩ := (k.prod K.isCompact).exists_bound_of_continuousOn b.continuous.continuousOn
  exact ⟨B,fun r x i => by rw [e];exact m (a r,x) ⟨l r,i⟩⟩

theorem Family.pair (c : Family f) (d : Family g) :
    Family (fun r x => (f r x,g r x)) := by
  obtain ⟨P,_,_,L,a,h,k,l,b,e⟩ := c
  obtain ⟨Q,_,_,M,y,u,v,j,p,t⟩ := d
  exact ⟨P × Q,inferInstance,inferInstance,L ×ˢ M,fun r => (a r,y r),
    fun z => (h (z.1.1,z.2),u (z.1.2,z.2)),k.prod v,fun r => ⟨l r,j r⟩,
    by fun_prop,fun r x => by simp only [e,t]⟩

theorem Family.post (c : Family f) {u : F → G} (d : ContDiff ℝ ∞ u) :
    Family (fun r x => u (f r x)) := by
  obtain ⟨P,_,_,L,a,h,k,l,b,e⟩ := c
  exact ⟨P,_,_,L,a,u ∘ h,k,l,d.comp b,fun r x => by simp only [e,Function.comp_apply]⟩

theorem Family.pre (c : Family f) {u : G → E} (d : ContDiff ℝ ∞ u) :
    Family (fun r x => f r (u x)) := by
  obtain ⟨P,_,_,L,a,h,k,l,b,e⟩ := c
  exact ⟨P,_,_,L,a,fun z => h (z.1,u z.2),k,l,by fun_prop,fun r x => e r _⟩

theorem Family.deriv (c : Family f) :
    Family (fun r x => fderiv ℝ (f r) x) := by
  obtain ⟨P,_,_,L,a,h,k,l,b,e⟩ := c
  let J := ContinuousLinearMap.inr ℝ P E
  refine ⟨P,_,_,L,a,fun z => (fderiv ℝ h z).comp J,k,l,
    (b.fderiv_right (by simp)).clm_comp contDiff_const,fun r x => ?_⟩
  dsimp only
  rw [funext (e r)]
  exact ((b.differentiable (by simp) _).hasFDerivAt.comp (f:=fun x => (a r,x)) x
    ((hasFDerivAt_const (𝕜:=ℝ) (a r) x).prodMk (hasFDerivAt_id _))).fderiv

end
end LiYau.Varying
