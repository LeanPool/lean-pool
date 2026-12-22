/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutRow
public import LeanPool.LiYau.Form.Orbit

/-! # Local uniqueness of representatives of the generator -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  {f g u v : X → ℝ}

omit [MetricSpace X] in
theorem Laplacian.sub (l : D.Laplacian f g) (k : D.Laplacian u v) :
    D.Laplacian (f-u) (g-v) := by
  obtain ⟨a,z,h,e,t⟩ := l
  obtain ⟨b,w,j,r,s⟩ := k
  refine ⟨a-b,z-w,?_,(Lp.coeFn_sub _ _).trans (e.sub r),?_⟩
  · rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (h.sub j)
  · rw [map_sub,neg_sub']
    exact IsDirichlet.operator_sub t s

variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

include h in
theorem IsDirichlet.laplacian_eqOn {U : Set X} (o : IsOpen U) (l : D.Laplacian f g)
    (k : D.Laplacian u v) (e : EqOn f u U) : g =ᵐ[μ.restrict U] v := by
  have b := h.laplacian_local (l.sub k) o (c:=0) fun x hx => sub_eq_zero.mpr (e hx)
  exact b.mono fun _ hx => sub_eq_zero.mp hx

omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] in
theorem IsDirichlet.Kernel.laplacian_deriv {p : ℝ → X → X → ℝ} (K : h.Kernel p)
    {t : ℝ} (ht : 0 < t) (x : X) :
    D.Laplacian (p t x) (fun y => deriv (fun s => p s x y) t) := by
  obtain ⟨a,v,e,r,q⟩ := K.row_laplacian h ht x
  exact ⟨a,v,e,r.trans (by simpa only [iteratedDeriv_one] using K.point_version 1 ht x),q⟩

end
end LiYau.FormData
