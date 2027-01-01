/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.EnergyCap
public import LeanPool.LiYau.Form.Lattice

/-! # Localizing the variational comparison with an upper test -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}
  {a b : F} {f g w B : X → ℝ} {x : X}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] [μ.IsOpenPosMeasure] {d : h.EnergyDominant}

theorem no_local_cap {K U : Set X} (p : h.Admissible d f)
    (e : ⇑(D.j a) =ᵐ[μ] g) (cg : Continuous g) (c : Continuous B)
    (l : ∀ b, D.energy a b = ∫ y, B y * D.j b y ∂μ)
    (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U)
    (i : x ∈ U) (j : g x < f x) (q : ∀ y ∈ U, g y < f y → y ∈ K)
    (r : ∀ᵐ y ∂μ, y ∈ U → g y < f y →
      1 + (f y - g y) ≤ h.localGamma d g y + 2 * (B y * (f y - g y))) : False := by
  classical
  let v := fun y => max 0 (f y - g y)
  let w := U.indicator v
  have a' : D.LocalDomain univ (fun y => f y - g y) := by
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using
      p.2.1.linear (LocalDomain.of_global e) 1 (-1)
  have d' : D.LocalDomain univ v := h.local_max (h.local_const _ 0) a'
  have b (y : X) (m : 0 < w y) : y ∈ U ∧ g y < f y ∧ w y = f y - g y := by
    by_cases t : y ∈ U
    · have z : g y < f y := by simpa [w,t,v] using m
      exact ⟨t,z,by simp [w,t,v,max_eq_right (sub_nonneg.mpr z.le)]⟩
    simp [w,t] at m
  have n (y) : 0 ≤ w y := by by_cases t : y ∈ U <;> simp [w,t,v]
  have z (y) (m : y ∈ Kᶜ) : w y = 0 :=
    (n y).eq_of_not_lt (fun l => m (q _ (b y l).1 (b y l).2.1)) |>.symm
  have u : D.LocalDomain univ w := by
    intro y _
    by_cases t : y ∈ U
    · obtain ⟨V,o',j',a',e'⟩ := d' y (mem_univ _)
      refine ⟨V ∩ U,o'.inter o,⟨j',t⟩,a',?_⟩
      filter_upwards [e'] with y L J
      exact (L J.1).trans (indicator_of_mem J.2 v).symm
    refine ⟨Kᶜ,k.isClosed.isOpen_compl,fun m => t (s m),0,?_⟩
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y H M
    exact H.trans (z y M).symm
  have t : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases m : y ∈ U
    · have C : Continuous v := continuous_const.max (p.1.sub cg)
      exact C.continuousAt.congr ((o.eventually_mem m).mono fun _ i =>
        (indicator_of_mem i v).symm)
    apply (continuousAt_const (y:=0)).congr
    exact (k.isClosed.isOpen_compl.eventually_mem (show y ∈ Kᶜ from fun h => m (s h))).mono
      (fun a l => (z a l).symm)
  have H := HasCompactSupport.of_support_subset_isCompact (f:=w) k
    (fun y m => Classical.byContradiction fun v => m (z y v))
  refine no_energy_cap p e c l u t H n (x:=x) (by simp [w,i,v,j]) ?_ ?_
  · intro y l
    rw [(b y l).2.2]; ring
  filter_upwards [r] with y R L
  rw [(b y L).2.2]
  exact R (b y L).1 (b y L).2.1

end
end LiYau.FormData.IsDirichlet
