/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartKernel

/-! # Pointwise Chapman–Kolmogorov and joint measurability for killed kernels -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] {h : D.IsDirichlet}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

variable {o : IsOpen U} {s t : ℝ} {u v : Lp ℝ 2 μ}
variable {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o)

theorem mem (ht : 0 < t) (x : X) : MemLp (R.kernel t x) 2 μ :=
  (Lp.memLp _).ae_eq (R.row_ae ht x)

theorem product (hs : 0 < s) (ht : 0 < t) (x y : X) :
    Integrable (fun z => R.kernel s x z * R.kernel t z y) μ := by
  simp_rw [R.symm t _ y]
  exact (R.mem hs x).integrable_mul (R.mem ht y)

theorem semigroup (hs : 0 < s) (ht : 0 < t) (x y : X) :
    R.kernel (s+t) x y = ∫ z, R.kernel s x z * R.kernel t z y ∂μ := by
  rw [R.split hs ht,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [R.row_ae hs x,R.row_ae ht y] with z hx hy
  change R.row t y z * R.row s x z = _
  rw [hx,hy,R.symm t z y,mul_comm]

theorem ck (hs : 0 < s) (ht : 0 < t) (x y : X) :
    ENNReal.ofReal (R.kernel (s+t) x y) =
      ∫⁻ z in U, ENNReal.ofReal (R.kernel s x z) * ENNReal.ofReal (R.kernel t z y) ∂μ := by
  rw [R.semigroup hs ht,ofReal_integral_eq_lintegral_ofReal (R.product hs ht x y)
    (ae_of_all _ fun z => mul_nonneg (R.nonneg _ _ _) (R.nonneg _ _ _)),
    ← lintegral_indicator o.measurableSet]
  apply lintegral_congr
  intro z
  by_cases i : z ∈ U
  · rw [indicator_of_mem i,ENNReal.ofReal_mul (R.nonneg _ _ _)]
  rw [indicator_of_notMem i,R.zero _ i,mul_zero,ENNReal.ofReal_zero]

theorem time_continuous (x y : X) : ContinuousOn (fun t => R.kernel t x y) (Ioi 0) := by
  intro t ht
  have i := half_pos (show 0 < t from ht)
  have c : Continuous (fun r => inner ℝ (R.row (t/2) x) (h.killed o (r-t/2-t/4) (R.row (t/4) y))) :=
    continuous_const.inner ((h.killed_continuous o _).comp (by fun_prop))
  apply ContinuousAt.continuousWithinAt
  apply c.continuousAt.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show t/2+t/4 < t by linarith)] with r hr
  have j : 0 < r-t/2-t/4 := by linarith
  rw [R.evolves _ (by linarith) _ j,show t/4+(r-t/2-t/4) = r-t/2 by ring,
    ← R.split i (by linarith),add_sub_cancel]

theorem joint : Measurable (fun q : ℝ × X × X => R.kernel q.1 q.2.1 q.2.2) := by
  let A : Set (ℝ × X × X) := Ioi 0 ×ˢ univ
  have i : MeasurableSet A := measurableSet_Ioi.prod MeasurableSet.univ
  have j := measurable_uncurry_of_continuous_of_measurable
    (u := fun t : Ioi (0:ℝ) => Function.uncurry (R.kernel t.val))
    (fun z => continuousOn_iff_continuous_domRestrict.mp (R.time_continuous z.1 z.2))
    (fun t => R.spatial t.val)
  apply measurable_of_restrict_of_restrict_compl i
  · exact j.comp ((measurable_subtype_coe.fst.subtype_mk (h := fun x : A => x.property.1)).prodMk
      measurable_subtype_coe.snd)
  convert (measurable_const (a := (0:ℝ))) using 1
  funext x
  exact ite_eq_right (fun k => x.property ⟨k,mem_univ _⟩)

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData
