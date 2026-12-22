/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Haar.ChartCompare
public import LeanPool.LiYau.Haar.ChartSets

/-! # Haar volume of inverse coordinate patches is comparable to additive Haar volume -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff Pointwise
namespace LiYau
noncomputable section
namespace HaarChart
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless]
  [FiniteDimensional ℝ E]
variable [IsTopologicalGroup X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure X) [μ.IsHaarMeasure]
  (ν : Measure E) [ν.IsAddHaarMeasure]

theorem bounds (I : ModelWithCorners ℝ E H) [LieGroup I ∞ X] [I.Boundaryless] :
    let e := extChartAt I (1:X)
    ∃ N ∈ 𝓝 (e 1), ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ S ⊆ N, IsCompact S → a * ν.real S ≤ μ.real (e.symm '' S)⁻¹ ∧
        μ.real (e.symm '' S)⁻¹ ≤ b * ν.real S := by
  intro e
  obtain ⟨U,u,W,w,r,h⟩ := shift_near (I:=I) (X:=X)
  obtain ⟨B,C,D,N,kB,nB,lB,kC,nC,lC,kD,nD,lD,n,s,p,q⟩ := sets (I:=I) u w
  have z : ContinuousOn e.symm B :=
    (contMDiffOn_extChartAt_symm (n:=∞) _).continuousOn.mono (lB.trans r)
  have iB : 0 < ν.real B := ENNReal.toReal_pos (ν.measure_pos_of_mem_nhds nB).ne'
    kB.measure_lt_top.ne
  have iC : 0 < μ.real C := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds nC).ne'
    kC.measure_lt_top.ne
  have iD : 0 < μ.real D := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds nD).ne'
    kD.measure_lt_top.ne
  refine ⟨N,n,(1/2)*μ.real D/ν.real B,2*μ.real C/ν.real B,by positivity,by positivity,?_⟩
  intro S j kS
  have m := j.trans (s.trans (lB.trans r))
  have Q (x : X) (hx : x ∈ C) :
      B ∩ e.symm ⁻¹' ((x * ·) '' (e.symm '' S)) = B ∩ shift I x '' S := by
    ext y
    constructor
    · rintro ⟨hy,_,⟨v,hv,rfl⟩,t⟩
      exact ⟨hy,v,hv,(congrArg e t).trans (e.right_inv (r (lB hy)))⟩
    rintro ⟨hy,v,hv,rfl⟩
    exact ⟨hy,_,⟨v,hv,rfl⟩,(e.left_inv (h x (lC hx) v (lB (s (j hv)))).1).symm⟩
  have J (x : X) (hx : x ∈ C) : ENNReal.ofReal (1/2) * ν S ≤ ν (shift I x '' S) ∧
      ν (shift I x '' S) ≤ 2 * ν S := by
    have a (y) (hy : y ∈ S) := h x (lC hx) y (lB (s (j hy)))
    have b : InjOn (shift I x) S := by
      intro y hy z hz t
      exact e.symm.injOn (m hy) (m hz)
        (mul_left_cancel (e.injOn (a y hy).1 (a z hz).1 t))
    simpa using jac_bounds (ν:=ν) kS b (fun y i => (a y i).2.1) (fun y i => (a y i).2.2)
  obtain ⟨g,v⟩ := compare (μ:=μ) (ν:=ν) kB kS z (j.trans s) kC.measurableSet kD.measurableSet
    (fun x hx y hy => p x hx y (j hy))
    (fun x hx => by rw [Q x hx]; exact (measure_mono inter_subset_right).trans (J x hx).2)
    (fun x hx => by
      rw [Q x (lD hx),inter_eq_self_of_subset_right (image_subset_iff.mpr
        (fun y hy => q x hx y (j hy)))]
      exact (J x (lD hx)).1)
  have f := (kS.image_of_continuousOn (z.mono (j.trans s))).inv.measure_lt_top (μ:=μ)
  have G := ENNReal.toReal_mono (ENNReal.mul_ne_top f.ne kB.measure_lt_top.ne) g
  have L := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) kS.measure_lt_top.ne) kC.measure_lt_top.ne) v
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.toReal_ofNat] at G L
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ iB,mul_right_comm (1/2:ℝ)];exact G
  · rw [div_mul_eq_mul_div,le_div_iff₀ iB,mul_right_comm 2];exact L

end HaarChart
end
end LiYau
