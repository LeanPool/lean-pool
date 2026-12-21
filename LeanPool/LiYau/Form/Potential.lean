/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.OrbitConverse
public import LeanPool.LiYau.Form.PointOrbit
public import LeanPool.LiYau.Form.KernelPair

/-! # Heat potentials of measures with square-integrable positive-time slices -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet.Kernel
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : Measure X} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ} (K : h.Kernel p)
  {I : Set ℝ} {u : ℝ → X → ℝ} {s t : ℝ}

include K

theorem potential_evolution (hs : 0 < s) (ht : 0 < t) (x : X)
    (i : Integrable (p (t + s) x) ν) :
    (∫ y, p (t+s) x y ∂ν) = ∫ z, p t x z * (∫ y, p s z y ∂ν) ∂μ := by
  let f := fun q : X × X => p t x q.1 * p s q.1 q.2
  have c : Continuous f := ((K.spatial _ ht).comp (continuous_const.prodMk continuous_fst)).mul
    (K.spatial _ hs)
  have j : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff' c.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with y
      apply Integrable.of_integral_ne_zero
      exact (K.ck t ht s hs x y).symm.trans_ne (K.pos _ (add_pos ht hs) x y).ne'
    apply i.congr
    filter_upwards with y
    rw [K.ck _ ht _ hs]
    apply integral_congr_ae
    filter_upwards with z
    exact (Real.norm_of_nonneg (mul_nonneg (K.pos _ ht x z).le (K.pos _ hs z y).le)).symm
  calc
    _ = ∫ y, ∫ z, f (z,y) ∂μ ∂ν := integral_congr_ae (Eventually.of_forall (K.ck _ ht _ hs x))
    _ = ∫ z, ∫ y, f (z,y) ∂ν ∂μ := (integral_integral_swap j).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun z => integral_const_mul (μ :=
      ν) (p t x z) (p s z))

theorem potential_orbit (hi : IsOpen I) (hp : ∀ t ∈ I, 0 < t)
    (i : ∀ t ∈ I, ∀ x, Integrable (p t x) ν)
    (l : ∀ t ∈ I, MemLp (fun x => ∫ y, p t x y ∂ν) 2 μ)
    (e : ∀ᵐ t ∂volume, t ∈ I → u t =ᵐ[μ] fun x => ∫ y, p t x y ∂ν) :
    ∃ v, h.Orbit I u v := by
  classical
  let v := fun t => if ht : t ∈ I then (l t ht).toLp _ else 0
  have a (t : ℝ) (ht : t ∈ I) : ⇑(v t) =ᵐ[μ] fun x => ∫ y, p t x y ∂ν := by
    simp only [v,dite_eq_left ht]
    exact (l t ht).coeFn_toLp
  have b (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) (j : s ≤ t) :
      v t = h.heat (t-s) (v s) := by
    rcases j.eq_or_lt with rfl|q
    · simp
    have r := sub_pos.mpr q
    apply Lp.ext
    apply (a t ht).trans
    apply EventuallyEq.trans _ (K.heat_version r _).symm
    filter_upwards with x
    rw [← K.pair_eq r x (a s hs)]
    have w := K.potential_evolution (ν := ν) (hp s hs) r x (by rw [sub_add_cancel]; exact i t ht x)
    rwa [sub_add_cancel] at w
  refine ⟨v,?_,?_,b⟩
  · intro t ht
    obtain ⟨s,hs,k⟩ := Orbit.earlier hi ⟨t,ht⟩ isCompact_singleton (singleton_subset_iff.mpr ht)
    have c := (h.heat_continuous (v s)).comp (continuous_id.sub (continuous_const (y := s)))
    apply ContinuousAt.continuousWithinAt
    apply c.continuousAt.congr
    filter_upwards [hi.mem_nhds ht,lt_mem_nhds (k t (mem_singleton _))] with r hr hsr
    exact (b s hs r hr hsr.le).symm
  filter_upwards [e] with t he ht
  exact (a t ht).trans (he ht).symm

end
end LiYau.FormData.IsDirichlet.Kernel
