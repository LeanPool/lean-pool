/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StepSpatial
public import LeanPool.C19FieldSectors.Stage2.PointSource

/-! # Finite Dirichlet energy of the exact C19 Green kernel -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Filter Finset LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
open scoped Topology
noncomputable section

private def green : Profile CubicSite := fun i => LeanEinstein.c19SliceKernel i

private def cut (d x : ℝ) : ℝ := max (x - d) 0 + min (x + d) 0

private theorem cut_mono (d : ℝ) : Monotone (cut d) := by
  intro x y h
  exact add_le_add (max_le_max (sub_le_sub_right h _) le_rfl)
    (min_le_min (add_le_add h le_rfl) le_rfl)

private theorem cut_zero (x : ℝ) : cut 0 x = x := by
  by_cases hx : x ≤ 0
  · simp [cut, max_eq_right hx, min_eq_left hx]
  · have h := le_of_lt (lt_of_not_ge hx)
    simp [cut, max_eq_left h, min_eq_right h]

private theorem cut_small {d x : ℝ} (h : |x| ≤ d) : cut d x = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  unfold cut
  rw [max_eq_right (by linarith only [h₂]), min_eq_right (by linarith only [h₁]), add_zero]

private theorem cut_le_abs {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : cut d x ≤ |x| := by
  refine (add_le_add ?_ (min_le_right _ _)).trans (add_zero _).le
  exact max_le ((sub_le_self x hd).trans (le_abs_self _)) (abs_nonneg _)

private def stepEquiv (d : C19Neighbor) : CubicSite ≃ CubicSite :=
  ⟨fun i => infiniteC19.neighbor i d, fun i => infiniteC19.neighbor i (c19Reverse d),
    fun i => infiniteC19.neighbor_reverse i d, fun i => by
      simpa only [c19_reverse_involutive] using infiniteC19.neighbor_reverse i (c19Reverse d)⟩

private theorem flux_finite_in_first (p q : Profile CubicSite)
    (hp : (Function.support p).Finite) :
    Summable (fun e : CubicSite × C19Neighbor => pairFlux infiniteC19 p q e.1 e.2) := by
  classical
  apply Summable.of_norm
  simp only [Real.norm_eq_abs]
  let swap : (CubicSite × C19Neighbor) ≃ (C19Neighbor × CubicSite) := Equiv.prodComm _ _
  let f (e : CubicSite × C19Neighbor) := pairFlux infiniteC19 p q e.1 e.2
  have hd (d : C19Neighbor) : Summable (fun i => |f (i, d)|) := by
    let e := stepEquiv d
    have hfin : ((Function.support p) ∪ e ⁻¹' (Function.support p)).Finite :=
      hp.union (hp.preimage e.injective.injOn)
    apply (hasSum_sum_of_ne_finset_zero (s := hfin.toFinset) (fun i hi => ?_)).summable
    have hn : i ∉ (Function.support p) ∪ e ⁻¹' (Function.support p) := by simpa using hi
    have hp₀ : p i = 0 := by simpa using fun h => hn (Or.inl h)
    have hp₁ : p (infiniteC19.neighbor i d) = 0 := by
      have h : e i ∉ Function.support p := fun h => hn (Or.inr h)
      exact Function.notMem_support.mp h
    simp only [f, pairFlux, hp₀, hp₁, zero_add, realPair, star_zero, zero_mul, zero_re, mul_zero,
      abs_zero]
  have hs : Summable (fun e : C19Neighbor × CubicSite => |f (e.2, e.1)|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2 ⟨hd, (hasSum_fintype _).summable⟩
  exact (swap.symm.summable_iff).1 hs

private theorem green_stencil (i : CubicSite) :
    stencil infiniteC19 green i = if i = 0 then -12 else 0 := by
  have he : stencil infiniteC19 green i = (C19Core.CoarseGraining.spring infiniteC19
      LeanEinstein.c19SliceKernel i : ℂ) := by
    unfold stencil spectralRulerForce C19Core.CoarseGraining.spring green
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [he, spring_c19_green]
  split <;> norm_num

private theorem cut_support (d : ℝ) (hd : 0 < d) :
    (Function.support fun i : CubicSite => ((cut d (LeanEinstein.c19SliceKernel i) : ℝ) :
      ℂ)).Finite := by
  have he := Metric.tendsto_nhds.1 LeanEinstein.Stage2.kernel_decay d hd
  have hf := Filter.eventually_cofinite.1 he
  refine hf.subset ?_
  intro i hi h
  change dist (LeanEinstein.c19SliceKernel i) 0 < d at h
  rw [Real.dist_eq, sub_zero] at h
  apply hi
  change (↑(cut d (LeanEinstein.c19SliceKernel i)) : ℂ) = 0
  rw [cut_small h.le, Complex.ofReal_zero]

private theorem cut_bond_nonneg (d : ℝ) (i : CubicSite) :
    0 ≤ bondPair infiniteC19 (fun j => (cut d (LeanEinstein.c19SliceKernel j) : ℂ)) green i := by
  unfold bondPair
  refine Finset.sum_nonneg fun k _ => mul_nonneg (c19_weight_positive k).le ?_
  simp only [edgeDifference, green, ← Complex.ofReal_sub, realPair, Complex.conj_ofReal,
    Complex.star_def, ← Complex.ofReal_mul, Complex.ofReal_re]
  let x := LeanEinstein.c19SliceKernel i
  let y := LeanEinstein.c19SliceKernel (infiniteC19.neighbor i k)
  change 0 ≤ (cut d y - cut d x) * (y - x)
  rcases le_total x y with h|h
  · exact mul_nonneg (sub_nonneg.mpr (cut_mono d h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (cut_mono d h)) (sub_nonpos.mpr h)

private theorem cut_bond_sum (s : Finset CubicSite) {d : ℝ} (hd : 0 < d) :
    (∑ i ∈ s, bondPair infiniteC19 (fun j => (cut d (LeanEinstein.c19SliceKernel j) : ℂ)) green i) ≤
      12 * |LeanEinstein.c19SliceKernel 0| := by
  classical
  let p : Profile CubicSite := fun j => cut d (LeanEinstein.c19SliceKernel j)
  let W i := realPair (p i) (stencil infiniteC19 green i)
  let F i := ∑ k : C19Neighbor, pairFlux infiniteC19 p green i k
  have hW (i : CubicSite) : W i = if i = 0 then -12 * cut d (LeanEinstein.c19SliceKernel 0) else 0
    := by
    dsimp only [W]
    rw [green_stencil]
    split
    · rename_i hi
      subst i
      simp [p, realPair, Complex.mul_re]
      ring
    · simp [realPair]
  have hWF : W = fun i => if i = 0 then -12 * cut d (LeanEinstein.c19SliceKernel 0) else 0 :=
    funext hW
  have hw : Summable W := by
    rw [hWF]
    exact (hasSum_sum_of_ne_finset_zero (s := {0}) (fun i hi => by
      simp only [mem_singleton] at hi
      simp [hi])).summable
  have hf := flux_finite_in_first p green (cut_support d hd)
  have hF : Summable F := by simpa only [F, tsum_fintype] using hf.prod
  have hFB (i : CubicSite) : W i + bondPair infiniteC19 p green i = F i :=
    pair_stencil_flux infiniteC19 p green i
  have hb : Summable (bondPair infiniteC19 p green) := by
    convert hF.sub hw using 1
    funext i
    change bondPair infiniteC19 p green i = F i - W i
    linarith only [hFB i]
  have hts := hw.tsum_add hb
  simp_rw [hFB] at hts
  have hz : (∑' i, F i) = 0 := total_pair_flux_zero infiniteC19 p green hf
  have hwt : (∑' i, W i) = -12 * cut d (LeanEinstein.c19SliceKernel 0) := by
    rw [hWF, tsum_ite_eq]
  have hbnd := hb.sum_le_tsum s (fun i _ => cut_bond_nonneg d i)
  have hp₀ := cut_le_abs hd.le (LeanEinstein.c19SliceKernel 0)
  change (∑ i ∈ s, bondPair infiniteC19 p green i) ≤ _
  linarith only [hbnd, hts, hz, hwt, hp₀]

/-- The exact decaying C19 point-source Green function has finite bond
    energy. Compact, monotone truncations test the source equation and
    then converge to the original field on each finite bond set. -/
theorem green_finite_dirichlet :
    let g : Profile CubicSite := fun i => LeanEinstein.c19SliceKernel i
    Summable (fun i => bondPair infiniteC19 g g i) ∧
      totalBondSq g ≤ 12 * |LeanEinstein.c19SliceKernel 0| := by
  change Summable (bondPair infiniteC19 green green) ∧ totalBondSq green ≤ _
  have hb (s : Finset CubicSite) : (∑ i ∈ s, bondPair infiniteC19 green green i) ≤
      12 * |LeanEinstein.c19SliceKernel 0| := by
    let f (d : ℝ) := ∑ i ∈ s,
      bondPair infiniteC19 (fun j => (cut d (LeanEinstein.c19SliceKernel j) : ℂ)) green i
    have hc : Continuous f := by
      unfold f bondPair edgeDifference cut realPair
      fun_prop
    have ht : Tendsto f (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (f 0)) :=
      hc.continuousAt.continuousWithinAt
    have he : ∀ᶠ d in 𝓝[Set.Ioi (0 : ℝ)] 0, f d ≤ 12 * |LeanEinstein.c19SliceKernel 0| :=
      eventually_mem_nhdsWithin.mono fun _ h => cut_bond_sum s h
    have hl := le_of_tendsto ht he
    have hg : (fun j : CubicSite => (LeanEinstein.c19SliceKernel j : ℂ)) = green := rfl
    have hsum : f 0 = ∑ i ∈ s, bondPair infiniteC19 green green i := by
      simp only [f, cut_zero, hg]
    rwa [hsum] at hl
  exact ⟨summable_of_sum_le (native_bond_energy_nonneg green) hb,
    Real.tsum_le_of_sum_le (native_bond_energy_nonneg green) hb⟩

end
end C19SchrodingerPoisson
