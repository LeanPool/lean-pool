/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Elliptic
public import LeanPool.LiYau.Form.Caloric

/-! # Pointwise time derivatives from elliptic continuity -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : EnergyStructure X} [G.μ.IsOpenPosMeasure]
  {D : FormData G.μ F} {J : Set ℝ} {O : Set X}

theorem regular_slices (hc : Compatible G D) (hd : D.IsDirichlet)
    (hj : IsCompact J) (ho : IsOpen O)
    (hel : ∀ a ∈ D.chains O, ∃ v, ContinuousOn v O ∧ ⇑(D.j (a 0)) =ᵐ[G.μ.restrict O] v)
    {f : ℕ → ℝ → F} (hs : ∀ k, ContDiff ℝ ∞ (f k))
    (hf : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t)
    (he : ∀ k t, t ∈ interior J → ∀ φ, D.Test O φ →
      D.mass φ (f (k + 1) t) + D.energy (f k t) φ = 0) :
    ∃ v vt, D.RegularOn (interior J) O v vt ∧
      ∀ t ∈ interior J, ⇑(D.j (f 0 t)) =ᵐ[G.μ.restrict O] v t := by
  classical
  choose! E hE using hel
  let A := fun (k : ℕ) (t : ℝ) (i : ℕ) => f (k+i) t
  have ha (k : ℕ) (t : ℝ) (ht : t ∈ interior J) : A k t ∈ D.chains O :=
    fun i φ hφ => he (k+i) t ht φ hφ
  let w := fun k t => E (A k t)
  have cont (k : ℕ) : ContinuousOn (fun q : ℝ × X => w k q.1 q.2) (interior J ×ˢ O) := by
    intro q hq
    refine chain_tendsto ho hE (a := fun p : ℝ × X => A k p.1)
      (show ∀ᶠ p in 𝓝[interior J ×ˢ O] q, A k p.1 ∈ D.chains O from
        eventually_nhdsWithin_of_forall fun p hp => ha k p.1 hp.1) (ha k q.1 hq.1) ?_ hq.2
      (continuous_snd.continuousWithinAt)
    exact tendsto_pi_nhds.mpr fun i =>
      ((hs (k + i)).continuous.comp continuous_fst).continuousWithinAt
  have zero (x : X) (hx : x ∈ O) : E 0 x = 0 := by
    have hz := hE 0 (D.chains O).zero_mem
    have h : E 0 =ᵐ[G.μ.restrict O] fun _ => 0 := by
      simp only [Pi.zero_apply,map_zero] at hz
      exact hz.2.symm.trans (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 G.μ))
    exact Measure.eqOn_of_ae_eq h hz.1 continuousOn_const
      (by rw [ho.interior_eq]; exact subset_closure) hx
  have diff (k : ℕ) (t : ℝ) (ht : t ∈ interior J) (x : X) (hx : x ∈ O) :
      HasDerivAt (fun s => w k s x) (w (k+1) t x) t := by
    let B := fun s => (s-t)⁻¹ • (A k s - A k t)
    have hlim : Tendsto B (𝓝[≠] t) (𝓝 (A (k+1) t)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have heq : slope (f (k+i)) t = fun s => (s-t)⁻¹ • (f (k+i) s - f (k+i) t) := funext
        (slope_def_module _ _)
      simpa only [heq,B,A,Pi.smul_apply,Pi.sub_apply,show k+1+i = k+i+1 by omega]
        using hasDerivAt_iff_tendsto_slope.mp (hf (k+i) t)
    have ht' : ∀ᶠ s in 𝓝[≠] t, s ∈ interior J :=
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds ht)
    have hb : ∀ᶠ s in 𝓝[≠] t, B s ∈ D.chains O :=
      ht'.mono fun s h => (D.chains O).smul_mem _ ((D.chains O).sub_mem (ha k s h) (ha k t ht))
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine (chain_tendsto ho hE hb (ha (k+1) t ht) hlim hx tendsto_const_nhds).congr' ?_
    filter_upwards [ht'] with s hs'
    simpa only [zero_add,zero x hx,slope_def_module,smul_eq_mul,B,w] using
      chain_affine ho hE (ha k s hs') (ha k t ht) (D.chains O).zero_mem (s-t)⁻¹ hx
  have eq := equation_of_slice (hs 0) hj (fun t ht φ hφ => by
    rw [(hf 0 t).deriv]; exact he 0 t ht φ hφ)
  have hv : ∀ t ∈ interior J, ⇑(D.j (f 0 t)) =ᵐ[G.μ.restrict O] w 0 t :=
    fun t ht => (hE _ (ha 0 t ht)).2
  have hm : Measurable ((interior J ×ˢ O).indicator (fun q : ℝ × X => w 0 q.1 q.2)) := by
    convert (cont 0).measurable_piecewise (continuousOn_const (c := (0:ℝ)))
      (isOpen_interior.prod ho).measurableSet using 1
    ext q
    by_cases h : q ∈ interior J ×ˢ O <;> simp [Set.piecewise,h]
  refine ⟨w 0,w 1,⟨eq.toWeakOn (hs 0).continuous ho hm hv,
    ⟨w,rfl,rfl,fun k => ⟨cont k,diff k⟩⟩,?_⟩,hv⟩
  intro χ L hl hk hχ
  have lift : D.SmoothLift (interior J) O (w 0) := ⟨_,hs 0,hv⟩
  obtain ⟨g,hg,hg'⟩ := lift.lipschitz_cutoff hc hd ho hl hk hχ
  exact ⟨g,hg.contDiffOn,hg'⟩

/-- The window available for the nth convolution, possibly empty. -/
noncomputable def trimmed (a b : ℝ) (n : ℕ) :=
  Ioo (a + (bump n).rOut) (b - (bump n).rOut)

lemma trimmed_sub (a b : ℝ) (n : ℕ) {t : ℝ} (ht : t ∈ trimmed a b n)
    (s : ℝ) (hs : t - s ∈ tsupport (kernel n)) : s ∈ interior (Icc a b) := by
  rw [kernel, ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall,
    Real.dist_eq, sub_zero, abs_le] at hs
  rw [interior_Icc]
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem Equation.regular_mollification (hc : Compatible G D) (hd : D.IsDirichlet)
    (hel : D.EllipticContinuity) {a b R : ℝ} {z : X} (hR : 0 < R)
    {f : ℝ → F} (he : D.Equation (Icc a b) (ball z R) f) (hf : MemLp f 2 volume) (n : ℕ) :
    ∃ v vt, D.RegularOn (trimmed a b n) (ball z R) v vt ∧
      ∀ t ∈ trimmed a b n, ⇑(D.j (smoothTime f (kernel n) t)) =ᵐ[G.μ.restrict (ball z R)] v t := by
  let g := fun k => smoothTime f (iteratedDeriv k (kernel n))
  have hs (k : ℕ) := smoothTime_smooth hf (kernel_derivatives n k).1 (kernel_derivatives n k).2.1
  have hder (k : ℕ) (t : ℝ) : HasDerivAt (g k) (g (k+1) t) t := by
    unfold g
    rw [iteratedDeriv_succ]
    exact smoothTime_deriv hf (kernel_derivatives n k).1 (kernel_derivatives n k).2.1 t
  unfold trimmed
  rw [← interior_Icc,show smoothTime f (kernel n) = g 0 by simp [g]]
  refine regular_slices hc hd isCompact_Icc isOpen_ball (hel z R hR) hs hder ?_
  intro k t ht φ hφ
  rw [← (hder k t).deriv]
  rw [interior_Icc] at ht
  exact he.slice hf (kernel_derivatives n k).1 (kernel_derivatives n k).2.1
    (fun s h => trimmed_sub a b n ht s ((kernel_derivatives n k).2.2 h)) hφ

end LiYau.FormData
