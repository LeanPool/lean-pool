/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.Hilbert16.Proof.Analysis.SmoothFixedIntervalIntegral
public import LeanPool.Hilbert16.Proof.Analysis.NormalizedSmoothInverse

/-!
# The logarithmic primitive coordinate

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, expanding the proof of Lemma 2.3
in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267.
DAG node: `G09B_LogPrimitiveCoordinate`.

For a positive smooth coefficient h with h(p,0)=1, the coordinate constructed here
solves x F'(p,x)/F(p,x)=h(p,x). Its removable quotient is a finite integral of the
scalar derivative, including at zero. The primitive uses oriented interval integrals,
so the coordinate is smooth on a signed interval. Compactness supplies common input
and output intervals and estimates uniform over the original parameter set.

The theorem is the stage 2 interface. Its three project proof dependencies,
`G09A4_SmoothAxisDivision`, `G09B_SmoothFixedIntervalIntegral`, and
`G09E_NormalizedTaylor`, do not yet have Lean declarations. They remain explicit DAG
dependencies; no assumptions replacing their conclusions are added here.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16.LogPrimitiveCoordinate

/-- The smooth removable quotient of h(p,x)-1 by x, defined by a proper integral.
Source: G09B_LogPrimitiveCoordinate, proof step 1. At zero this integral is h'(p,0),
which need not vanish; ordinary totalized division would give the wrong value. -/
def smoothQuotient {E : Type*} (h : E → ℝ → ℝ) (p : E) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv (h p) (t * x)

/-- The oriented primitive of the removable quotient, based at zero.
Source: G09B_LogPrimitiveCoordinate, proof steps 2–3. The interval integral also
specifies the primitive for negative x without a separate extension convention. -/
def logPrimitive {E : Type*} (h : E → ℝ → ℝ) (p : E) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, smoothQuotient h p s

/-- The explicit coordinate tangent to the identity obtained from the primitive.
Source: G09B_LogPrimitiveCoordinate, proof step 4, and PROOF_ROUTE §2 item 4. -/
def coordinate {E : Type*} (h : E → ℝ → ℝ) (p : E) (x : ℝ) : ℝ :=
  x * Real.exp (logPrimitive h p x)

/-- A logarithmic coordinate and its smooth parameter-dependent inverse on common intervals.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; the explicit one-axis construction
expands `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of Lemma 2.3,
lines 265–267. DAG node: `G09B_LogPrimitiveCoordinate`.

Proof:
1. Apply G09A4_SmoothAxisDivision to Z₁(p,x,v)=h(p,x)-1 and Z₂=0, then set v=0.
   This gives exactly q=smoothQuotient h, its joint smoothness, and x*q=h-1 on the
   entire signed interval. At x=0 the integrand is constant, so q(p,0)=h'(p,0).
2. On U=W×(-R,R) put B((p,x),t)=q(p,t*x). This is smooth on the open set
   {(p,x,t) : p∈W, |x|<R, |t*x|<R}, containing U×[0,1]. The fixed-interval
   smoothness theorem G09B_SmoothFixedIntervalIntegral gives joint smoothness of
   J(p,x)=∫₀¹ q(p,t*x) dt. The exact scaling identity
   intervalIntegral.smul_integral_comp_mul_right gives L(p,x)=x*J(p,x), including
   negative x and x=0. Hence L=logPrimitive h is jointly smooth.
3. Fix p∈W and |x|<R and choose |x|<a<R. The clamped function
   qbar(s)=q(p,max(-a,min(a,s))) is globally continuous, hence strongly measurable
   and integrable on each compact interval. Its primitive from zero agrees with L
   on (-a,a). Apply intervalIntegral.integral_hasDerivAt_right to qbar, supplying
   these integrability and measurability facts, and transfer the derivative by local
   equality. This proves L'=q without hypotheses on the total extension outside W×(-R,R).
4. Smoothness of exp and the product rule give F=coordinate h jointly smooth and
   F'=exp(L)*(1+x*q)=h*exp(L)>0. At zero, L=0, F=0, and F'=1. For positive x,
   F>0, so cancellation gives x*F'/F=h. This uses smoothness, not analyticity, of h.
5. For nonempty P, the open set {p∈W, |x|<R, 1/2<F'(p,x)<2} contains P×{0}.
   The compact tube lemma gives an open W₁ containing P inside W and 0<r<R such
   that these strict bounds hold on W₁×[-r,r]. Positive derivatives imply strict
   monotonicity of F there. Applying the same fact to F(x)-x/2 gives
   F(-r)<-r/2 and F(r)>r/2. Take d=r/4. The intermediate value theorem and strict
   monotonicity show F((-r,r))=(F(-r),F(r)), containing (-d,d), with a unique
   preimage in (-r,r) for each |y|<d. Define G(p,y) to be that preimage on the
   product and zero outside it. Both inverse identities follow from uniqueness.
6. At each (p₀,y₀) in W₁×(-d,d), set x₀=G(p₀,y₀). Apply the smooth implicit
   function theorem to K((p,y),x)=F(p,x)-y at ((p₀,y₀),x₀). The x derivative
   is multiplication by F'(p₀,x₀)>0, so it is invertible. The implicit-function
   base-value theorem gives x₀. Its continuity keeps its values in (-r,r) on a
   smaller neighborhood. The local equation/uniqueness theorem then makes this
   implicit function agree with G there. Thus G is smooth at every point of the
   common open domain. No single infinity-order differentiability-at assertion is
   treated as an infinity-smoothness assertion on a neighborhood.
7. Differentiate F(p,G(p,y))=y to obtain G'=1/F'(p,G)>0. The inverse is strictly
   increasing by the order of its preimages. Uniqueness gives G(p,0)=0, and the
   derivative identity gives G'(p,0)=1.
8. Apply G09E_NormalizedTaylor separately to F and G on P, using their zero values
   and unit slopes. For 0<|z|<δ_f it gives f(p,z)=z*(1+u_f(p,z)) and
   |u_f|+|z*u_f'|≤A_f*|z|. Hence |f(p,z)-z|≤A_f*z² and
   |f'(p,z)-1|≤A_f*|z| by differentiation on the punctured interval. Choose ε>0
   strictly below both δ_f and both domain radii, and C=max(A_F,A_G). The strict
   shrinking proves the estimates at |z|=ε as well. At z=0 use the zero jets.
   If P is empty, take W₁ empty, r=R/2, d=r/4, G=0, C=0, and any
   0<ε<min(r,d); all local conclusions are vacuous. Steps 1–4 still hold on W.

The theorem exposes the orientation and inverse identities needed by the parent
AxisChart interface without depending on that parent module. The two radii are
distinct: d is a common output radius, not an assumed image endpoint or input radius.
-/
theorem log_primitive_coordinate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P W : Set E) (hP : IsCompact P) (hW : IsOpen W) (hPW : P ⊆ W)
    (R : ℝ) (hR : 0 < R) (h : E → ℝ → ℝ)
    (hsmooth : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ h z.1 z.2) (W ×ˢ Ioo (-R) R))
    (hpos : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R, 0 < h p x)
    (hzero : ∀ p ∈ W, h p 0 = 1) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ smoothQuotient h z.1 z.2) (W ×ˢ Ioo (-R) R) ∧
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ logPrimitive h z.1 z.2) (W ×ˢ Ioo (-R) R) ∧
    ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ coordinate h z.1 z.2) (W ×ˢ Ioo (-R) R) ∧
    (∀ p ∈ W, smoothQuotient h p 0 = deriv (h p) 0 ∧
      logPrimitive h p 0 = 0 ∧ coordinate h p 0 = 0 ∧ deriv (coordinate h p) 0 = 1) ∧
    (∀ p ∈ W, ∀ x ∈ Ioo (-R) R,
      x * smoothQuotient h p x = h p x - 1 ∧
      HasDerivAt (logPrimitive h p) (smoothQuotient h p x) x ∧
      HasDerivAt (coordinate h p) (h p x * Real.exp (logPrimitive h p x)) x ∧
      0 < deriv (coordinate h p) x) ∧
    (∀ p ∈ W, ∀ x ∈ Ioo 0 R,
      x * deriv (coordinate h p) x / coordinate h p x = h p x) ∧
    ∃ (W₁ : Set E) (r d : ℝ) (G : E → ℝ → ℝ) (C ε : ℝ),
      IsOpen W₁ ∧ P ⊆ W₁ ∧ W₁ ⊆ W ∧ 0 < r ∧ r < R ∧ 0 < d ∧
      (∀ p ∈ W₁, ∀ x ∈ Icc (-r) r,
        (1 / 2 : ℝ) ≤ deriv (coordinate h p) x ∧ deriv (coordinate h p) x ≤ 2) ∧
      (∀ p ∈ W₁, StrictMonoOn (coordinate h p) (Ioo (-r) r)) ∧
      (∀ p ∈ W₁, coordinate h p '' Ioo (-r) r =
        Ioo (coordinate h p (-r)) (coordinate h p r)) ∧
      (∀ p ∈ W₁, Ioo (-d) d ⊆ coordinate h p '' Ioo (-r) r) ∧
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ G z.1 z.2) (W₁ ×ˢ Ioo (-d) d) ∧
      (∀ p ∈ W₁, ∀ y ∈ Ioo (-d) d,
        G p y ∈ Ioo (-r) r ∧ coordinate h p (G p y) = y) ∧
      (∀ p ∈ W₁, ∀ x ∈ Ioo (-r) r,
        coordinate h p x ∈ Ioo (-d) d → G p (coordinate h p x) = x) ∧
      (∀ p ∈ W₁, G p 0 = 0 ∧ deriv (G p) 0 = 1) ∧
      (∀ p ∈ W₁, ∀ y ∈ Ioo (-d) d,
        HasDerivAt (G p) (deriv (coordinate h p) (G p y))⁻¹ y ∧ 0 < deriv (G p) y) ∧
      (∀ p ∈ W₁, StrictMonoOn (G p) (Ioo (-d) d)) ∧
      0 ≤ C ∧ 0 < ε ∧ ε < r ∧ ε < d ∧
      (∀ f : E → ℝ → ℝ, (f = coordinate h ∨ f = G) →
        ∀ p ∈ P, ∀ z ∈ Icc (-ε) ε,
          |f p z - z| ≤ C * z ^ 2 ∧ |deriv (f p) z - 1| ≤ C * |z|) := by
  let S := W ×ˢ Ioo (-R) R
  have hS : IsOpen S := hW.prod isOpen_Ioo
  have hz : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hscale : ∀ x ∈ Ioo (-R) R, ∀ t ∈ Icc (0 : ℝ) 1,
      t * x ∈ Ioo (-R) R := by
    intro x hx t ht
    rw [mem_Ioo, ← abs_lt] at hx ⊢
    calc
      |t * x| = t * |x| := by rw [abs_mul, abs_of_nonneg ht.1]
      _ ≤ |x| := mul_le_of_le_one_left (abs_nonneg x) ht.2
      _ < R := hx
  have hpartial : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R,
      HasDerivAt (h p) ((fderiv ℝ (fun z : E × ℝ ↦ h z.1 z.2) (p, x))
        (0, 1)) x := by
    intro p hp x hx
    have hd := (hsmooth.differentiableOn (by simp)).differentiableAt
      (hS.mem_nhds (show (p, x) ∈ S from ⟨hp, hx⟩))
    exact hd.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x p).prodMk (hasDerivAt_id x))
  have hA : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ deriv (h z.1) z.2) S := by
    apply ((hsmooth.fderiv_of_isOpen hS (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := (0, 1)))).congr
    intro z hz
    exact (hpartial z.1 hz.1 z.2 hz.2).deriv
  let T : (E × ℝ) × ℝ → E × ℝ := fun z ↦ (z.1.1, z.2 * z.1.2)
  have hT : ContDiff ℝ ∞ T := by dsimp [T]; fun_prop
  have hTsub : S ×ˢ Icc (0 : ℝ) 1 ⊆ T ⁻¹' S := by
    intro z hz
    exact ⟨hz.1.1, hscale z.1.2 hz.1.2 z.2 hz.2⟩
  have hint : ∀ a : E → ℝ → ℝ,
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ a z.1 z.2) S →
      ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ ∫ t in (0 : ℝ)..1, a z.1 (t * z.2)) S := by
    intro a ha
    exact (SmoothFixedIntervalIntegral.smooth_fixed_interval_integral S (T ⁻¹' S)
      hS (hS.preimage hT.continuous) hTsub
      ((fun z : E × ℝ ↦ a z.1 z.2) ∘ T)).2.1
      (ha.comp hT.contDiffOn (fun _ hx ↦ hx))
  have hq := hint (fun p x ↦ deriv (h p) x) hA
  change ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ smoothQuotient h z.1 z.2) S at hq
  have hL : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ logPrimitive h z.1 z.2) S := by
    have hj := contDiffOn_snd.mul (hint (smoothQuotient h) hq)
    apply hj.congr
    intro z hz
    simpa [logPrimitive, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (smoothQuotient h z.1) z.2
        (a := 0) (b := 1)).symm
  have hF : ContDiffOn ℝ ∞ (fun z : E × ℝ ↦ coordinate h z.1 z.2) S :=
    contDiffOn_snd.mul hL.exp
  have hfactor : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R,
      x * smoothQuotient h p x = h p x - 1 := by
    intro p hp x hx
    have ht : ∀ t ∈ Icc (0 : ℝ) 1, (p, t * x) ∈ S :=
      fun t ht ↦ ⟨hp, hscale x hx t ht⟩
    have hc : ContinuousOn (fun t ↦ deriv (h p) (t * x)) (Icc (0 : ℝ) 1) :=
      hA.continuousOn.comp (by fun_prop) ht
    have hd : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ h p (t * x)) (x * deriv (h p) (t * x)) t := by
      intro t ht'
      simpa [Function.comp_def, mul_comm] using
        (hpartial p hp (t * x) (ht t ht').2).differentiableAt.hasDerivAt.comp t
          ((hasDerivAt_id t).mul_const x)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
      ((hc.const_mul x).intervalIntegrable_of_Icc (by norm_num))
    simpa [smoothQuotient, intervalIntegral.integral_const_mul, hzero p hp] using heq
  have hLd : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R,
      HasDerivAt (logPrimitive h p) (smoothQuotient h p x) x := by
    intro p hp x hx
    have hc : ContinuousOn (smoothQuotient h p) (Ioo (-R) R) :=
      hq.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨hp, ht⟩)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (ordConnected_Ioo.uIcc_subset hz hx)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
      (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hFd : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R,
      HasDerivAt (coordinate h p) (h p x * Real.exp (logPrimitive h p x)) x := by
    intro p hp x hx
    convert (hasDerivAt_id x).mul (hLd p hp x hx).exp using 1 <;> try rfl
    have heq : h p x = 1 + x * smoothQuotient h p x := by
      linarith [hfactor p hp x hx]
    rw [heq]
    simp only [id_eq]
    ring
  have hFpos : ∀ p ∈ W, ∀ x ∈ Ioo (-R) R, 0 < deriv (coordinate h p) x := by
    intro p hp x hx
    rw [(hFd p hp x hx).deriv]
    exact mul_pos (hpos p hp x hx) (Real.exp_pos _)
  have hjet : ∀ p ∈ W, smoothQuotient h p 0 = deriv (h p) 0 ∧
      logPrimitive h p 0 = 0 ∧ coordinate h p 0 = 0 ∧ deriv (coordinate h p) 0 = 1 := by
    intro p hp
    simp [smoothQuotient, logPrimitive, coordinate, (hFd p hp 0 hz).deriv, hzero p hp]
  refine ⟨hq, hL, hF, hjet, ?_, ?_, ?_⟩
  · intro p hp x hx
    exact ⟨hfactor p hp x hx, hLd p hp x hx, hFd p hp x hx, hFpos p hp x hx⟩
  · intro p hp x hx
    rw [(hFd p hp x ⟨by linarith [hx.1], hx.2⟩).deriv, coordinate]
    field_simp [ne_of_gt hx.1]
  · exact normalized_smooth_inverse P W hP hW hPW R hR (coordinate h) hF
      (fun p hp ↦ ⟨(hjet p hp).2.2.1, (hjet p hp).2.2.2⟩)

end Hilbert16.LogPrimitiveCoordinate
