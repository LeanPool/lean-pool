/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrable-kernel operators on the nonnegative half-line

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B2B_HalfLineKernelOperators`.

The manuscript invokes smooth invariant manifolds. This is the scalar-integral
construction underlying the selected Lyapunov–Perron expansion of that omitted
argument. It supplies the bounded operators and kernel identities used by the
exponential Green family. It is not a theorem quoted verbatim from the manuscript.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Hilbert16

private theorem norm_kernel_weight_le {H : Type*} [TopologicalSpace H]
    (clamp : ℝ → H) (f : BoundedContinuousFunction H ℝ) (t u : ℝ) (b : Bool) :
    ‖if b then (Iic t).indicator (fun v ↦ f (clamp (t - v))) u
      else f (clamp (t + u))‖ ≤ ‖f‖ := by
  cases b
  · exact f.norm_coe_le_norm _
  · simp only [↓reduceIte]
    unfold Set.indicator
    split_ifs
    · exact f.norm_coe_le_norm _
    · simpa only [norm_zero] using norm_nonneg f

private theorem aestronglyMeasurable_kernel_weight {H : Type*} [TopologicalSpace H]
    (clamp : ℝ → H) (hclamp : Continuous clamp) (f : BoundedContinuousFunction H ℝ)
    (t : ℝ) (b : Bool) (μ : Measure ℝ) :
    AEStronglyMeasurable
      (fun u ↦ if b then (Iic t).indicator (fun v ↦ f (clamp (t - v))) u
        else f (clamp (t + u))) μ := by
  cases b
  · exact (f.continuous.comp
      (hclamp.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · exact (f.continuous.comp
      (hclamp.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.indicator
        measurableSet_Iic

private theorem retarded_kernel_reflection {t : ℝ} (ht : 0 ≤ t)
    (g : ℝ → ℝ) (hgi : IntegrableOn g (Ioi 0)) :
    IntervalIntegrable (fun s ↦ g (t - s)) volume 0 t ∧
      (∫ u in Ioi (0 : ℝ), (Iic t).indicator g u) = ∫ s in (0 : ℝ)..t, g (t - s) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hgi' : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hgi.mono_set (fun _ h ↦ h.1))
  constructor
  · simpa only [sub_self, sub_zero] using (hgi'.comp_sub_left t).symm
  · calc
      _ = ∫ u in Iic t, g u ∂μ := integral_indicator measurableSet_Iic
      _ = ∫ u in Ioc (0 : ℝ) t, g u := by
        dsimp only [μ]
        rw [Measure.restrict_restrict measurableSet_Iic, inter_comm]
        rfl
      _ = ∫ u in (0 : ℝ)..t, g u := (intervalIntegral.integral_of_le ht).symm
      _ = ∫ s in (0 : ℝ)..t, g (t - s) := by
        have he := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t) g t
        simpa only [sub_self, sub_zero] using he.symm

private theorem advanced_kernel_translation (t : ℝ)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun s ↦ f (s - t)) (Ioi t) ∧
      (∫ u in Ioi (0 : ℝ), f u) = ∫ s in Ioi t, f (s - t) := by
  let g := (Ioi (0 : ℝ)).indicator f
  let j := (Ioi t).indicator (fun s ↦ f (s - t))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hjg : j = fun s ↦ g (-t + s) := by
    funext s
    have he : 0 < -t + s ↔ t < s := by
      constructor <;> intro h <;> linarith
    by_cases h : t < s <;> simp [j, g, he, h, sub_eq_neg_add]
  have hj : Integrable j := by
    rw [hjg]
    exact hg.comp_add_left (-t)
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioi).mp hj
  · calc
      _ = ∫ u, g u := (integral_indicator measurableSet_Ioi).symm
      _ = ∫ s, j s := by rw [hjg, integral_add_left_eq_self]
      _ = _ := integral_indicator measurableSet_Ioi

/-- Integrable scalar kernels uniquely determine retarded and advanced continuous
linear operators on bounded continuous half-line paths, with their L1 norm bounds.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; the eleven-step agent expansion in
`G09A2B2B_HalfLineKernelOperators`.

`H` and `X` are existing Mathlib types. The clamp extends a path to real integration
variables, and all four kernels are explicit scalar functions. `Kminus` contains
the moving cutoff; `Jminus` and `Jplus` express the same operators in the original
time variable. For real-valued functions, `IntegrableOn` and `IntervalIntegrable`
assert absolute integrability. The type of each output already asserts continuity
and boundedness on the entire half-line. No uniform continuity of the input or
continuity of the kernel is assumed.

`R` and `S` are total families indexed by real functions. All conclusions concern
integrable kernels only, and uniqueness is asserted separately at each such
kernel. Values at nonintegrable kernels can be chosen to be zero and have no
asserted properties. This represents the unique pair for every integrable kernel
without adding an integrability premise to the global target. Kernel linearity
is asserted only for integrable inputs; their displayed linear combination is
integrable by closure under addition and constant multiplication.

The nonnegative-majorant hypothesis is imposed on the integration domain `Ioi 0`;
its values elsewhere are immaterial. AE equality and domination use the same
restricted Lebesgue measure as the integral. At `t = 0`, the retarded output is
zero and the advanced output may be nonzero; neither `k 0 = 0` nor `f 0 = 0` is
required. The absolute values in `M` retain the correct bound for signed kernels.

Proof:

1. Put mu=volume.restrict(Ioi 0) and H={t:R | 0<=t}. For f in X, let f_plus(s)=f(⟨max(s,0), proof
of nonnegativity⟩). The clamp into H is continuous, so f_plus is continuous and hence strongly
measurable on R. Apply BoundedPathNorm with C=||f|| to obtain |f_plus(s)|<=||f|| for all s. Put
M=integral |k| dmu and b_f(u)=||f||*|k(u)|. Since k is integrable, its norm |k| is integrable by
the defining L1 norm criterion; closure under constant multiplication gives integrability of b_f.
Positivity of the scalar integral gives M>=0. Define raw real outputs r(f,t)=integral
(Iic(t).indicator (fun u => k(u)*f_plus(t-u))) dmu and s(f,t)=integral k(u)*f_plus(t+u) dmu. These
are total scalar formulas for all t in H.

2. For fixed t, the factors u↦f_plus(t+u) and u↦f_plus(t-u) are continuous and bounded in absolute
value by ||f||. The factor u↦Iic(t).indicator(fun u => f_plus(t-u)) is strongly measurable, since
Iic(t) is measurable, and has the same bound (zero outside the set). Apply IntegrableMulBounded to
k and each factor, with measure mu. This proves integrability of the advanced integrand and the
retarded integrand, the latter after pointwise redistribution of the indicator over
multiplication. Their absolute values are at most b_f(u), for every u. In the real codomain
integrability also gives integrability of the absolute value, which is the stated absolute
integrability.

3. Use IntegralNormMajorant with the integrable b_f and the bounds from step 2, separately for the
two integrands. IntegralConstMul computes integral b_f dmu=||f||*M=M*||f||. Thus |r(f,t)| and
|s(f,t)| are at most M*||f|| for all t in H. This is one bound independent of t, including
arbitrarily large t.

4. Fix t0 in H. For every u, t↦k(u)*f_plus(t+u) is continuous at t0, because k(u) is a fixed real
scalar. For each t, step 2 supplies AE strong measurability and the bound by b_f; these hold
everywhere in the parameter and hence eventually near t0. The majorant is integrable by step 1.
DominatedIntegralContinuity on the first-countable parameter space H and measure mu gives
continuity of s(f,.) at t0. Since t0 was arbitrary, s(f,.) is continuous on H.

5. Fix t0 in H. For u!=t0, let epsilon=|u-t0|/2>0. In the epsilon-neighborhood of t0, intersected
with H, the condition u<=t has constant truth value. If u<t0 the integrand is k(u)*f_plus(t-u)
there; if u>t0 it is zero. Therefore t↦Iic(t).indicator(fun u => k(u)*f_plus(t-u)) u is continuous
at t0 whenever u!=t0. The singleton {t0} has zero Lebesgue measure, and mu<=volume, so this
continuity holds mu-almost everywhere. All remaining dominated-continuity hypotheses are precisely
steps 1–2, with the same b_f. Apply DominatedIntegralContinuity to obtain continuity of r(f,.) at
t0. At t0=0 all u>0 are in the second case, so this also proves the boundary continuity without
extending the parameter domain below zero.

6. Apply BoundedPathConstructor to r(f,.) and s(f,.) with the continuity from steps 4–5 and the
uniform bound M*||f|| from step 3. Call the resulting paths Rraw(f),Sraw(f). Their evaluations are
the raw formulas by the constructor definition. Clamp evaluation commutes with addition and real
scalar multiplication of input paths. Distribute multiplication and the indicator pointwise, then
use IntegralAdd (whose integrability premises were proved in step 2 for each summand) and
IntegralConstMul. This yields Rraw(f+g)=Rraw(f)+Rraw(g), Rraw(a*f)=a*Rraw(f), and the same
identities for Sraw, by path extensionality. Hence these actual formulas define real linear maps
X→X.

7. Because M>=0, the scalar bound in step 3 lifts by BoundedPathNorm to ||Rraw(f)||<=M*||f|| and
||Sraw(f)||<=M*||f||. Apply BoundedLinearMapConstructor with constant M to each real linear map
from step 6, obtaining R_k,S_k:X→L[R]X without changing their evaluations. Apply OperatorNormBound
with M>=0 and these same input bounds to conclude ||R_k||<=M and ||S_k||<=M. Perform this
construction for every integrable k. Choose these witnesses as a family and set each operator to
zero at nonintegrable kernels; no conclusion will use these exterior values.

8. For t>=0, put F_t(u)=k(u)*f_plus(t-u). Step 2 without the cutoff gives F_t integrable on Ioi 0,
hence on Ioc 0 t by restriction. Since 0<=t, this is interval integrability between 0 and t.
IntegralIndicator with measure mu identifies r(f,t) with integral over Iic t for mu; the
restricted measure is volume.restrict(Ioc 0 t), by measurable restriction intersection.
IntervalIntegralOfLe therefore gives r(f,t)=integral_0^t F_t(u) du.
IntervalReflectionIntegrability with c=t gives integrability of u↦F_t(t-u) between t and 0, and
symmetry gives integrability between 0 and t. This function is exactly k(t-u)*f_plus(u) by
subtraction cancellation. IntervalIntegralReflection with endpoints 0,t and c=t identifies the two
interval integrals. Thus r(f,t)=integral_0^t k(t-u)*f_plus(u) du, and this integrand is absolutely
integrable there. Equal endpoints t=0 produce the zero integral; no value or regularity at k(0) is
assumed.

9. For fixed t, set L_t(u)=Ioi(0).indicator(fun u => k(u)*f_plus(t+u)) u and
J_t(v)=Ioi(t).indicator(fun v => k(v-t)*f_plus(v)) v. IntegrableIndicator and step 2 show L_t is
integrable over all R. Pointwise, J_t(v)=L_t((-t)+v), since 0<(-t)+v is equivalent to t<v;
IntegrableTranslate with shift -t proves J_t integrable. IntegrableIndicator now shows
v↦k(v-t)*f_plus(v) absolutely integrable on Ioi t. Conversely J_t(t+u)=L_t(u) at every u.
IntegralTranslate with f=J_t and shift t gives integral L_t=integral J_t on R. Applying
IntegralIndicator on both sides yields s(f,t)=integral_{v>t} k(v-t)*f_plus(v) dv. All
transformations use total clamped formulas and valid whole-line translation invariance, not
invariance of a half-line restriction.

10. Let k,l be integrable on Ioi 0 and a,b real. Closure of integrability under constant
multiplication and addition makes m(u)=a*k(u)+b*l(u) integrable. For every input f and t,
distribute m(u) times the fixed translated/clamped factor and, for R, distribute the indicator.
IntegralAdd and IntegralConstMul give the evaluation of R_m as a*(R_k f)(t)+b*(R_l f)(t), and
likewise S. All summands are integrable by step 2 applied to each kernel and its scalar multiples.
First use bounded-path extensionality in t and then continuous-linear-map extensionality in f to
obtain R_m=a R_k+b R_l and S_m=a S_k+b S_l. This holds for arbitrary real a,b, including negative
and zero coefficients.

11. If k=l mu-almost everywhere, then for every fixed f,t their products with the translated
factor (and the indicator) are mu-almost everywhere equal. IntegralCongrAE and the two
extensionalities give R_k=R_l and S_k=S_l. If q is nonnegative and integrable for mu with |k|<=q
mu-almost everywhere, both |k| and q are integrable, so IntegralMonoAE gives M(k)<=integral q dmu.
Combine this with step 7 for the requested bounds. Finally, any other continuous linear maps
satisfying the stated evaluation formulas agree on every f and every t with the constructed maps,
so path and map extensionality prove uniqueness. There is no hypothesis about uniform continuity
of f or pointwise continuity of k.
-/
theorem halfLineKernelOperators :
    let H := Ici (0 : ℝ)
    let X := BoundedContinuousFunction H ℝ
    let clamp : ℝ → H := fun s ↦ ⟨max 0 s, le_max_left 0 s⟩
    let Kminus : (ℝ → ℝ) → X → H → ℝ → ℝ := fun k f t u ↦
      (Iic (t : ℝ)).indicator (fun u ↦ k u * f (clamp ((t : ℝ) - u))) u
    let Kplus : (ℝ → ℝ) → X → H → ℝ → ℝ := fun k f t u ↦
      k u * f (clamp ((t : ℝ) + u))
    let Jminus : (ℝ → ℝ) → X → H → ℝ → ℝ := fun k f t s ↦
      k ((t : ℝ) - s) * f (clamp s)
    let Jplus : (ℝ → ℝ) → X → H → ℝ → ℝ := fun k f t s ↦
      k (s - (t : ℝ)) * f (clamp s)
    let M : (ℝ → ℝ) → ℝ := fun k ↦ ∫ u in Ioi (0 : ℝ), |k u|
    ∃ R S : (ℝ → ℝ) → X →L[ℝ] X,
      (∀ k, IntegrableOn k (Ioi 0) → ∀ f t,
        IntegrableOn (Kminus k f t) (Ioi 0) ∧
        IntegrableOn (Kplus k f t) (Ioi 0) ∧
        IntervalIntegrable (Jminus k f t) volume 0 (t : ℝ) ∧
        IntegrableOn (Jplus k f t) (Ioi (t : ℝ))) ∧
      (∀ k, IntegrableOn k (Ioi 0) → ∀ f t,
        R k f t = ∫ u in Ioi (0 : ℝ), Kminus k f t u ∧
        S k f t = ∫ u in Ioi (0 : ℝ), Kplus k f t u ∧
        R k f t = ∫ s in (0 : ℝ)..(t : ℝ), Jminus k f t s ∧
        S k f t = ∫ s in Ioi (t : ℝ), Jplus k f t s) ∧
      (∀ k, IntegrableOn k (Ioi 0) → ‖R k‖ ≤ M k ∧ ‖S k‖ ≤ M k) ∧
      (∀ k l, IntegrableOn k (Ioi 0) → IntegrableOn l (Ioi 0) → ∀ a b : ℝ,
        R (fun u ↦ a * k u + b * l u) = a • R k + b • R l ∧
        S (fun u ↦ a * k u + b * l u) = a • S k + b • S l) ∧
      (∀ k q, IntegrableOn k (Ioi 0) → IntegrableOn q (Ioi 0) →
        (∀ u ∈ Ioi (0 : ℝ), 0 ≤ q u) →
        (∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), |k u| ≤ q u) →
        ‖R k‖ ≤ (∫ u in Ioi (0 : ℝ), q u) ∧
        ‖S k‖ ≤ (∫ u in Ioi (0 : ℝ), q u)) ∧
      (∀ k l, IntegrableOn k (Ioi 0) → IntegrableOn l (Ioi 0) →
        k =ᵐ[volume.restrict (Ioi (0 : ℝ))] l → R k = R l ∧ S k = S l) ∧
      (∀ k, IntegrableOn k (Ioi 0) → ∀ R' S' : X →L[ℝ] X,
        (∀ f t,
          R' f t = ∫ u in Ioi (0 : ℝ), Kminus k f t u ∧
          S' f t = ∫ u in Ioi (0 : ℝ), Kplus k f t u) →
        R' = R k ∧ S' = S k) := by
  classical
  intro H X clamp Kminus Kplus Jminus Jplus M
  let μ := volume.restrict (Ioi (0 : ℝ))
  -- Share the two constructions: true is retarded, false is advanced.
  let W : Bool → X → H → ℝ → ℝ := fun b f t u ↦
    if b then (Iic (t : ℝ)).indicator (fun u ↦ f (clamp ((t : ℝ) - u))) u
    else f (clamp ((t : ℝ) + u))
  let F : Bool → (ℝ → ℝ) → X → H → ℝ → ℝ :=
    fun b k f t u ↦ k u * W b f t u
  have hclamp : Continuous clamp :=
    (continuous_const.max continuous_id).subtype_mk _
  have hWbound (b : Bool) (f : X) (t : H) (u : ℝ) : ‖W b f t u‖ ≤ ‖f‖ :=
    norm_kernel_weight_le clamp f (t : ℝ) u b
  have hWmeas (b : Bool) (f : X) (t : H) : AEStronglyMeasurable (W b f t) μ :=
    aestronglyMeasurable_kernel_weight clamp hclamp f (t : ℝ) b μ
  have hFi (b : Bool) (k : ℝ → ℝ) (hk : Integrable k μ) (f : X) (t : H) :
      Integrable (F b k f t) μ :=
    hk.mul_bdd (hWmeas b f t) (Filter.Eventually.of_forall (hWbound b f t))
  have hFbound (b : Bool) (k : ℝ → ℝ) (f : X) (t : H) (u : ℝ) :
      ‖F b k f t u‖ ≤ |k u| * ‖f‖ := by
    dsimp [F]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hWbound b f t u) (abs_nonneg _)
  have hFc (b : Bool) (k : ℝ → ℝ) (hk : Integrable k μ) (f : X) :
      Continuous (fun t ↦ ∫ u, F b k f t u ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply continuousAt_of_dominated
      (Filter.Eventually.of_forall (fun t ↦ (hFi b k hk f t).aestronglyMeasurable))
      (Filter.Eventually.of_forall (fun t ↦ Filter.Eventually.of_forall (hFbound b k f t)))
      (hk.norm.mul_const ‖f‖)
    -- The moving cutoff is locally constant away from its single null boundary point.
    have hne : ∀ᵐ u ∂μ, u ≠ (t : ℝ) := by
      exact ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [hne] with u hu
    have hc : Continuous (fun t : H ↦ k u * f (clamp ((t : ℝ) - u))) :=
      continuous_const.mul (f.continuous.comp
        (hclamp.comp (continuous_subtypeVal.sub continuous_const)))
    cases b
    · exact (continuous_const.mul (f.continuous.comp
        (hclamp.comp (continuous_subtypeVal.add continuous_const)))).continuousAt
    · rcases lt_or_gt_of_ne hu with hlt | hgt
      · apply hc.continuousAt.congr_of_eventuallyEq
        filter_upwards [continuous_subtypeVal.continuousAt.eventually (lt_mem_nhds hlt)] with t ht
        simp [F, W, Set.indicator_of_mem, ht.le]
      · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [continuous_subtypeVal.continuousAt.eventually (gt_mem_nhds hgt)] with t ht
        simp [F, W, Set.indicator_of_notMem, not_le.mpr ht]
  have hmass (k : ℝ → ℝ) : 0 ≤ M k := integral_nonneg (fun u ↦ abs_nonneg (k u))
  have hrawbound (b : Bool) (k : ℝ → ℝ) (hk : Integrable k μ) (f : X) (t : H) :
      ‖∫ u, F b k f t u ∂μ‖ ≤ M k * ‖f‖ := by
    calc
      _ ≤ ∫ u, |k u| * ‖f‖ ∂μ := norm_integral_le_of_norm_le
        (hk.norm.mul_const _) (Filter.Eventually.of_forall (hFbound b k f t))
      _ = _ := integral_mul_const _ _
  have happ (f g : X) (t : H) : (f + g) t = f t + g t := rfl
  have hsapp (a : ℝ) (f : X) (t : H) : (a • f) t = a * f t := rfl
  have hconstruct (b : Bool) (k : ℝ → ℝ) (hk : Integrable k μ) :
      ∃ T : X →L[ℝ] X, (∀ f t, T f t = ∫ u, F b k f t u ∂μ) ∧ ‖T‖ ≤ M k := by
    let P : X → X := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t ↦ ∫ u, F b k f t u ∂μ) (hFc b k hk f) (M k * ‖f‖) (hrawbound b k hk f)
    have hPa (f g : X) : P (f + g) = P f + P g := by
      apply BoundedContinuousFunction.ext
      intro t
      change (∫ u, F b k (f + g) t u ∂μ) =
        (∫ u, F b k f t u ∂μ) + ∫ u, F b k g t u ∂μ
      rw [← integral_add (hFi b k hk f t) (hFi b k hk g t)]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      cases b <;> by_cases h : u ≤ (t : ℝ) <;>
        simp [F, W, h, happ, mul_add, Set.indicator]
    have hPs (a : ℝ) (f : X) : P (a • f) = a • P f := by
      apply BoundedContinuousFunction.ext
      intro t
      change (∫ u, F b k (a • f) t u ∂μ) = a * ∫ u, F b k f t u ∂μ
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      cases b <;> by_cases h : u ≤ (t : ℝ) <;>
        simp [F, W, h, hsapp, mul_left_comm, Set.indicator]
    let L : X →ₗ[ℝ] X := { toFun := P, map_add' := hPa, map_smul' := hPs }
    have hL (f : X) : ‖L f‖ ≤ M k * ‖f‖ :=
      (BoundedContinuousFunction.norm_le (mul_nonneg (hmass k) (norm_nonneg f))).mpr
        (hrawbound b k hk f)
    let T := L.mkContinuous (M k) hL
    exact ⟨T, fun _ _ ↦ rfl, T.opNorm_le_bound (hmass k) hL⟩
  let T : Bool → (ℝ → ℝ) → X →L[ℝ] X := fun b k ↦
    if hk : Integrable k μ then (hconstruct b k hk).choose else 0
  have hT (b : Bool) (k : ℝ → ℝ) (hk : Integrable k μ) :
      (∀ f t, T b k f t = ∫ u, F b k f t u ∂μ) ∧ ‖T b k‖ ≤ M k := by
    simpa only [T, dite_eq_left hk] using (hconstruct b k hk).choose_spec
  have hminus (k : ℝ → ℝ) (f : X) (t : H) : F true k f t = Kminus k f t := by
    funext u
    by_cases h : u ≤ (t : ℝ) <;> simp [F, W, Kminus, Set.indicator, h]
  have hret (k : ℝ → ℝ) (hk : Integrable k μ) (f : X) (t : H) :
      IntervalIntegrable (Jminus k f t) volume 0 (t : ℝ) ∧
      (∫ u, F true k f t u ∂μ) = ∫ s in (0 : ℝ)..(t : ℝ), Jminus k f t s := by
    let g : ℝ → ℝ := fun u ↦ k u * f (clamp ((t : ℝ) - u))
    have hg : IntegrableOn g (Ioi 0) := hk.mul_bdd
      (f.continuous.comp (hclamp.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u ↦ f.norm_coe_le_norm _))
    rw [hminus]
    simpa [μ, Kminus, Jminus, g] using retarded_kernel_reflection t.property g hg
  have hadv (k : ℝ → ℝ) (hk : Integrable k μ) (f : X) (t : H) :
      IntegrableOn (Jplus k f t) (Ioi (t : ℝ)) ∧
      (∫ u, F false k f t u ∂μ) = ∫ s in Ioi (t : ℝ), Jplus k f t s := by
    simpa [μ, F, W, Jplus, sub_eq_neg_add] using
      advanced_kernel_translation (t : ℝ) (F false k f t) (hFi false k hk f t)
  have hlin (c : Bool) (k l : ℝ → ℝ) (hk : Integrable k μ) (hl : Integrable l μ)
      (a b : ℝ) : T c (fun u ↦ a * k u + b * l u) = a • T c k + b • T c l := by
    apply ContinuousLinearMap.ext
    intro f
    apply BoundedContinuousFunction.ext
    intro t
    change T c (fun u ↦ a * k u + b * l u) f t = a * T c k f t + b * T c l f t
    rw [(hT c (fun u ↦ a * k u + b * l u) ((hk.const_mul a).add (hl.const_mul b))).1,
      (hT c k hk).1, (hT c l hl).1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hFi c k hk f t).const_mul a) ((hFi c l hl f t).const_mul b)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u ↦ by dsimp [F]; ring)
  have hae (c : Bool) (k l : ℝ → ℝ) (hk : Integrable k μ) (hl : Integrable l μ)
      (h : k =ᵐ[μ] l) : T c k = T c l := by
    apply ContinuousLinearMap.ext
    intro f
    apply BoundedContinuousFunction.ext
    intro t
    rw [(hT c k hk).1, (hT c l hl).1]
    apply integral_congr_ae
    filter_upwards [h] with u hu
    simp only [F, hu]
  refine ⟨T true, T false, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk f t
    exact ⟨hminus k f t ▸ hFi true k hk f t, hFi false k hk f t,
      (hret k hk f t).1, (hadv k hk f t).1⟩
  · intro k hk f t
    exact ⟨by simpa only [hminus] using (hT true k hk).1 f t,
      (hT false k hk).1 f t,
      ((hT true k hk).1 f t).trans (hret k hk f t).2,
      ((hT false k hk).1 f t).trans (hadv k hk f t).2⟩
  · intro k hk
    exact ⟨(hT true k hk).2, (hT false k hk).2⟩
  · intro k l hk hl a b
    exact ⟨hlin true k l hk hl a b, hlin false k l hk hl a b⟩
  · intro k q hk hq _ hdom
    have hm : M k ≤ ∫ u in Ioi (0 : ℝ), q u := integral_mono_ae hk.norm hq hdom
    exact ⟨(hT true k hk).2.trans hm, (hT false k hk).2.trans hm⟩
  · intro k l hk hl h
    exact ⟨hae true k l hk hl h, hae false k l hk hl h⟩
  · intro k hk R' S' he
    constructor
    · apply ContinuousLinearMap.ext
      intro f
      apply BoundedContinuousFunction.ext
      intro t
      rw [(he f t).1, (hT true k hk).1, hminus]
    · apply ContinuousLinearMap.ext
      intro f
      apply BoundedContinuousFunction.ext
      intro t
      exact (he f t).2.trans ((hT false k hk).1 f t).symm

end Hilbert16
