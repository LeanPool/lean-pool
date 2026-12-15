/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import LeanPool.Hilbert16.Proof.Geometry.EmbeddedOrbitCoordinate
public import LeanPool.Hilbert16.Proof.Analysis.PositiveSpeedClock
public import LeanPool.Hilbert16.Proof.Geometry.CofactorNormalEigenvalue

/-!
# Scalar arc speed, the original orbit clock and endpoint cofactors

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–213,
and §2.3, lines 243–249; DAG node `G06B_ArcCofactorReduction`.

The reduction retains the supplied `ConnectionData.gamma` and its time normalization.
The speed is smooth across the endpoints, while the inverse time coordinate is smooth
only on the open arc. The cofactor at either saddle is the transverse eigenvalue.
The distance limits use the exact Euclidean coordinate length, expressed as local
arithmetic data, without replacing the norm on the existing plane.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff
open Hilbert16Target (Plane)

namespace Hilbert16.Melnikov.ConnectionData

variable {I : Type*} [Fintype I]

/-- Reduce the actual reference orbit to a positive scalar speed on its regular arc.

Source: §2.2, lines 205–213, and §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This is DAG node `G06B_ArcCofactorReduction`.

`N` is an open neighborhood of the closed arc parameter interval, inside the existing
`arcDomain`. All displayed functions are total, but smoothness and geometric identities
are restricted to their stated domains. In particular, `X0(c(s)) = a(s)c'(s)` is asserted
only on `[0,1]`. The quotient for `a` is its smooth extension on `N`; it does not assert
that the extended curve is invariant outside the closed interval.

`θ` parametrizes the given orbit in arc coordinates, and `τ` is its inverse clock.
The primitive for `τ` starts at `θ(0)`, which need not be `1/2`. No time shift or
replacement trajectory is permitted by the inverse identities. The incoming inward
coordinate is `1-θ(t)`, with velocity `-a(θ(t))`. Its speed as a function of the inward
coordinate is `r ↦ -a(1-r)`, whose derivative at zero is `-μ₊`.

The local abbreviation `euc` is `sqrt(Σᵢ vᵢ²)`, the Euclidean length. It is not the
default sup norm on `Plane`. Both distance ratios tend to a strictly positive value,
which gives comparability with endpoint distance. The perturbation index may be empty;
there are no additional nonresonance or uniform saddle-ratio hypotheses.

Proof (to be formalized, following the nine steps of the DAG node):

1. Apply `G06B_EmbeddedOrbitCoordinate` to `D.domain`, `D.arcDomain`, the supplied
   curve `c`, field `X0` and actual orbit `γ`. The continuous inverse of the compact
   embedded arc gives the coordinate `θ`. Locally a component of `c` has nonzero
   derivative, so its local inverse agrees with this coordinate and makes `θ` C¹.
   The field equation and the chain rule identify `θ' = a ∘ θ`, with `a` equal to
   the displayed dot-product quotient on an open neighborhood `N`. The denominator
   is positive there. This supplies the smooth speed, its zero endpoint values,
   the field identity on `[0,1]` and nonvanishing of `a` on `(0,1)`.

2. Differentiate the field identity at each endpoint. Its two sides are smooth on
   a neighborhood, but their equality is only on `[0,1]`. Restrict their derivatives
   to this interval and use `uniqueDiffOn_Icc_zero_one` to compare them at the endpoints.
   Since `a(e)=0`, the chain/product rules give
   `DX0(c(e))[c'(e)] = a'(e)c'(e)`. Comparing with the stored tangent eigenvector
   equations and cancelling the nonzero tangent gives `a'(0)=λ₋` and `a'(1)=-μ₊`.
   This uses no tangency identity outside the closed arc.

3. `HasDerivAt.tendsto_slope_zero_right` at zero gives `a(r)/r → λ₋ > 0`.
   Thus `a` is positive immediately to the right of zero. If it were negative at
   any other point of `(0,1)`, continuity and the intermediate value theorem would
   give an interior zero, contradicting step 1. Hence `a>0` on the whole open arc.

4. Apply `G06B_PositiveSpeedClock` to `a` and `θ`. The given derivative and its
   positivity make `θ` strictly increasing. Define `τ(s)=∫_{θ(0)}^s 1/a(u) du`.
   Every integration segment lies compactly inside `(0,1)`, and the fundamental
   theorem gives `τ'=1/a`. This derivative is smooth, so `τ` is smooth there.
   The derivative of `τ(θ(t))-t` is zero and its value at zero is zero; hence
   `τ(θ(t))=t`. Surjectivity of `θ` onto `(0,1)` gives the other inverse identity
   and the image of `τ`. Induction on finite derivative order using `θ'=a ∘ θ`
   makes `θ` smooth. Monotonicity and the two full ranges give all four endpoint
   limits. Composing `γ=c ∘ θ` with `τ` gives `γ(τ(s))=c(s)`.

5. Differentiate `F(c(s))=0` on the same closed interval, again using uniqueness
   of within-interval derivatives at both endpoints. Thus `dF(c(e))[c'(e)]=0`.
   Both the covector `dF(c(e))` and the tangent `c'(e)` are nonzero by the record's
   regularity assumptions. No smoothness across two different edges is used.

6. Apply `G06B_CofactorNormalEigenvalue` at the source endpoint with tangent
   eigenvalue `λ₋` and other eigenvalue `-μ₋`. The positivity assumptions make them
   distinct. Differentiating `dF(X0)=KF` at the equilibrium gives
   `dF ∘ DX0 = K dF`: the other two product-rule terms vanish because `X0=0` and
   `F=0`. In dimension two, the kernel of `dF` is the tangent line, so a nonzero
   eigenvector for the other eigenvalue is outside that kernel. Applying the
   covector identity to it gives `K(c(0))=-μ₋`. At the target endpoint use tangent
   eigenvalue `-μ₊` and other eigenvalue `λ₊` to get `K(c(1))=λ₊`.

7. Differentiate `1-θ(t)` in the original time to get `-a(θ(t))`. For the inward
   speed `aPlus(r)=-a(1-r)`, the two minus signs in the scalar chain rule give
   `aPlus'(0)=a'(1)=-μ₊`. The source inward speed is simply `a`, with derivative
   `λ₋` at zero. These are signed velocities before any absolute value is taken.

8. Apply the right-side slope limit to `c` at zero and to `r ↦ c(1-r)` at zero.
   The vector limits are `c'(0)` and `-c'(1)`. The function `euc` is continuous by
   finite sums, coordinate continuity and continuity of square root. Its positive
   homogeneity identifies the norms of the difference quotients with the displayed
   distance ratios for `r>0`. Its value on each nonzero endpoint tangent is strictly
   positive, and `euc(-v)=euc(v)`, giving the target limit as written.

9. Retain the same witnesses `N,a,θ,τ` throughout. The speed, clock, cofactor,
   inward-velocity and Euclidean-distance conclusions are all about these fixed
   functions and the original reference data. No parameter-dependent separatrix
   theorem or conclusion about perturbed hits is used.
-/
theorem arcCofactorReduction (D : Hilbert16.Melnikov.ConnectionData I) :
    let euc : Plane → ℝ := fun v ↦ Real.sqrt (∑ j : Fin 2, v j ^ 2)
    ∃ (N : Set ℝ) (a θ τ : ℝ → ℝ),
      (IsOpen N ∧ Icc (0 : ℝ) 1 ⊆ N ∧ N ⊆ D.arcDomain ∧ ContDiffOn ℝ ∞ a N) ∧
      (∀ s ∈ N, a s =
        (∑ j : Fin 2, D.X0 (D.curve s) j * (deriv D.curve s) j) /
          (∑ j : Fin 2, (deriv D.curve s) j ^ 2)) ∧
      ((∀ s ∈ Ioo 0 1, 0 < a s) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, D.X0 (D.curve s) = a s • deriv D.curve s) ∧
        a 0 = 0 ∧ a 1 = 0 ∧
        HasDerivAt a D.lambdaMinus 0 ∧ HasDerivAt a (-D.muPlus) 1) ∧
      (ContDiff ℝ ∞ θ ∧ ContDiffOn ℝ ∞ τ (Ioo 0 1) ∧
        StrictMono θ ∧ StrictMonoOn τ (Ioo 0 1) ∧
        range θ = Ioo 0 1 ∧ τ '' Ioo 0 1 = univ ∧
        (∀ t, D.gamma t = D.curve (θ t)) ∧
        (∀ t, τ (θ t) = t) ∧
        (∀ s ∈ Ioo 0 1, θ (τ s) = s ∧ D.gamma (τ s) = D.curve s) ∧
        (∀ t, HasDerivAt θ (a (θ t)) t) ∧
        (∀ s ∈ Ioo 0 1, HasDerivAt τ (a s)⁻¹ s) ∧
        (∀ s ∈ Ioo 0 1, τ s = ∫ u in θ 0..s, (a u)⁻¹) ∧
        Tendsto θ atBot (𝓝 0) ∧ Tendsto θ atTop (𝓝 1) ∧
        Tendsto τ (𝓝[>] 0) atBot ∧ Tendsto τ (𝓝[<] 1) atTop) ∧
      (D.K (D.curve 0) = -D.muMinus ∧ D.K (D.curve 1) = D.lambdaPlus) ∧
      ((∀ t, HasDerivAt (fun u ↦ 1 - θ u) (-a (θ t)) t) ∧
        HasDerivAt (fun r ↦ -a (1 - r)) (-D.muPlus) 0) ∧
      (0 < euc (deriv D.curve 0) ∧ 0 < euc (deriv D.curve 1) ∧
        Tendsto (fun r ↦ euc (D.curve r - D.curve 0) / r)
          (𝓝[>] 0) (𝓝 (euc (deriv D.curve 0))) ∧
        Tendsto (fun r ↦ euc (D.curve (1 - r) - D.curve 1) / r)
          (𝓝[>] 0) (𝓝 (euc (deriv D.curve 1)))) := by
  classical
  dsimp only
  let euc : Plane → ℝ := fun v ↦ Real.sqrt (∑ j : Fin 2, v j ^ 2)
  obtain ⟨N, a, θ, hN, hquot, ⟨ha0, ha1, hane, htan⟩,
    hθc, hθi, hθrange, hγθ, hθd, hθbot, hθtop⟩ :=
    Hilbert16.embeddedOrbitCoordinate D.domain D.arcDomain D.curve D.X0 D.gamma
      D.domain_open D.arcDomain_open D.interval_subset_arcDomain D.curve_smooth
      D.curve_mem_domain D.curve_injective D.curve_regular D.X0_smooth
      D.X0_minus D.X0_plus D.gamma_integralCurve D.gamma_injective
      D.gamma_range D.gamma_regular D.gamma_atBot D.gamma_atTop
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hca (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ D.curve s :=
    D.curve_smooth.contDiffAt (D.arcDomain_open.mem_nhds (D.interval_subset_arcDomain hs))
  have haa (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ a s :=
    hN.2.2.2.contDiffAt (hN.1.mem_nhds (hN.2.1 hs))
  have hpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : D.curve s ∈ D.domain :=
    D.curve_mem_domain s (D.interval_subset_arcDomain hs)
  -- Compare ambient derivatives after restricting the tangency identity to the closed arc.
  have hjet (s rate : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (haz : a s = 0)
      (hrate : fderiv ℝ D.X0 (D.curve s) (deriv D.curve s) = rate • deriv D.curve s) :
      HasDerivAt a rate s := by
    have hcd := (hca s hs).differentiableAt (by simp)
    have had := (haa s hs).differentiableAt (by simp)
    have hvd := ((D.curve_smooth.deriv_of_isOpen D.arcDomain_open
      (m := ∞) (by simp)).contDiffAt
        (D.arcDomain_open.mem_nhds (D.interval_subset_arcDomain hs))).differentiableAt
          (by simp)
    have hXd := (D.X0_smooth.contDiffAt
      (D.domain_open.mem_nhds (hpoint s hs))).differentiableAt (by simp)
    have hleft := hXd.hasFDerivAt.comp_hasDerivAt s hcd.hasDerivAt
    have hright := had.hasDerivAt.smul hvd.hasDerivAt
    have hsame := hleft.hasDerivWithinAt.congr_of_mem (fun r hr ↦ (htan r hr).symm) hs
    have heq := (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ hsame
      hright.hasDerivWithinAt
    have hcoeff : rate = deriv a s := by
      apply smul_left_injective ℝ (D.curve_regular s hs)
      simpa only [hrate, haz, zero_smul, zero_add] using heq
    simpa only [← hcoeff] using had.hasDerivAt
  have had0 := hjet 0 D.lambdaMinus h0 ha0 D.tangent_minus
  have had1 := hjet 1 (-D.muPlus) h1 ha1 D.tangent_plus
  -- The given endpoint orientation and injectivity force theta to increase.
  have hθmem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := hθrange ▸ mem_range_self t
  have hmono : StrictMono θ := (hθc.continuous.strictMono_of_inj hθi).resolve_right (by
    intro hanti
    exact (not_le_of_gt (hθmem 0).1) (hanti.antitone.ge_of_tendsto hθbot 0))
  have hapos (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < a s := by
    obtain ⟨t, ht⟩ := (show s ∈ range θ from hθrange.symm ▸ hs)
    have hnonneg := (hθd t).nonneg_of_monotone hmono.monotone
    rw [ht] at hnonneg
    exact lt_of_le_of_ne hnonneg (hane s hs).symm
  let τ : ℝ → ℝ := fun s ↦ ∫ u in θ 0..s, (a u)⁻¹
  obtain ⟨hθsmooth, hτsmooth, hθmono, hτmono, hτd, hτθ, hθτ, hτrange,
    hθbot', hθtop', hτbot, hτtop⟩ := Hilbert16.positiveSpeedClock a θ
      (hN.2.2.2.mono (fun _ hs ↦ hN.2.1 (Ioo_subset_Icc_self hs))) hapos hθrange hθd
  -- The level-set equation supplies the normal covector's kernel at both endpoints.
  have hkernel (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ D.F (D.curve s) (deriv D.curve s) = 0 := by
    have hFd := (D.F_smooth.contDiffAt
      (D.domain_open.mem_nhds (hpoint s hs))).differentiableAt (by simp)
    have hcd := (hca s hs).differentiableAt (by simp)
    have hd := hFd.hasFDerivAt.comp_hasDerivAt s hcd.hasDerivAt
    have hz := hd.hasDerivWithinAt.congr_of_mem (fun r hr ↦ (D.F_zero r hr).symm) hs
    exact (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ hz
      (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt
  have hK0 : D.K (D.curve 0) = -D.muMinus :=
    (Hilbert16.Melnikov.cofactorNormalEigenvalue D.F D.X0 D.K
      D.domain_open (hpoint 0 h0) (D.F_smooth.of_le (by simp))
      (D.X0_smooth.of_le (by simp)) (D.K_smooth.of_le (by simp))
      D.X0_minus (D.F_zero 0 h0) (D.F_regular 0 h0) D.cofactor_identity
      (D.curve_regular 0 h0) (hkernel 0 h0) D.tangent_minus
      (by linarith [D.lambdaMinus_pos, D.muMinus_pos]) D.normal_minus).2
  have hK1 : D.K (D.curve 1) = D.lambdaPlus :=
    (Hilbert16.Melnikov.cofactorNormalEigenvalue D.F D.X0 D.K
      D.domain_open (hpoint 1 h1) (D.F_smooth.of_le (by simp))
      (D.X0_smooth.of_le (by simp)) (D.K_smooth.of_le (by simp))
      D.X0_plus (D.F_zero 1 h1) (D.F_regular 1 h1) D.cofactor_identity
      (D.curve_regular 1 h1) (hkernel 1 h1) D.tangent_plus
      (by linarith [D.lambdaPlus_pos, D.muPlus_pos]) D.normal_plus).2
  have hreflect : HasDerivAt (fun r ↦ -a (1 - r)) (-D.muPlus) 0 := by
    have hi : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    simpa only [Function.comp_def, Pi.neg_apply, mul_neg, mul_one, neg_neg] using!
      (had1.comp_of_eq 0 hi (by norm_num)).neg
  -- Work with the exact coordinate-square length, not the Pi-space norm.
  have heuc : Continuous euc := by
    dsimp [euc]
    fun_prop
  have heucpos (v : Plane) (hv : v ≠ 0) : 0 < euc v := by
    apply Real.sqrt_pos.2
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    exact (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j))).2
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have heucsmul (r : ℝ) (hr : 0 ≤ r) (v : Plane) : euc (r • v) = r * euc v := by
    dsimp [euc]
    simp only [mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  have heucneg (v : Plane) : euc (-v) = euc v := by
    simp [euc]
  have hc0 := ((hca 0 h0).differentiableAt (by simp)).hasDerivAt
  have hc1 := ((hca 1 h1).differentiableAt (by simp)).hasDerivAt
  have hlim0 : Tendsto (fun r ↦ euc (D.curve r - D.curve 0) / r)
      (𝓝[>] 0) (𝓝 (euc (deriv D.curve 0))) := by
    have h := heuc.continuousAt.tendsto.comp hc0.tendsto_slope_zero_right
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp only [Function.comp_def]
    rw [zero_add, heucsmul r⁻¹ (inv_nonneg.mpr (le_of_lt hr))]
    simp [div_eq_mul_inv, mul_comm]
  have hcin : HasDerivAt (fun r ↦ D.curve (1 - r)) (-deriv D.curve 1) 0 := by
    have hi : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    simpa only [Function.comp_def, neg_one_smul] using hc1.scomp_of_eq 0 hi (by norm_num)
  have hlim1 : Tendsto (fun r ↦ euc (D.curve (1 - r) - D.curve 1) / r)
      (𝓝[>] 0) (𝓝 (euc (deriv D.curve 1))) := by
    have h := heuc.continuousAt.tendsto.comp hcin.tendsto_slope_zero_right
    rw [heucneg] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp only [Function.comp_def]
    rw [zero_add, sub_zero, heucsmul r⁻¹ (inv_nonneg.mpr (le_of_lt hr))]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨N, a, θ, τ, hN, hquot, ⟨hapos, htan, ha0, ha1, had0, had1⟩,
    ?_, ⟨hK0, hK1⟩, ?_, ?_⟩
  · refine ⟨hθsmooth, hτsmooth, hθmono, hτmono, hθrange, hτrange, hγθ, hτθ,
      ?_, hθd, hτd, (fun _ _ ↦ rfl), hθbot', hθtop', hτbot, hτtop⟩
    intro s hs
    exact ⟨hθτ s hs, (hγθ (τ s)).trans (congrArg D.curve (hθτ s hs))⟩
  · exact ⟨fun t ↦ by simpa using (hθd t).const_sub 1, hreflect⟩
  · exact ⟨heucpos _ (D.curve_regular 0 h0), heucpos _ (D.curve_regular 1 h1),
      hlim0, hlim1⟩

end Hilbert16.Melnikov.ConnectionData
