/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Analysis.EmbeddedArcCoordinate

/-!
# The scalar speed and coordinate of a specified embedded orbit

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213,
and §2.3, lines 243–249; DAG node `G06B_EmbeddedOrbitCoordinate`.

This expands the coordinate extraction implicit in the source's regular edge and
endpoint-time discussion. The orbit and its original time are supplied. The speed
and the differentiable arc coordinate are conclusions, with the speed given by
an explicit sum of coordinate products on an open neighborhood of the closed arc.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff
open Hilbert16Target (Plane)

namespace Hilbert16

/-- Extract the smooth scalar speed and a C¹ arc coordinate of the actual orbit `γ`.

Source: §2.2, lines 209–213, and §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
This is DAG node `G06B_EmbeddedOrbitCoordinate`.

The curve extends smoothly to the open parameter domain `A`, but injectivity and
regularity are required only on `[0,1]`. The field is smooth only on `U`. The open
neighborhood `N` lies in `A`, and the tangency identity is asserted only on `[0,1]`.
The functions `a` and `θ` are total functions with assertions on the displayed
domains. The quotient uses the two coordinates of `Plane`, without treating its
default norm as Euclidean. No speed, positive orientation, tangent eigenvalue,
cofactor or inverse clock is an additional input.

The identities use the supplied `γ` at the same time `t`. In particular, there is
no normalization of `θ 0` and no replacement trajectory with an arbitrary time shift.

Proof (to be formalized, following the ten steps of the DAG node):

1. The global integral-curve equation gives `HasDerivAt γ (V (γ t)) t` for every
   real `t`, hence differentiability and continuity of `γ`. Its image lies in `U`.
   Continuity of `V` on `U` makes `V ∘ γ` continuous, and the ODE identifies this
   function with `deriv γ`. Apply `M_G14C_CurveSmoothSucc` at order zero with
   codomain `Plane` to obtain C¹ regularity of `γ` and thus of each coordinate.

2. Apply the proved `G11D_EmbeddedArcCoordinate` to `c` on `[0,1]` and this `γ`.
   Smoothness of `c` supplies its continuity there. The remaining hypotheses are
   the given injectivity, open-arc range and negative-time limit. Obtain a continuous
   strictly increasing `θ`, with range `(0,1)` and `c (θ t) = γ t` for every `t`.
   Its injectivity follows from strict increase; only injectivity is required here.

3. Restrict `c` to the compact subtype `[0,1]`. By `M_G08_CompactEmbedding` it is
   an embedding into the Hausdorff plane. Lift `θ` to that subtype. The embedding's
   `tendsto_nhds_iff` transfers the two given limits of `γ` to the subtype endpoints
   zero and one. Composition with the continuous subtype inclusion gives both
   asserted real endpoint limits of `θ`.

4. Put `v(s) = deriv c s` and `B(s) = ∑ j, v(s) j ^ 2`. Apply
   `M_C11_ContDiffFrechetDerivative` on the open set `A` at input and output order
   infinity, then `M_C11_ContDiffCLMEvaluation` at the constant scalar one. Since
   `deriv c s = fderiv ℝ c s 1`, the function `v` is smooth on `A`. Coordinate
   squares and their finite sum make `B` smooth there. Define
   `N = A ∩ {s | 0 < B(s)}`. Relative continuity on the open set `A` makes `N` open.
   A nonzero vector has a nonzero coordinate, whose square is positive, so regularity
   gives `B(s) > 0` on `[0,1]`. Thus `[0,1] ⊆ N ⊆ A`.

5. Define the total function `P(s) = ∑ j, V(c(s)) j * v(s) j` and `a(s) = P(s)/B(s)`.
   By `M_C11_ContDiffComposition`, the map `V ∘ c` is smooth on `A`; products and
   finite sums make `P` smooth there. Restrict to `N` and use
   `M_G09A1_SmoothReciprocal` at order infinity, since `B` is positive on `N`.
   Multiplication gives smoothness of `a` on `N` and its exact quotient formula.
   The total division convention outside `N` has no asserted geometric meaning.

6. Fix `t₀` and put `s₀ = θ t₀`. Choose a coordinate `j` with `v(s₀) j ≠ 0` and
   set `f(s) = c(s) j`. This function is C¹ near `s₀`, and its derivative there is
   the nonzero scalar `v(s₀) j`. Multiplication by that scalar is a continuous
   linear equivalence, so `M_G11_C1InverseChartSource` gives a local inverse chart
   with `s₀` in its open source. Its inverse `g` is C¹ at `f(s₀)` by
   `M_G11_C1LocalInverseRegularity`; its left inverse identity holds on the source.

7. Continuity of `θ` keeps `θ t` in that chart source on an open neighborhood of
   `t₀`. There `γ(t) j = f(θ t)` and hence `g(γ(t) j) = θ t`. The left side is C¹
   at `t₀` by composition. `M_G14A_ContDiffGermCongruence` transfers regularity
   through this neighborhood equality; `M_G14A_ContDiffPointwise` then gives
   global C¹ regularity of `θ`. The coordinate and chart may depend on `t₀`;
   no coordinate of `c` is required to be globally injective.

8. Differentiate `γ(t) j = c(θ t) j` for each coordinate, using
   `C08_ScalarChainRule` and the actual ODE. Uniqueness of derivatives gives
   `V(c(θ t)) j = deriv θ t * v(θ t) j`. Multiply by `v(θ t) j` and sum to get
   `P(θ t) = deriv θ t * B(θ t)`. Divide by the positive denominator to obtain
   `deriv θ t = a(θ t)`. Together with differentiability of `θ`, this gives the
   asserted `HasDerivAt`, as well as tangency along the orbit.

9. Surjectivity of `θ` onto `(0,1)` transfers tangency to every interior parameter.
   If `a(s)` vanished there, tangency would give `V(γ(t)) = 0` at a preimage time,
   contradicting the given nonvanishing. At each endpoint `e`, `V(c(e)) = 0`
   makes `P(e) = 0`, so `a(e) = 0`. Tangency holds there as `0 = 0 • v(e)`.
   Splitting `[0,1]` into its endpoints and interior proves the full closed-arc
   identity, without claiming invariance of the extension outside that interval.

10. Use the same `N`, explicit quotient `a` and coordinate `θ` throughout. Steps
    2–3 give the range, injectivity, orbit identity and endpoint limits; steps 4–5
    give the neighborhood and smooth speed; steps 7–9 give the differentiability,
    velocity, endpoint values and nonvanishing. No further input is required.
-/
theorem embeddedOrbitCoordinate (U : Set Plane) (A : Set ℝ)
    (c : ℝ → Plane) (V : Plane → Plane) (γ : ℝ → Plane)
    (hU : IsOpen U) (hA : IsOpen A) (hJA : Icc (0 : ℝ) 1 ⊆ A)
    (hc : ContDiffOn ℝ ∞ c A) (hcU : MapsTo c A U)
    (hci : InjOn c (Icc (0 : ℝ) 1))
    (hcr : ∀ s ∈ Icc (0 : ℝ) 1, deriv c s ≠ 0)
    (hV : ContDiffOn ℝ ∞ V U) (hV0 : V (c 0) = 0) (hV1 : V (c 1) = 0)
    (hγ : IsIntegralCurve γ (fun _ ↦ V)) (hγi : Function.Injective γ)
    (hγrange : range γ = c '' Ioo (0 : ℝ) 1) (hγr : ∀ t, V (γ t) ≠ 0)
    (hγbot : Tendsto γ atBot (𝓝 (c 0))) (hγtop : Tendsto γ atTop (𝓝 (c 1))) :
    ∃ (N : Set ℝ) (a θ : ℝ → ℝ),
      (IsOpen N ∧ Icc (0 : ℝ) 1 ⊆ N ∧ N ⊆ A ∧ ContDiffOn ℝ ∞ a N) ∧
      (∀ s ∈ N, a s =
        (∑ j : Fin 2, V (c s) j * (deriv c s) j) /
          (∑ j : Fin 2, (deriv c s) j ^ 2)) ∧
      (a 0 = 0 ∧ a 1 = 0 ∧ (∀ s ∈ Ioo (0 : ℝ) 1, a s ≠ 0) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, V (c s) = a s • deriv c s)) ∧
      (ContDiff ℝ 1 θ ∧ Function.Injective θ ∧ range θ = Ioo (0 : ℝ) 1 ∧
        (∀ t, γ t = c (θ t)) ∧ (∀ t, HasDerivAt θ (a (θ t)) t) ∧
        Tendsto θ atBot (𝓝 0) ∧ Tendsto θ atTop (𝓝 1)) := by
  classical
  have hγcont : Continuous γ := hγ.continuous
  have hγU (t : ℝ) : γ t ∈ U := by
    obtain ⟨s, hs, heq⟩ := (show γ t ∈ c '' Ioo (0 : ℝ) 1 from
      hγrange ▸ mem_range_self t)
    rw [← heq]
    exact hcU (hJA (Ioo_subset_Icc_self hs))
  have hγsmooth : ContDiff ℝ 1 γ := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hγ t).differentiableAt, by simp, ?_⟩
    rw [contDiff_zero]
    have heq : deriv γ = V ∘ γ := funext fun t ↦ (hγ t).deriv
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun t ↦
      (hV.continuousOn.continuousAt (hU.mem_nhds (hγU t))).comp hγcont.continuousAt
  have hccont : ContinuousOn c (Icc (0 : ℝ) 1) := hc.continuousOn.mono hJA
  obtain ⟨θ, hθcont, hθmono, hθrange, hcθ⟩ :=
    embeddedArcCoordinate c hccont hci γ hγcont hγi hγrange hγbot
  have hθmem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := hθrange ▸ mem_range_self t
  have hθA (t : ℝ) : θ t ∈ A := hJA (Ioo_subset_Icc_self (hθmem t))
  -- The closed arc embedding also transfers the endpoint limits.
  have hemb := (hccont.domRestrict.isClosedEmbedding hci.injective).isEmbedding
  let η : ℝ → Icc (0 : ℝ) 1 := fun t ↦ ⟨θ t, Ioo_subset_Icc_self (hθmem t)⟩
  have hηbot : Tendsto η atBot (𝓝 (⟨0, by constructor <;> norm_num⟩ : Icc (0 : ℝ) 1)) :=
    hemb.tendsto_nhds_iff.mpr (by
      simpa only [Function.comp_def, domRestrict_apply, η, hcθ] using hγbot)
  have hηtop : Tendsto η atTop (𝓝 (⟨1, by constructor <;> norm_num⟩ : Icc (0 : ℝ) 1)) :=
    hemb.tendsto_nhds_iff.mpr (by
      simpa only [Function.comp_def, domRestrict_apply, η, hcθ] using hγtop)
  have hθbot : Tendsto θ atBot (𝓝 (0 : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hηbot
  have hθtop : Tendsto θ atTop (𝓝 (1 : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hηtop
  -- A nonzero tangent makes the explicit squared-coordinate denominator positive.
  have hv : ContDiffOn ℝ ∞ (deriv c) A := by
    exact (hc.fderiv_of_isOpen hA (m := ∞) (by simp)).clm_apply
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) A)
  let B : ℝ → ℝ := fun s ↦ ∑ j : Fin 2, (deriv c s) j ^ 2
  have hB : ContDiffOn ℝ ∞ B A :=
    ContDiffOn.sum fun j _ ↦ ((contDiffOn_pi.mp hv) j).pow 2
  have hBpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < B s := by
    obtain ⟨j, hj⟩ : ∃ j, deriv c s j ≠ 0 := by
      by_contra! h
      exact hcr s hs (funext h)
    exact (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ sq_nonneg (deriv c s j))).2
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  let N : Set ℝ := A ∩ B ⁻¹' Ioi 0
  have hNopen : IsOpen N := hB.continuousOn.isOpen_inter_preimage hA isOpen_Ioi
  have hJN : Icc (0 : ℝ) 1 ⊆ N := fun s hs ↦ ⟨hJA hs, hBpos s hs⟩
  have hBN (s : ℝ) (hs : s ∈ N) : B s ≠ 0 := ne_of_gt hs.2
  let P : ℝ → ℝ := fun s ↦ ∑ j : Fin 2, V (c s) j * deriv c s j
  let a : ℝ → ℝ := fun s ↦ P s / B s
  have hVc : ContDiffOn ℝ ∞ (fun s ↦ V (c s)) A := hV.comp hc hcU
  have hP : ContDiffOn ℝ ∞ P A :=
    ContDiffOn.sum fun j _ ↦ ((contDiffOn_pi.mp hVc) j).mul ((contDiffOn_pi.mp hv) j)
  have hasmooth : ContDiffOn ℝ ∞ a N := by
    simpa only [a, div_eq_mul_inv] using!
      (hP.mono inter_subset_left).mul ((hB.mono inter_subset_left).inv hBN)
  -- At each time, identify theta with a scalar component's C1 local inverse.
  have hθsmooth : ContDiff ℝ 1 θ := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hcs := hc.contDiffAt (hA.mem_nhds (hθA t))
    have hcd := hcs.differentiableAt (by simp)
    obtain ⟨j, hj⟩ : ∃ j, deriv c (θ t) j ≠ 0 := by
      by_contra! h
      exact hcr (θ t) (Ioo_subset_Icc_self (hθmem t)) (funext h)
    let f : ℝ → ℝ := fun s ↦ c s j
    have hfs : ContDiffAt ℝ 1 f (θ t) :=
      ((contDiffAt_pi.mp hcs) j).of_le (by simp)
    let pr : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hfd : HasDerivAt f (deriv c (θ t) j) (θ t) :=
      pr.hasFDerivAt.comp_hasDerivAt (θ t) hcd.hasDerivAt
    let hd := hfd.hasFDerivAt_equiv hj
    let e := hfs.toOpenPartialHomeomorph f hd (by norm_num)
    let g := hfs.localInverse hd (by norm_num)
    have hsource : θ t ∈ e.source := hfs.mem_toOpenPartialHomeomorph_source hd (by norm_num)
    have hgs : ContDiffAt ℝ 1 g (f (θ t)) := hfs.to_localInverse hd (by norm_num)
    have hlocal : (fun u ↦ g (γ u j)) =ᶠ[𝓝 t] θ := by
      filter_upwards [hθcont.continuousAt.eventually (e.open_source.mem_nhds hsource)]
        with u hu
      have hleft : g (f (θ u)) = θ u := e.left_inv hu
      simpa only [f, hcθ u] using hleft
    have hγj : ContDiffAt ℝ 1 (fun u ↦ γ u j) t :=
      (contDiffAt_pi.mp hγsmooth.contDiffAt) j
    have hbase : γ t j = f (θ t) := (congrFun (hcθ t) j).symm
    rw [← hbase] at hgs
    exact (hgs.comp t hγj).congr_of_eventuallyEq hlocal.symm
  -- The actual ODE fixes the scalar factor, with no change of orbit or time.
  have hvelocity (t : ℝ) : V (c (θ t)) = deriv θ t • deriv c (θ t) := by
    have hcd := (hc.contDiffAt (hA.mem_nhds (hθA t))).differentiableAt (by simp)
    have htd := (hθsmooth.differentiable (by norm_num)) t
    ext j
    let pr : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hcdj : HasDerivAt (fun s ↦ c s j) (deriv c (θ t) j) (θ t) :=
      pr.hasFDerivAt.comp_hasDerivAt (θ t) hcd.hasDerivAt
    have hγdj : HasDerivAt (fun u ↦ γ u j) (V (γ t) j) t :=
      pr.hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hcomp := hcdj.comp t htd.hasDerivAt
    have heq : V (γ t) j = deriv c (θ t) j * deriv θ t := hγdj.unique
      (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall
        (fun u ↦ (congrFun (hcθ u) j).symm)))
    simpa only [← hcθ t, Pi.smul_apply, smul_eq_mul, mul_comm] using heq
  have haeval (t : ℝ) : a (θ t) = deriv θ t := by
    apply (div_eq_iff (hBN (θ t) (hJN (Ioo_subset_Icc_self (hθmem t))))).mpr
    change (∑ j : Fin 2, V (c (θ t)) j * deriv c (θ t) j) =
      deriv θ t * ∑ j : Fin 2, deriv c (θ t) j ^ 2
    rw [hvelocity t, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hθd (t : ℝ) : HasDerivAt θ (a (θ t)) t := by
    rw [haeval t]
    exact ((hθsmooth.differentiable (by norm_num)) t).hasDerivAt
  have htan (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : V (c s) = a s • deriv c s := by
    obtain ⟨t, ht⟩ := (show s ∈ range θ from hθrange.symm ▸ hs)
    rw [← ht, haeval t]
    exact hvelocity t
  have hane (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : a s ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ := (show s ∈ range θ from hθrange.symm ▸ hs)
    apply hγr t
    rw [← hcθ t, ht, htan s hs, hz, zero_smul]
  have ha0 : a 0 = 0 := by simp [a, P, hV0]
  have ha1 : a 1 = 0 := by simp [a, P, hV1]
  refine ⟨N, a, θ, ⟨hNopen, hJN, inter_subset_left, hasmooth⟩,
    (fun _ _ ↦ rfl), ⟨ha0, ha1, hane, ?_⟩,
    hθsmooth, hθmono.injective, hθrange, (fun t ↦ (hcθ t).symm), hθd, hθbot, hθtop⟩
  intro s hs
  by_cases h0 : s = 0
  · subst s
    simp [ha0, hV0]
  by_cases h1 : s = 1
  · subst s
    simp [ha1, hV1]
  exact htan s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩

end Hilbert16
