/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith

/-!
# A C¹ inverse for a monotone clock on the open unit interval

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213,
where the oriented regular boundary edges are complete connections.
DAG node: `G03_MonotoneClockInverse`.

This scalar inverse theorem is the analytic step in the separation-of-variables
construction of a complete edge trajectory. The forward clock and its derivative
are total real functions whose hypotheses concern only `(0,1)`. The inverse is
constructed on all real times, with the precise range and both endpoint limits.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A strictly increasing clock from `(0,1)` onto ℝ with continuous positive derivative
has an increasing C¹ inverse defined for all real times.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213;
DAG node `G03_MonotoneClockInverse`. This expands the inverse-time argument omitted
in the source's assertion that its oriented edges are complete connections.

Proof, following the eleven steps of the DAG:

1. Write `J = (0,1)`. For every `t : ℝ`, surjectivity gives `r ∈ J` with `T(r)=t`.
   Strict increase of T on J makes this preimage unique. Choose it as θ(t).
   Thus θ(t) belongs to J and `T(θ(t))=t` for every real time t. No preexisting
   inverse or complete trajectory is an input to this choice.

2. If r belongs to J, both r and θ(T(r)) are in J and have the same T-value.
   Injectivity of T on J gives `θ(T(r))=r`. The first choice identity proves
   `range θ ⊆ J`; the second gives the reverse inclusion, with witness `t=T(r)`.
   Hence `range θ=J`. The right inverse law holds on all ℝ, and the left inverse
   law is asserted only on J.

3. Let t₁<t₂. Equality of θ(t₁) and θ(t₂) would give t₁=t₂ after applying T.
   If θ(t₂)<θ(t₁), strict increase of T would instead give t₂<t₁. Both are
   impossible, so θ(t₁)<θ(t₂). Thus θ is strictly increasing on ℝ.

4. Fix t₀ and put r₀=θ(t₀) in J. For ε>0 let
   `η=min(ε/2,min(r₀/2,(1-r₀)/2))>0` and `r₋=r₀-η`, `r₊=r₀+η`.
   These satisfy `0<r₋<r₀<r₊<1` and `η<ε`. Strict increase of T gives
   `T(r₋)<t₀<T(r₊)`. Let `δ=min(t₀-T(r₋),T(r₊)-t₀)>0`. If `|t-t₀|<δ`,
   then `T(r₋)<t<T(r₊)`. Step 3 and the two inverse identities give
   `r₋<θ(t)<r₊`, so `|θ(t)-r₀|<η<ε`. This proves continuity of θ on ℝ
   directly, without applying a compact-domain inverse theorem to the open J.

5. The supplied derivatives of T imply its continuity at every point of J by
   `M_G03_DerivativeContinuousAt`, hence continuity on J. Form a proof-local
   `OpenPartialHomeomorph ℝ ℝ` with forward map T, inverse θ, source J and target
   univ. The forward maps-to condition is trivial; the inverse maps-to condition
   is θ(t)∈J. The two inverse laws are steps 1–2. The continuity fields are the
   continuity of T on J and of θ on univ just proved. Both sets are open.
   This supplies every field without requiring anything about T outside J.

6. At every target point t, the inverse value θ(t) lies in J and the given
   derivative of T there is d(θ(t))>0. Apply `M_C06_InverseChartDerivative`
   to the partial homeomorphism from step 5 with this nonzero derivative.
   It gives the ordinary derivative `θ'(t)=(d(θ(t)))⁻¹` for every real t.
   Ordinary differentiability suffices; no strictly differentiable hypothesis
   or uniform positive lower bound for d is added.

7. Since d is continuous on J and θ is globally continuous with range J,
   `b(t)=d(θ(t))` is globally continuous. Its values are positive, so
   `v(t)=(b(t))⁻¹` is continuous. Step 6 supplies differentiability of θ at
   every time and identifies its actual derivative `deriv θ` with v.
   Consequently θ is differentiable and its ordinary derivative is continuous.

8. Apply `M_G03_C1DerivativeCriterion`, the right-to-left implication of
   `contDiff_one_iff_deriv`, to the two facts in step 7. This gives C¹ θ.

9. Given ε>0, put `r=min(ε/2,1/2)`, so `0<r<1` and r<ε. Set B=T(r).
   If t≤B, monotonicity and the inverse identity give `0<θ(t)≤θ(B)=r<ε`.
   This is the eventual ε-bound proving θ(t)→0 as t→−∞.

10. With `q=min(ε/2,1/2)`, put r=1-q in J and B=T(r). For t≥B, one has
    `r=θ(B)≤θ(t)<1`, so `|θ(t)-1|≤q<ε`. This proves θ(t)→1 as t→+∞.
    Every finite-time value remains strictly inside J.

11. Retain the same θ throughout. Steps 2–3 give its range, inverse identities
    and strict increase; steps 6–8 give its actual derivative and C¹ regularity;
    steps 9–10 give both endpoint limits. These are all the asserted clauses.

There are no assumptions at 0 or 1, no global continuity requirement on T or d,
and no time-zero normalization. The two endpoint limits of θ are conclusions,
not hypotheses about T. The theorem asserts C¹, rather than higher regularity.
-/
theorem monotoneClockInverse (T d : ℝ → ℝ)
    (hT_mono : StrictMonoOn T (Ioo (0 : ℝ) 1))
    (hT_surjective : SurjOn T (Ioo (0 : ℝ) 1) univ)
    (hd_continuous : ContinuousOn d (Ioo (0 : ℝ) 1))
    (hd_positive : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < d r)
    (hT_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt T (d r) r) :
    ∃ θ : ℝ → ℝ,
      ContDiff ℝ 1 θ ∧ StrictMono θ ∧ range θ = Ioo 0 1 ∧
      (∀ t, T (θ t) = t) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, θ (T r) = r) ∧
      (∀ t, HasDerivAt θ (d (θ t))⁻¹ t) ∧
      Tendsto θ atBot (𝓝 0) ∧ Tendsto θ atTop (𝓝 1) := by
  classical
  let θ : ℝ → ℝ := fun t ↦ (hT_surjective (mem_univ t)).choose
  have hθmem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 :=
    (hT_surjective (mem_univ t)).choose_spec.1
  have hTθ (t : ℝ) : T (θ t) = t :=
    (hT_surjective (mem_univ t)).choose_spec.2
  have hθT (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : θ (T r) = r :=
    hT_mono.injOn (hθmem (T r)) hr (hTθ (T r))
  have hθrange : range θ = Ioo (0 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      exact hθmem t
    · intro hr
      exact ⟨T r, hθT r hr⟩
  have hθmono : StrictMono θ := by
    intro t₁ t₂ ht
    apply (hT_mono.lt_iff_lt (hθmem t₁) (hθmem t₂)).mp
    simpa only [hTθ] using ht
  have hθcont : Continuous θ := by
    apply continuous_iff_continuousAt.mpr
    intro t₀
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    let η := min (ε / 2) (min (θ t₀ / 2) ((1 - θ t₀) / 2))
    have hηpos : 0 < η :=
      lt_min (half_pos hε)
        (lt_min (half_pos (hθmem t₀).1) (half_pos (sub_pos.mpr (hθmem t₀).2)))
    have hηeps : η ≤ ε / 2 := min_le_left _ _
    have hηleft : η ≤ θ t₀ / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hηright : η ≤ (1 - θ t₀) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm : θ t₀ - η ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [(hθmem t₀).1, (hθmem t₀).2]
    have hp : θ t₀ + η ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [(hθmem t₀).1, (hθmem t₀).2]
    have hTm : T (θ t₀ - η) < t₀ := by
      simpa only [hTθ] using hT_mono hm (hθmem t₀) (by linarith)
    have hTp : t₀ < T (θ t₀ + η) := by
      simpa only [hTθ] using hT_mono (hθmem t₀) hp (by linarith)
    refine ⟨min (t₀ - T (θ t₀ - η)) (T (θ t₀ + η) - t₀),
      lt_min (sub_pos.mpr hTm) (sub_pos.mpr hTp), ?_⟩
    intro t ht
    rw [Real.dist_eq] at ht ⊢
    have hδm := min_le_left (t₀ - T (θ t₀ - η)) (T (θ t₀ + η) - t₀)
    have hδp := min_le_right (t₀ - T (θ t₀ - η)) (T (θ t₀ + η) - t₀)
    have htm : T (θ t₀ - η) < t := by linarith [(abs_lt.mp ht).1]
    have htp : t < T (θ t₀ + η) := by linarith [(abs_lt.mp ht).2]
    have hθm : θ t₀ - η < θ t := by
      simpa only [hθT _ hm] using hθmono htm
    have hθp : θ t < θ t₀ + η := by
      simpa only [hθT _ hp] using hθmono htp
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let e : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := T
      invFun := θ
      source := Ioo 0 1
      target := univ
      map_source' := fun {r} _ ↦ mem_univ (T r)
      map_target' := fun {t} _ ↦ hθmem t
      left_inv' := fun {r} hr ↦ hθT r hr
      right_inv' := fun {t} _ ↦ hTθ t
      continuousOn_toFun := fun r hr ↦ (hT_deriv r hr).continuousAt.continuousWithinAt
      continuousOn_invFun := hθcont.continuousOn
      open_source := isOpen_Ioo
      open_target := isOpen_univ }
  have hθderiv (t : ℝ) : HasDerivAt θ (d (θ t))⁻¹ t :=
    e.hasDerivAt_symm (mem_univ t) (ne_of_gt (hd_positive (θ t) (hθmem t)))
      (hT_deriv (θ t) (hθmem t))
  have hθC : ContDiff ℝ 1 θ := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t ↦ (hθderiv t).differentiableAt, ?_⟩
    have hv : Continuous (fun t ↦ (d (θ t))⁻¹) :=
      (hd_continuous.comp_continuous hθcont hθmem).inv₀
        (fun t ↦ ne_of_gt (hd_positive (θ t) (hθmem t)))
    have heq : deriv θ = fun t ↦ (d (θ t))⁻¹ :=
      funext fun t ↦ (hθderiv t).deriv
    rw [heq]
    exact hv
  have hθbot : Tendsto θ atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let r := min (ε / 2) (1 / 2 : ℝ)
    have hrpos : 0 < r := lt_min (half_pos hε) (half_pos zero_lt_one)
    have hrhalf : r ≤ 1 / 2 := min_le_right _ _
    have hreps : r ≤ ε / 2 := min_le_left _ _
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hrpos, by linarith⟩
    filter_upwards [eventually_le_atBot (T r)] with t ht
    have hbound : θ t ≤ r := by simpa only [hθT r hr] using hθmono.monotone ht
    rw [Real.dist_eq, sub_zero, abs_of_pos (hθmem t).1]
    linarith
  have hθtop : Tendsto θ atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let q := min (ε / 2) (1 / 2 : ℝ)
    have hqpos : 0 < q := lt_min (half_pos hε) (half_pos zero_lt_one)
    have hqhalf : q ≤ 1 / 2 := min_le_right _ _
    have hqeps : q ≤ ε / 2 := min_le_left _ _
    have hr : 1 - q ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
    filter_upwards [eventually_ge_atTop (T (1 - q))] with t ht
    have hbound : 1 - q ≤ θ t := by
      simpa only [hθT (1 - q) hr] using hθmono.monotone ht
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hθmem t).2)]
    linarith
  exact ⟨θ, hθC, hθmono, hθrange, hTθ, hθT, hθderiv, hθbot, hθtop⟩

end Hilbert16
