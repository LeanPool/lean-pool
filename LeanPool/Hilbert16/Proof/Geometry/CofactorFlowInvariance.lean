/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Zero-level invariance from a cofactor identity

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, line 209,
where `X₀(F_i) = K_i F_i` implies invariance of each of the three source zero curves.
DAG node: `G03_CofactorFlowInvariance`.

The result concerns an already supplied solution on an open interval, which may be
unbounded. It does not assert global existence of the planar ODE or require a regular
zero level. The plane is the same ordinary real product used by the host geometry;
the derivative of `F` is its actual Fréchet derivative.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- A continuous cofactor identity preserves the zero level along every supplied solution.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, line 209;
DAG node `G03_CofactorFlowInvariance`. This expands the source implication from
`DF(z)[V(z)] = K(z)F(z)` to invariance of `F = 0`.

Proof, following the eight steps of the DAG:

1. Set `h(t)=F(γ(t))` and `κ(t)=K(γ(t))`. By `M_G03_C1Differentiable`, the C¹
   function F is differentiable at every point. Its `HasFDerivAt` derivative is
   `fderiv ℝ F z`. Apply `M_C11_CurveChainRule` to this derivative and the prescribed
   derivative of γ at every t in I. The cofactor identity rewrites the result as
   `HasDerivAt h (κ(t)*h(t)) t`, and the initial value gives `h(t₀)=0`.

2. The supplied derivative of γ and the derived derivative of h imply their
   pointwise continuity on I by `M_G03_DerivativeContinuousAt`. Continuity of K
   then gives continuity of κ on I. Since I is order-connected, each closed segment
   between two of its points lies in I. Thus h and κ are continuous on each such
   segment, including its endpoints. No continuity outside I is inferred.

3. Fix a closed segment `[a,b]` in I with a≤b. Let `m=(a+b)/2`, `r=(b-a)/2`.
   Translation maps `[-r,r]` onto `[a,b]`, so `v ↦ κ(m+v)` is continuous there.
   `M_G10_CompactContinuousBound` supplies M with `|κ(m+v)|≤M`. Set `B=max M 0`.
   Substitution `v=t-m` gives `|κ(t)|≤B` on `[a,b]`, with B≥0. This bound is
   selected for the individual compact segment; κ need not be bounded on all of I.

4. If t₀<t, apply step 3 to `[t₀,t]`. For u in `[t₀,t)`, restrict the ordinary
   derivative from step 1 to `Ici u`. This is the right derivative required by
   `M_G03_GronwallZero`. With `d(u)=κ(u)*h(u)`, the absolute-value product identity
   and the coefficient bound give `|d(u)|≤B*|h(u)|`. Step 2 gives continuity of h
   on the full closed segment, and `h(t₀)=0` supplies its initial value.

5. Apply `M_G03_GronwallZero` with initial point t₀, endpoint t, derivative d
   and constant B. It gives h=0 on `[t₀,t]`, including h(t)=0. Its derivative
   hypothesis is only on `[t₀,t)`, while continuity handles the final endpoint.

6. If t<t₀, put `L=t₀-t>0`, `r(u)=t₀-u`, `g(u)=h(r(u))` and
   `κ_rev(u)=-κ(r(u))`. For u in `[0,L]`, r(u) belongs to `[t,t₀]⊆I`.
   `M_G03_TimeReflectionDerivative` gives r'=-1. Using `C08_ScalarChainRule`
   with the derivative of h at r(u), obtain `g'(u)=κ(r(u))*h(r(u))*(-1)`
   `=κ_rev(u)*g(u)`. These derivatives give continuity of g on `[0,L]`, and
   its initial value is `g(0)=h(t₀)=0`.

7. Step 3 on `[t,t₀]` supplies B with `|κ_rev(u)|=|κ(r(u))|≤B` for u in `[0,L]`.
   Restrict the derivative of g to the right side at each u in `[0,L)`. Its norm
   is at most `B*|g(u)|`. Applying `M_G03_GronwallZero` to g on `[0,L]` gives
   `g(L)=0`. Since `t₀-(t₀-t)=t`, this is h(t)=0. The negative reflected
   coefficient is retained in the derivative equation, even though its sign
   disappears from the absolute-value bound.

8. For each t in I, trichotomy gives t=t₀, t₀<t or t<t₀. Use the initial value,
   step 5 or step 7 respectively. This proves `F(γ(t))=0` throughout I. No division
   by F, nonzero-gradient assumption, global coefficient bound or extension of γ
   is used, so singular zero levels and equilibrium trajectories are included.

For the caller's `IsIntegralCurveOn` formulation, openness of I converts each
`HasDerivWithinAt` to `HasDerivAt` using `hI.mem_nhds`. Continuity of V and openness
of I are retained as in the node statement, although the direct proof already has
the requisite ordinary derivatives of the supplied trajectory.
-/
theorem cofactorFlowInvariance (F : (ℝ × ℝ) → ℝ) (V : (ℝ × ℝ) → ℝ × ℝ)
    (K : (ℝ × ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (_hV : Continuous V)
    (hK : Continuous K) (hcofactor : ∀ z, fderiv ℝ F z (V z) = K z * F z)
    (I : Set ℝ) (_hI : IsOpen I) (hIord : OrdConnected I) (γ : ℝ → ℝ × ℝ)
    (hγ : ∀ t ∈ I, HasDerivAt γ (V (γ t)) t) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (hzero : F (γ t₀) = 0) : ∀ t ∈ I, F (γ t) = 0 := by
  let h : ℝ → ℝ := fun u ↦ F (γ u)
  let κ : ℝ → ℝ := fun u ↦ K (γ u)
  have hh (u : ℝ) (hu : u ∈ I) : HasDerivAt h (κ u * h u) u := by
    simpa only [h, κ, Function.comp_def, hcofactor] using
      (hF.differentiable_one (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ u hu)
  have hγcont : ContinuousOn γ I :=
    fun u hu ↦ (hγ u hu).continuousAt.continuousWithinAt
  have hκcont : ContinuousOn κ I := hK.comp_continuousOn hγcont
  have hhcont : ContinuousOn h I :=
    fun u hu ↦ (hh u hu).continuousAt.continuousWithinAt
  have hbound (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Icc a b, |κ u| ≤ B := by
    let m := (a + b) / 2
    let r := (b - a) / 2
    have hshift : ContinuousOn (fun v ↦ κ (m + v)) (Icc (-r) r) := by
      apply hκcont.comp (continuous_const.add continuous_id).continuousOn
      intro v hv
      apply hIord.out ha hb
      dsimp [m, r] at hv ⊢
      constructor <;> linarith [hv.1, hv.2]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hshift
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro u hu
    have huv : u - m ∈ Icc (-r) r := by
      dsimp [m, r]
      constructor <;> linarith [hu.1, hu.2]
    have hMu : |κ u| ≤ M := by
      simpa only [add_sub_cancel, Real.norm_eq_abs] using hM (u - m) huv
    exact hMu.trans (le_max_left _ _)
  intro t ht
  rcases le_total t₀ t with hle | hle
  · obtain ⟨B, _, hB⟩ := hbound t₀ t ht₀ ht
    have hsegment : Icc t₀ t ⊆ I := hIord.out ht₀ ht
    have hderiv : ∀ u ∈ Ico t₀ t,
        HasDerivWithinAt h (κ u * h u) (Ici u) u := by
      intro u hu
      exact (hh u (hsegment ⟨hu.1, hu.2.le⟩)).hasDerivWithinAt
    have hestimate : ∀ u ∈ Ico t₀ t, ‖κ u * h u‖ ≤ B * ‖h u‖ := by
      intro u hu
      rw [norm_mul, Real.norm_eq_abs (κ u)]
      exact mul_le_mul_of_nonneg_right (hB u ⟨hu.1, hu.2.le⟩) (norm_nonneg _)
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (hhcont.mono hsegment) hderiv hzero hestimate t ⟨hle, le_rfl⟩
  · obtain ⟨B, _, hB⟩ := hbound t t₀ ht ht₀
    let L := t₀ - t
    let g : ℝ → ℝ := fun u ↦ h (t₀ - u)
    have hreflect (u : ℝ) (hu : u ∈ Icc 0 L) : t₀ - u ∈ Icc t t₀ := by
      dsimp [L] at hu
      constructor <;> linarith [hu.1, hu.2]
    have hg (u : ℝ) (hu : u ∈ Icc 0 L) :
        HasDerivAt g ((-κ (t₀ - u)) * g u) u := by
      have houter := hh (t₀ - u) (hIord.out ht ht₀ (hreflect u hu))
      simpa only [g, Function.comp_def, id_eq, mul_neg_one, neg_mul] using
        houter.comp u ((hasDerivAt_id u).const_sub t₀)
    have hgcont : ContinuousOn g (Icc 0 L) :=
      fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
    have hgzero : g 0 = 0 := by simpa only [g, sub_zero] using hzero
    have hgderiv : ∀ u ∈ Ico 0 L,
        HasDerivWithinAt g ((-κ (t₀ - u)) * g u) (Ici u) u := by
      intro u hu
      exact (hg u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt
    have hgestimate : ∀ u ∈ Ico 0 L,
        ‖(-κ (t₀ - u)) * g u‖ ≤ B * ‖g u‖ := by
      intro u hu
      rw [norm_mul, norm_neg, Real.norm_eq_abs (κ (t₀ - u))]
      exact mul_le_mul_of_nonneg_right
        (hB (t₀ - u) (hreflect u ⟨hu.1, hu.2.le⟩)) (norm_nonneg _)
    have hgend := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hgcont hgderiv hgzero hgestimate L ⟨sub_nonneg.mpr hle, le_rfl⟩
    simpa only [g, L, sub_sub_cancel] using hgend

end Hilbert16
