/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A parameter inverse for the section-gap map

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280,
especially the implicit-function step at line 279; `coord/PROOF_ROUTE.md`, Section 2,
items 4–5. DAG node: `G11_ParameterGapInverse`.

This is the finite-dimensional analytic step used to choose all connection gaps at once.
The actual host must separately supply joint C¹ regularity, a zero gap for every small
value of the last-ratio parameter when the splitting parameter is zero, and an invertible
derivative in the splitting parameter. The theorem does not assume a rate of decay for
the last-ratio parameter relative to the requested gap vector.
-/

@[expose] public section

namespace Hilbert16

open Set Filter Asymptotics
open scoped Topology

/-- The section-gap equation has a joint C¹ local solution with a bound uniform in `τ`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 279;
the seven-step expansion in DAG node `G11_ParameterGapInverse`.

The map `Δ` is C¹ on the open neighborhood `Ω`. The hypothesis `hzero` says exactly
that `Δ (0, τ) = 0` near `τ = 0`; openness of `Ω` also places that slice in its domain
after shrinking the parameter interval. The derivative `A` is the derivative in `q`
at `(q, τ) = (0, 0)`, not an assumed inverse for each nonzero parameter.

The interval `Ioo (-ε) ε` represents the neighborhood `V` in the informal statement.
The function `Q` is ambient and total, with its image and C¹ assertions restricted to
`U ×ˢ Ioo (-ε) ε`. Uniqueness is only among `q ∈ W`. The same constant `C` works for
every `d ∈ U` and every allowed `τ`. The final clause includes the consequences for
arbitrary paths `d` and `τ` tending to zero from positive `σ`, without assuming their
continuity or differentiability. The real exponent is represented by `Real.rpow`.

Natural-language proof:

1. Set `F (q, τ) = (Δ (q, τ), τ)`. Joint C¹ regularity gives a derivative `L` of `Δ`
   at zero. The chain rule for `h ↦ (h, 0)` and uniqueness of the derivative give
   `L (h, 0) = A h`. Put `B s = L (0, s)`. Linearity and the product derivative rule
   give `DF (0, 0) (h, s) = (A h + B s, s)`. This is a continuous linear equivalence:
   its inverse sends `(v, s)` to `(A.symm (v - B s), s)`. Substitution proves both
   inverse identities. The product space is complete by finite-dimensionality over ℝ.
   The zero-slice hypothesis gives `F (0, 0) = (0, 0)`.

2. Apply `ContDiffAt.toOpenPartialHomeomorph` with this derivative equivalence.
   The leaf `M_G11_C1InverseChartSource` places zero in the open source `S` of the
   resulting chart `e`. Its forward map is `F`, and its open target `H` contains zero.
   Put `G = e.symm`. The chart identities give `G (F x) = x` on `S`, `F (G y) = y`
   on `H`, `G H ⊆ S`, and `G 0 = 0`.

3. The leaf `M_G11_C1LocalInverseRegularity`, namely `ContDiffAt.to_localInverse`,
   makes this same `G` C¹ at zero. Finite-order neighborhood regularity gives a
   neighborhood `O` on which it is C¹. Choose `K = ‖DG 0‖₊ + 1`. The leaf
   `M_G11_C1LocalLipschitzBound`, namely
   `ContDiffAt.exists_lipschitzOnWith_of_nnNorm_lt`, gives a neighborhood `N` on
   which `G` is `K`-Lipschitz. Write `C = (K : ℝ) > 0`.

4. First choose an open neighborhood `W` of zero and an open real interval `V₀`
   about zero with `W × V₀ ⊆ S ∩ Ω`, small enough that the zero-slice identity
   holds throughout `V₀`. Continuity of `G` at zero gives a target neighborhood
   `H₀ ⊆ H ∩ O ∩ N` with `G H₀ ⊆ W × V₀`. The product neighborhood basis gives
   an open `U` containing zero and `ε > 0` with
   `U × (-ε, ε) ⊆ H₀` and `(-ε, ε) ⊆ V₀`. Keep this `W` fixed thereafter.

5. Define `Q = Prod.fst ∘ G`. It is C¹ on the chosen product neighborhood.
   The second coordinate of `F (G (d, τ)) = (d, τ)` is `snd (G (d, τ)) = τ`,
   so `G (d, τ) = (Q (d, τ), τ)` and `Δ (Q (d, τ), τ) = d`, with `Q (d, τ) ∈ W`.
   For allowed `τ`, the point `(0, τ)` lies in `S`, and `F (0, τ) = (0, τ)`.
   The left-inverse identity then gives `G (0, τ) = (0, τ)` and `Q (0, τ) = 0`.
   If `q ∈ W` and `Δ (q, τ) = d`, apply the same left-inverse identity at
   `(q, τ) ∈ S` to obtain `q = Q (d, τ)`. The converse is the equation already proved.

6. Both `(d, τ)` and `(0, τ)` belong to the single Lipschitz neighborhood `N`.
   Apply the bound from step 3 to these two points. In the product norm their
   distance is `‖d‖`, and the distance between their inverse images is `‖Q (d, τ)‖`.
   Thus `‖Q (d, τ)‖ ≤ C * ‖d‖`. There is no term involving `|τ|` because the
   two compared points have the same second coordinate.

7. If `d σ → 0` and `τ σ → 0` as `σ → 0⁺`, the pair eventually lies in the chosen
   product neighborhood. Therefore the gap equations and membership in `W` hold
   eventually. Squeezing `‖Q (d σ, τ σ)‖` between zero and `C * ‖d σ‖` proves its
   limit is zero. If `d = O(σ^a)`, choose a nonnegative bound `B` for that big-O
   assertion and intersect its eventual set with the neighborhood set. The same
   inequality gives `‖Q (d σ, τ σ)‖ ≤ (C * B) * ‖σ^a‖` eventually, proving the
   asserted big-O conclusion. No comparison between `τ σ` and `σ^a` is used.

This argument includes the zero-dimensional space and the case `d = 0`. The zero-slice
hypothesis is essential: `Δ (q, τ) = q - τ` would have `Q (0, τ) = τ` and violate
the stated norm bound. This is the sole named stage-2 proof obligation in this module.
-/
theorem parameter_gap_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Δ : E × ℝ → E) (Ω : Set (E × ℝ))
    (hΩ : IsOpen Ω) (hΩzero : (0, 0) ∈ Ω) (hΔ : ContDiffOn ℝ 1 Δ Ω)
    (hzero : ∀ᶠ τ in 𝓝 (0 : ℝ), Δ (0, τ) = 0)
    (A : E ≃L[ℝ] E) (hA : HasFDerivAt (fun q : E ↦ Δ (q, 0)) (A : E →L[ℝ] E) 0) :
    ∃ (U W : Set E) (ε C : ℝ) (Q : E × ℝ → E),
      IsOpen U ∧ (0 : E) ∈ U ∧ IsOpen W ∧ (0 : E) ∈ W ∧ 0 < ε ∧ 0 < C ∧
      W ×ˢ Ioo (-ε) ε ⊆ Ω ∧
      ContDiffOn ℝ 1 Q (U ×ˢ Ioo (-ε) ε) ∧
      (∀ τ ∈ Ioo (-ε) ε, Q (0, τ) = 0) ∧
      (∀ d ∈ U, ∀ τ ∈ Ioo (-ε) ε,
        Q (d, τ) ∈ W ∧ Δ (Q (d, τ), τ) = d ∧ ‖Q (d, τ)‖ ≤ C * ‖d‖ ∧
        ∀ q ∈ W, Δ (q, τ) = d ↔ q = Q (d, τ)) ∧
      (∀ (d : ℝ → E) (τ : ℝ → ℝ),
        Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 0) →
        Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 0) →
        Tendsto (fun σ ↦ Q (d σ, τ σ)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ᶠ σ in 𝓝[>] (0 : ℝ), Q (d σ, τ σ) ∈ W ∧ Δ (Q (d σ, τ σ), τ σ) = d σ) ∧
        (∀ a : ℝ, 0 < a →
          d =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ Real.rpow σ a) →
          (fun σ ↦ Q (d σ, τ σ)) =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ Real.rpow σ a))) := by
  classical
  have hΔat : ContDiffAt ℝ 1 Δ (0, 0) := hΔ.contDiffAt (hΩ.mem_nhds hΩzero)
  let L := fderiv ℝ Δ (0, 0)
  have hLder : HasFDerivAt Δ L (0, 0) := hΔat.differentiableAt_one.hasFDerivAt
  have hleft : L.comp (ContinuousLinearMap.inl ℝ E ℝ) = (A : E →L[ℝ] E) :=
    (hLder.comp (f := fun q : E ↦ (q, (0 : ℝ))) 0
      (hasFDerivAt_prodMk_left (0 : E) (0 : ℝ))).unique hA
  have hright : L.comp (ContinuousLinearMap.inr ℝ E ℝ) = 0 :=
    (hLder.comp (f := fun τ : ℝ ↦ ((0 : E), τ)) 0
      (hasFDerivAt_prodMk_right (0 : E) (0 : ℝ))).unique
      ((hasFDerivAt_const (0 : E) (0 : ℝ)).congr_of_eventuallyEq
        (show (fun τ : ℝ ↦ Δ (0, τ)) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ (0 : E)) from hzero))
  have hL : L = (A : E →L[ℝ] E).comp (ContinuousLinearMap.fst ℝ E ℝ) := by
    apply ContinuousLinearMap.ext
    intro x
    have h := L.comp_inl_add_comp_inr x
    rw [hleft, hright] at h
    simpa using h.symm
  let F : E × ℝ → E × ℝ := fun p ↦ (Δ p, p.2)
  let T := A.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hT : L.prod (ContinuousLinearMap.snd ℝ E ℝ) = (T : E × ℝ →L[ℝ] E × ℝ) := by
    ext x <;> simp [T, hL]
  have hFder : HasFDerivAt F (T : E × ℝ →L[ℝ] E × ℝ) (0, 0) := by
    rw [← hT]
    exact hLder.prodMk hasFDerivAt_snd
  have hF : ContDiffAt ℝ 1 F (0, 0) := hΔat.prodMk contDiffAt_snd
  have hFzero : F (0, 0) = (0, 0) := Prod.ext hzero.self_of_nhds rfl
  let e := hF.toOpenPartialHomeomorph F hFder one_ne_zero
  let G := hF.localInverse hFder one_ne_zero
  have he : (e : E × ℝ → E × ℝ) = F := rfl
  have hsource : (0, 0) ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hFder _
  have htarget : (0, 0) ∈ e.target := by
    simpa only [he, hFzero] using e.map_source hsource
  have hGzero : G (0, 0) = (0, 0) := by
    simpa only [hFzero] using hF.localInverse_apply_image hFder one_ne_zero
  have hG : ContDiffAt ℝ 1 G (0, 0) := by
    simpa only [hFzero] using hF.to_localInverse hFder one_ne_zero
  obtain ⟨O, hO, hGO⟩ := hG.contDiffOn le_rfl (by simp)
  let K : NNReal := ‖fderiv ℝ G (0, 0)‖₊ + 1
  have hK : ‖fderiv ℝ G (0, 0)‖₊ < K := lt_add_one _
  obtain ⟨N, hN, hGN⟩ := hG.exists_lipschitzOnWith_of_nnNorm_lt K hK
  have hKpos : (0 : ℝ) < K := by
    exact_mod_cast (lt_of_le_of_lt
      (show (0 : NNReal) ≤ ‖fderiv ℝ G (0, 0)‖₊ from zero_le) hK)
  have hslice : {p : E × ℝ | Δ (0, p.2) = 0} ∈ 𝓝 (0, 0) :=
    (continuous_snd.tendsto ((0 : E), (0 : ℝ))).eventually hzero
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hsource) (inter_mem (hΩ.mem_nhds hΩzero) hslice))
  have hpre : G ⁻¹' Metric.ball (0, 0) r ∈ 𝓝 (0, 0) := by
    apply hG.continuousAt.preimage_mem_nhds
    simpa only [hGzero] using Metric.ball_mem_nhds (0, 0) hr
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds htarget) (inter_mem hO (inter_mem hN hpre)))
  let ε := min r δ
  have hε : 0 < ε := lt_min hr hδ
  have hεr : ε ≤ r := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  let U := Metric.ball (0 : E) ε
  let W := Metric.ball (0 : E) r
  let Q : E × ℝ → E := fun p ↦ (G p).1
  have hball (q : E) (τ R : ℝ) :
      (q, τ) ∈ Metric.ball (0, 0) R ↔ q ∈ Metric.ball (0 : E) R ∧ τ ∈ Ioo (-R) R := by
    simp [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, abs_lt]
  have hsmall {d : E} {τ : ℝ} (hd : d ∈ U) (hτ : τ ∈ Ioo (-ε) ε) :
      (d, τ) ∈ Metric.ball (0, 0) δ :=
    Metric.ball_subset_ball hεδ ((hball d τ ε).mpr ⟨hd, hτ⟩)
  have hlarge {q : E} {τ : ℝ} (hq : q ∈ W) (hτ : τ ∈ Ioo (-ε) ε) :
      (q, τ) ∈ Metric.ball (0, 0) r :=
    (hball q τ r).mpr ⟨hq, ⟨lt_of_le_of_lt (neg_le_neg hεr) hτ.1,
      lt_of_lt_of_le hτ.2 hεr⟩⟩
  have hUzero : (0 : E) ∈ U := Metric.mem_ball_self hε
  have hWzero : (0 : E) ∈ W := Metric.mem_ball_self hr
  have hQzero {τ : ℝ} (hτ : τ ∈ Ioo (-ε) ε) : Q (0, τ) = 0 := by
    have hs := hrsub (hlarge hWzero hτ)
    have hf : F (0, τ) = (0, τ) := Prod.ext hs.2.2 rfl
    have hi : G (F (0, τ)) = (0, τ) := e.left_inv hs.1
    rw [hf] at hi
    exact congrArg Prod.fst hi
  have hGsnd {d : E} {τ : ℝ} (hd : d ∈ U) (hτ : τ ∈ Ioo (-ε) ε) :
      (G (d, τ)).2 = τ := by
    have hi : F (G (d, τ)) = (d, τ) := e.right_inv (hδsub (hsmall hd hτ)).1
    exact congrArg Prod.snd hi
  have hQregular : ContDiffOn ℝ 1 Q (U ×ˢ Ioo (-ε) ε) :=
    (hGO.mono (fun p (hp : p ∈ U ×ˢ Ioo (-ε) ε) ↦ (hδsub (hsmall hp.1 hp.2)).2.1)).fst
  have hprops {d : E} {τ : ℝ} (hd : d ∈ U) (hτ : τ ∈ Ioo (-ε) ε) :
      Q (d, τ) ∈ W ∧ Δ (Q (d, τ), τ) = d ∧ ‖Q (d, τ)‖ ≤ (K : ℝ) * ‖d‖ ∧
        ∀ q ∈ W, Δ (q, τ) = d ↔ q = Q (d, τ) := by
    have hy := hδsub (hsmall hd hτ)
    have hsz := hGsnd hd hτ
    have hi : F (G (d, τ)) = (d, τ) := e.right_inv hy.1
    have heq : Δ (Q (d, τ), τ) = d := by
      have hi1 := congrArg Prod.fst hi
      change Δ ((G (d, τ)).1, (G (d, τ)).2) = d at hi1
      rw [hsz] at hi1
      exact hi1
    have hmem : Q (d, τ) ∈ W := ((hball _ _ r).mp hy.2.2.2).1
    have hnorm : ‖Q (d, τ)‖ ≤ (K : ℝ) * ‖d‖ := by
      have hsz0 := hGsnd hUzero hτ
      have hz : G (0, τ) = (0, τ) := Prod.ext (hQzero hτ) hsz0
      have hlip := hGN.norm_sub_le hy.2.2.1 (hδsub (hsmall hUzero hτ)).2.2.1
      simpa [hz, Prod.norm_def, hsz, Q] using hlip
    refine ⟨hmem, heq, hnorm, ?_⟩
    intro q hq
    constructor
    · intro hqeq
      have hf : F (q, τ) = (d, τ) := Prod.ext hqeq rfl
      have hback : G (F (q, τ)) = (q, τ) := e.left_inv (hrsub (hlarge hq hτ)).1
      rw [hf] at hback
      exact (congrArg Prod.fst hback).symm
    · rintro rfl
      exact heq
  refine ⟨U, W, ε, (K : ℝ), Q, Metric.isOpen_ball, hUzero, Metric.isOpen_ball,
    hWzero, hε, hKpos, ?_, hQregular, (fun τ hτ ↦ hQzero hτ),
    (fun d hd τ hτ ↦ hprops hd hτ), ?_⟩
  · intro p hp
    exact (hrsub (hlarge hp.1 hp.2)).2.1
  · intro d τ hd hτ
    have hdU : ∀ᶠ σ in 𝓝[>] (0 : ℝ), d σ ∈ U := hd (Metric.ball_mem_nhds 0 hε)
    have hτV : ∀ᶠ σ in 𝓝[>] (0 : ℝ), τ σ ∈ Ioo (-ε) ε :=
      hτ (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
    have hev := hdU.and hτV
    have hbig : (fun σ ↦ Q (d σ, τ σ)) =O[𝓝[>] (0 : ℝ)] d := by
      apply isBigO_iff.mpr
      refine ⟨K, ?_⟩
      filter_upwards [hev] with σ hσ
      exact (hprops hσ.1 hσ.2).2.2.1
    refine ⟨hbig.trans_tendsto hd, ?_, ?_⟩
    · filter_upwards [hev] with σ hσ
      exact ⟨(hprops hσ.1 hσ.2).1, (hprops hσ.1 hσ.2).2.1⟩
    · intro a _ ha
      exact hbig.trans ha

end Hilbert16
