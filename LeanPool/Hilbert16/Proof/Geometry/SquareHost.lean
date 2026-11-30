/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Geometry.SimultaneousReturn
public import LeanPool.Hilbert16.Proof.Geometry.HyperbolicPersistence
public import LeanPool.Hilbert16.Proof.Geometry.C1FirstReturnCycle
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain

/-!
# The square planar polynomial host

Theorem 2.10 of [Liu, Qin and Sun](https://arxiv.org/abs/2611.37789)
constructs this host in Sections 6 and 7. Upstream proof-plan node `G13_SquareHost`.

The theorem uses the existing positive-word definitions and the frozen geometric cycle
predicate. Its degree bound counts the supplied list representation. One polynomial field
contains the entire injective family of orbit images. The geometric and analytic construction
steps are proof obligations in the DAG, not extra hypotheses on the input word.
-/

@[expose] public section

namespace Hilbert16

/-- A legal positive-power word of exponent product one with `M` distinct hyperbolic
interior fixed points admits one polynomial host with at least `M` hyperbolic isolated cycles.

This is Theorem 2.10 of Liu, Qin and Sun. Its proof in Section 7 uses forward
Dulac passages and approximate final calibration.

`W.LegalOnInterval lower upper` supplies the source's positive compact tube and strict
positivity of every intermediate image. It imposes no self-map condition on that interval.
The source length `n` is exactly `W.length`; the ceiling and the degree bound are natural
numbers. Interiority in the closed real interval is expressed by the strict inequalities
`p r ∈ Set.Ioo lower upper`. The derivative is the ordinary real derivative of the actual
word evaluation. Its existence and positivity follow from legality and the explicit segment
formulas, so no extra regularity premise is added. Selecting an injective `Fin M` family of
orbit sets expresses "at least `M`" and does not exclude additional cycles of the same field.

Proof, following the source and the ten steps of the DAG node:

1. If `M = 0`, choose the zero polynomial field and the empty orbit family. Its degrees
   are zero and the orbit conditions are vacuous. Otherwise the given points force a
   nonempty interval interior. An empty word evaluates to the identity, whose derivative
   is one, so this nonvacuous case also has positive word length.

2. Put `n = W.length`, `s = max 2 (Nat.ceil (Real.sqrt (n : ℝ) / 2))` and
   `S = 4 * s ^ 2 + 2`. The natural ceiling bounds `Real.sqrt n / 2` above; squaring
   nonnegative quantities gives `n ≤ 4 * s ^ 2 ≤ S`. Append `S - n` identity segments
   after the original list in traversal order. Their parameters are `(0, 1, 1)`.
   This preserves evaluation, derivatives, legality and exponent product, and gives
   exactly `S` segments. The added intermediate images equal the already positive final
   image of the original word. This is the padding in source line 255.

3. The derivative of each segment on positive inputs is `c * ν * x ^ (ν - 1) > 0`.
   Real powers are smooth there, so finite composition and strict prefix positivity give
   smooth partial evaluations on a neighborhood of the input interval. Their finitely
   many compact images have positive lower margins and finite upper bounds. Enlarge them
   slightly to obtain the common legal tube required by the host convergence theorem.

4. Apply `G01_ChebyshevGeometry` at `s` to the exact three source curves. It gives one
   oriented Jordan contour with `S` transverse inner-sector corners. Use
   `G03_InvariantSaddles` and the positive interpolation weights to assign the padded
   word's ratios in the forward stable-to-unstable direction. Vary only the last ratio
   as `ν_S + τ` near zero. `G05_Perturbations` supplies the same polynomial family
   `X_(T,q)(τ) = (1 + T * Z) * X₀(τ) + ∑ e, q_e * Y_e`, of coordinate degrees at most
   `20 * s`. At fixed `T, τ`, its perturbations preserve the corner positions and
   linearizations. The positive time factor scales both saddle eigenvalues together
   and preserves their ratios and orbit directions.

5. Apply `G11_SimultaneousReturn` to this padded word and this family. Fix one sufficiently
   large finite `T` and obtain `q(σ) → 0`, `τ(σ) → 0` and scaled returns tending to the
   word in `C¹` on the common legal tube as `σ → 0+`. The nominal scale exponents satisfy
   `γ₀ = 1`, `γ_k = ν_k * γ_(k-1)` and `γ_S = 1`. The final physical section uses the
   initial scale `ρ_S = ρ₀`. In the permitted approximate calibration, take
   `τ(σ) = -log K(0) / (γ_(S-1) * log σ)`; the remaining final multiplier tends to one
   because it is `K(τ(σ)) / K(0)`, with `K` continuous and positive. Retain the estimates
   for the perturbed regular coefficients and the corrected forward Dulac maps. These
   are returns of this same polynomial family, not arbitrary approximating functions.

6. Retain the actual first-return data from `G11`: an embedded transverse section, a
   positive finite travel time, and the trajectory through the ordered corner and edge
   neighborhoods. The tube follows the single Jordan contour from `G01` in the direction
   established by `G03`. Shorten the section inside its regular flow box, disjoint from
   the other pieces, so the trajectory's next section crossing is precisely its endpoint.
   If `R_σ` is the physical return and `L_σ(x) = ρ₀ * σ * x`, retain the conjugacy
   `R_σ(L_σ(x)) = L_σ(P̂_σ(x))`. These geometric properties are part of the construction;
   they cannot be inferred from convergence alone.

7. For `f = W.eval - id`, the hypotheses give `f(p r) = 0` and `f'(p r) ≠ 0`.
   Choose disjoint closed intervals about the finitely many `p r`, inside the tube's
   interior, on which `f'` has a constant sign and is bounded away from zero. The endpoint
   values of `f` have opposite signs. `G12_HyperbolicPersistence`, using the `C¹` convergence,
   gives one common sufficiently small positive `σ` for which `P̂_σ - id` has a simple
   zero in each such interval. The value error preserves the endpoint signs, and the
   derivative error preserves a nonzero derivative margin. Fix this one `σ`, and hence
   one field `X`, for all indices.

8. The positive affine scale `L_σ` sends these distinct scaled fixed points to distinct
   physical section fixed points. Differentiating the conjugacy cancels the same nonzero
   scale on its two sides, so each physical return derivative equals its scaled return
   derivative and differs from one. The use of the same start and end section is essential.

9. Apply `G14_FloquetOrbitBridge` at each physical fixed point with the genuine first-return
   data. It supplies a nonconstant global periodic solution of `fieldValue X`, a positive
   period, its orbit image and an open isolating neighborhood in the exact frozen sense.
   The planar multiplier identity equates the return derivative to the exponential of
   the divergence integral over that period. Since the derivative is not one, the integral
   is nonzero. These are precisely the clauses of `Hilbert16Target.HyperbolicLimitCycle`.
   The distinctness argument of `G12` uses the common first-return section: each closed
   one-turn trajectory meets it only at its own fixed point. Equal orbit images would
   therefore force equal section fixed points, contrary to their construction.

10. Index the selected orbit images by the original `Fin M`. They form an injective map
    and all satisfy the frozen cycle predicate for the single field fixed in step 7.
    Its coordinate degrees remain at most `20 * s` by `G05`. Substitute the definition
    of `s`. The scale changes only the section coordinate and does not change the polynomial
    field degree. This gives the asserted finite witness without any additional hypothesis.
-/
theorem squareHost (W : PositiveWord) (lower upper : ℝ)
    (hlegal : W.LegalOnInterval lower upper) (hprod : W.exponentProduct = 1)
    (M : ℕ) (p : Fin M → ℝ) (hp_injective : Function.Injective p)
    (hp_interior : ∀ r, p r ∈ Set.Ioo lower upper)
    (hp_fixed : ∀ r, W.eval (p r) = p r)
    (hp_hyperbolic : ∀ r, deriv W.eval (p r) ≠ 1) :
    ∃ (X : Hilbert16Target.PolynomialVectorField)
      (O : Fin M → Set Hilbert16Target.Plane),
      (∀ i, (X i).totalDegree ≤
        20 * max 2 (Nat.ceil (Real.sqrt (W.length : ℝ) / 2))) ∧
      Function.Injective O ∧ ∀ r, Hilbert16Target.HyperbolicLimitCycle X (O r) := by
  classical
  by_cases hM : M = 0
  · subst M
    refine ⟨0, fun r ↦ Fin.elim0 r, ?_, ?_, ?_⟩
    · intro i
      simp
    · intro r
      exact Fin.elim0 r
    · intro r
      exact Fin.elim0 r
  let s := max 2 (Nat.ceil (Real.sqrt (W.length : ℝ) / 2))
  have hs : 2 ≤ s := le_max_left _ _
  have hcapacity : W.length ≤ ChebyshevGeometry.size s := by
    have hceil : Real.sqrt (W.length : ℝ) / 2 ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2
        (Nat.ceil (Real.sqrt (W.length : ℝ) / 2))))
    have hn : (W.length : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
      have hsq := Real.sq_sqrt (show 0 ≤ (W.length : ℝ) by positivity)
      have hnonneg := Real.sqrt_nonneg (W.length : ℝ)
      have hsnonneg : (0 : ℝ) ≤ s := by positivity
      nlinarith
    have hn' : W.length ≤ 4 * s ^ 2 := by exact_mod_cast hn
    exact hn'.trans (by unfold ChebyshevGeometry.size; omega)
  obtain ⟨R⟩ := simultaneousReturn s hs W hcapacity lower upper hlegal hprod
  let P := fun σ ↦ SimultaneousReturn.normalizedPrefix W R.transitions
    R.rho R.tau R.q σ (ChebyshevGeometry.size s)
  have hW : ∃ V : Set ℝ, IsOpen V ∧ Set.Icc lower upper ⊆ V ∧
      ContDiffOn ℝ 1 W.eval V := by
    obtain ⟨_, hopen, _, _, _, _, _, _, hanalytic, _, _⟩ := W.word_legal_domain
    refine ⟨{x | W.LegalOn {x}}, hopen, ?_, hanalytic.contDiffOn hopen.uniqueDiffOn⟩
    intro x hx y hy k hk
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact hlegal.2.2 x hx k hk
  obtain ⟨hstable, _⟩ := hyperbolicPersistence lower upper R.epsilon
    hlegal.1 hlegal.2.1 R.epsilon_pos W.eval P hW
    (fun σ hσ ↦ ⟨R.inputDomain, R.inputDomain_open, R.inputDomain_contains,
      R.prefix_regular σ hσ _ le_rfl⟩)
    R.return_values R.return_derivatives M p hp_injective hp_interior hp_fixed hp_hyperbolic
  obtain ⟨l, u, η, hη, hηmax, hinterval, _, hstable⟩ := hstable
  let σ := η / 2
  have hσ : σ ∈ Set.Ioo 0 η := ⟨half_pos hη, half_lt_self hη⟩
  have hσε : σ ∈ Set.Ioo 0 R.epsilon := ⟨hσ.1, hσ.2.trans_le hηmax⟩
  obtain ⟨x, hxinj, hx⟩ := hstable σ hσ
  have hxU (r : Fin M) : x r ∈ R.inputDomain := by
    apply R.inputDomain_contains
    exact ⟨((hinterval r).1.trans (hx r).1.1).le,
      ((hx r).1.2.trans (hinterval r).2.2.2).le⟩
  let X := HostSourceFamily.polynomialField R.source R.T (R.q σ) (R.tau σ)
  let e := HostSourceFamily.last s
  let S := (R.gaps.localData e).crossSection
  let c := HostSectionGaps.movingCenter R.gaps (R.q σ, R.tau σ) e
  have hdata (z : ℝ) (hz : z ∈ R.inputDomain) :
      c + σ * z ∈ Set.Ioo (-S.radius) S.radius ∧
      c + σ * P σ z ∈ Set.Ioo (-S.radius) S.radius ∧
      0 < R.returnTime σ z ∧
      IsIntegralCurveOn (R.returnPath σ z) (fun _ ↦ Hilbert16Target.fieldValue X)
        (Set.Icc 0 (R.returnTime σ z)) ∧
      R.returnPath σ z 0 = S.parametrization (c + σ * z) ∧
      R.returnPath σ z (R.returnTime σ z) = S.parametrization (c + σ * P σ z) ∧
      ∀ t ∈ Set.Ioo 0 (R.returnTime σ z), R.returnPath σ z t ∉ S.image := by
    obtain ⟨_, hin, hout, htime, hode, hstart, hend, havoid⟩ := R.first_return σ hσε z hz
    rw [R.return_conjugacy σ hσε z hz] at hout hend
    refine ⟨?_, ?_, htime, hode, hstart, hend, havoid⟩
    · change -S.radius - c < σ * z ∧ σ * z < S.radius - c at hin
      constructor <;> linarith [hin.1, hin.2]
    · change -S.radius - c < σ * P σ z ∧ σ * P σ z < S.radius - c at hout
      constructor <;> linarith [hout.1, hout.2]
  refine ⟨X, fun r ↦ R.returnPath σ (x r) '' Set.Icc 0 (R.returnTime σ (x r)),
    R.degree_bound (R.q σ) (R.tau σ), ?_, ?_⟩
  · have hSinj : Set.InjOn S.parametrization (Set.Ioo (-S.radius) S.radius) := by
      intro a ha b hb hab
      exact (S.left_inverse a ha).symm.trans ((congrArg S.coordinate hab).trans
        (S.left_inverse b hb))
    have hscaledinj : Function.Injective (fun r ↦ c + σ * x r) := by
      intro a b hab
      apply hxinj
      exact (mul_left_cancel₀ (ne_of_gt hσ.1)) (add_left_cancel hab)
    exact (closedReturnImages (Set.Ioo (-S.radius) S.radius) S.parametrization hSinj
      (fun r ↦ c + σ * x r) hscaledinj (fun r ↦ (hdata (x r) (hxU r)).1)
      (fun r ↦ R.returnTime σ (x r)) (fun r ↦ (hdata (x r) (hxU r)).2.2.1)
      (fun r ↦ R.returnPath σ (x r)) (fun r ↦ (hdata (x r) (hxU r)).2.2.2.2.1)
      (fun r ↦ by simpa only [(hx r).2.1] using (hdata (x r) (hxU r)).2.2.2.2.2.1)
      (fun r ↦ (hdata (x r) (hxU r)).2.2.2.2.2.2)).2
  · intro r
    have htrans : ∀ v ∈ Set.Ioo (-S.radius) S.radius,
        deriv S.parametrization v 0 * Hilbert16Target.fieldValue X (S.parametrization v) 1 -
          deriv S.parametrization v 1 *
            Hilbert16Target.fieldValue X (S.parametrization v) 0 ≠ 0 := by
      have ht := (R.gaps.localData e).transverse _ (R.parameters_mem σ hσε)
      dsimp only [HostSourceFamily.parameterField, HostSourceFamily.field] at ht
      exact ht
    exact c1FirstReturnCycle X S c σ hσ.1 htrans
      R.inputDomain R.inputDomain_open (P σ) (R.returnTime σ)
      (R.prefix_regular σ hσε _ le_rfl) (R.returnTime_regular σ hσε)
      (R.returnPath σ) (fun z hz ↦ (hdata z hz).1)
      (fun z hz ↦ (hdata z hz).2.1) (fun z hz ↦ (hdata z hz).2.2.1)
      (fun z hz ↦ (hdata z hz).2.2.2.1) (fun z hz ↦ (hdata z hz).2.2.2.2.1)
      (fun z hz ↦ (hdata z hz).2.2.2.2.2.1) (fun z hz ↦ (hdata z hz).2.2.2.2.2.2)
      (x r) (hxU r) (hx r).2.1 (hx r).2.2.1

end Hilbert16
