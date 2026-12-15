/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.ProjIcc

/-!
# Volterra operators on continuous endomorphism paths

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
lines 265–267 (variational equation) and 269–274 (regular transitions);
`coord/PROOF_ROUTE.md`, Section 2, item 4. DAG node: `G09D_VolterraOperatorBounds`.

This supplies the integral self-map and its two norm estimates for the
continuous-coefficient variational equation in `G09D_LinearVolterraDependence`.
The path space, operator norm, interval projection and Bochner integral are
Mathlib's existing objects. No parameter family or fixed point is assumed.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Hilbert16

/-- The Volterra assignment on compact continuous endomorphism paths has the
stated integral formula, normalization identities and two supremum-norm bounds.
If the coefficient norm is at most `L` and `h * L < 1`, it is a contraction in
the path variable on the whole complete path space.

Source: §2.4, lines 265–267 and 269–274, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`; `coord/PROOF_ROUTE.md`,
Section 2, item 4; the eight proof steps of `G09D_VolterraOperatorBounds`.

Here `I` is the compact subtype `[-h,h]`, `H` is its space of continuous paths
into `E →L[ℝ] E`, and `c` is the existing interval projection. The `let` bindings
are explicit aliases, with no new definitions or hidden function data. The
quantified witness `V` is specified pointwise by its integral formula. All
norms of paths are the ordinary supremum norm on `H`. The standard instances
make `End(E)` and `H` complete under the stated Banach-space hypothesis; `H`
contains the zero path. No finite-dimensional or nontriviality assumption on
`E` is needed. The coefficient perturbation estimate retains `‖b‖`, and the
nonnegative contraction constant is exactly `h * L`, including when `L = 0`.

Proof (to be formalized in stage 3):

1. Since `h > 0`, the interval contains zero and the projection is defined.
   Use the existing complete normed structures on `End(E)` and `H`. For the
   former, an operator-norm Cauchy sequence converges pointwise in `E`; its
   uniform Cauchy estimate makes the linear limit bounded and gives convergence
   in operator norm. For the latter, a Cauchy sequence of paths converges
   pointwise in `End(E)` and the same uniform estimate gives uniform convergence.
   The limit is continuous by the epsilon/3 argument. Compactness of `I`
   identifies the compact-convergence metric with the supremum-norm metric.

2. For `a,b ∈ H`, put `F_ab(u) = a(c(u)) ∘ b(c(u))`. The projection-continuity
   leaf and `Continuous.clm_comp` show that this is globally continuous. On
   each ordered finite interval, the continuous-interval-integrability leaf
   gives integrability; reversing the two integrability conditions treats the
   opposite orientation. Thus it is interval integrable for every pair of
   endpoints. Global integrability over all of the real line is not required.

3. Apply `intervalIntegral.continuous_primitive` with codomain `End(E)`, base
   point zero and the interval-integrability facts from step 2. Its measure
   hypothesis holds because volume has null singletons. Add the constant
   identity operator and restrict this continuous primitive to `I`. Bundling
   the resulting continuous function defines `V(a,b)` with exactly the formula
   below, for every `a,b`, independently of any fixed-point assertion.

4. When `b = 0`, the integrand is zero because each operator maps zero to zero;
   hence `V(a,0)` is the constant identity path. At the distinguished zero time,
   the equal-endpoint integral is zero, so `V(a,b)(0) = Id`. Neither argument
   uses the identity norm being one, so the zero Banach space is included.

5. `ContinuousMap.norm_le` applied with bound `‖p‖` gives `‖p(x)‖ ≤ ‖p‖` for
   each path `p` and each `x ∈ I`. By linearity, the difference integrands are
   `a(c(u)) ∘ (b-c)(c(u))` and `(a-c)(c(u)) ∘ b(c(u))`, respectively.
   `ContinuousLinearMap.opNorm_comp_le` and these pointwise bounds give the
   respective global bounds `‖a‖ * ‖b-c‖` and `‖a-c‖ * ‖b‖`. This keeps
   the composition order, without assuming commutativity. Since `c(u) ∈ I`
   for every real `u`, the bounds hold on either oriented integration interval.

6. Subtract the formulas for `V(a,b)` and `V(a,c)`. Cancel the identity terms
   and apply `intervalIntegral.integral_sub`, using integrability of both
   original integrands from step 2. The interval-integral-norm leaf bounds the
   resulting integral at `t` by `(‖a‖ * ‖b-c‖) * |t|`. For `t ∈ I`,
   `|t| ≤ h`; multiplication by the nonnegative bound and reassociation give
   `h * ‖a‖ * ‖b-c‖`. The reverse implication of `ContinuousMap.norm_le`
   gives the first path-norm estimate. This argument also covers negative time
   and both boundary points.

7. Repeat the subtraction for `V(a,b)` and `V(c,b)`, now using the second
   difference-integrand bound. The integral-norm leaf gives
   `(‖a-c‖ * ‖b‖) * |t| ≤ h * ‖a-c‖ * ‖b‖`. Apply the path-norm
   equivalence with this nonnegative constant to obtain the second estimate.
   The factor `‖b‖` is retained; no uniform perturbation bound over all paths
   is asserted.

8. For `L ≥ 0`, `‖a‖ ≤ L` and `h * L < 1`, form the nonnegative real
   constant `q = h * L`. Step 6 bounds the distance between `V(a,b)` and
   `V(a,c)` by `q * dist(b,c)`. By the norm-distance identity and the
   finite-distance characterization of `LipschitzWith`, this is a Lipschitz
   bound on all of `H`. Together with `q < 1`, it is exactly `ContractingWith`.
   The complete, nonempty domain is supplied by step 1 and the self-map by
   step 3; no auxiliary invariant ball is required.
-/
theorem volterraOperatorBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (hh : 0 < h) :
    let I : Set ℝ := Icc (-h) h
    let H := C(I, E →L[ℝ] E)
    let c : ℝ → I := projIcc (-h) h ((neg_nonpos.mpr hh.le).trans hh.le)
    let t₀ : I := ⟨0, neg_nonpos.mpr hh.le, hh.le⟩
    ∃ V : H → H → H,
      (∀ (a b : H) (t : I),
        V a b t = ContinuousLinearMap.id ℝ E +
          ∫ u in (0 : ℝ)..(t : ℝ), (a (c u)).comp (b (c u))) ∧
      (∀ a : H, V a 0 = ContinuousMap.const I (ContinuousLinearMap.id ℝ E)) ∧
      (∀ a b : H, V a b t₀ = ContinuousLinearMap.id ℝ E) ∧
      (∀ a b c : H, ‖V a b - V a c‖ ≤ h * ‖a‖ * ‖b - c‖) ∧
      (∀ a b c : H, ‖V a b - V c b‖ ≤ h * ‖a - c‖ * ‖b‖) ∧
      (∀ (a : H) (L : ℝ) (hL : 0 ≤ L), ‖a‖ ≤ L → h * L < 1 →
        ContractingWith (⟨h * L, mul_nonneg hh.le hL⟩ : ℝ≥0) (V a)) := by
  dsimp only
  let I : Set ℝ := Icc (-h) h
  let H := C(I, E →L[ℝ] E)
  let c : ℝ → I := projIcc (-h) h ((neg_nonpos.mpr hh.le).trans hh.le)
  let F (a b : H) (u : ℝ) := (a (c u)).comp (b (c u))
  have hF (a b : H) : Continuous (F a b) :=
    (a.continuous.comp continuous_projIcc).clm_comp
      (b.continuous.comp continuous_projIcc)
  have hInt (a b : H) (s t : ℝ) :
      IntervalIntegrable (F a b) MeasureTheory.volume s t := by
    rcases le_total s t with hst | hts
    · exact (hF a b).continuousOn.intervalIntegrable_of_Icc hst
    · exact ((hF a b).continuousOn.intervalIntegrable_of_Icc hts).symm
  let V (a b : H) : H :=
    ⟨fun t ↦ ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..(t : ℝ), F a b u,
      continuous_const.add
        ((intervalIntegral.continuous_primitive (hInt a b) 0).comp continuous_subtype_val)⟩
  have hV (a b : H) (t : I) :
      V a b t = ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..(t : ℝ), F a b u := rfl
  have habs (t : I) : |(t : ℝ)| ≤ h := abs_le.mpr t.property
  have hright (a b d : H) : ‖V a b - V a d‖ ≤ h * ‖a‖ * ‖b - d‖ := by
    apply (ContinuousMap.norm_le (V a b - V a d)
      (mul_nonneg (mul_nonneg hh.le (norm_nonneg a)) (norm_nonneg (b - d)))).mpr
    intro t
    change ‖V a b t - V a d t‖ ≤ _
    rw [hV, hV, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hInt a b 0 t) (hInt a d 0 t)]
    have hbound (u : ℝ) : ‖F a b u - F a d u‖ ≤ ‖a‖ * ‖b - d‖ := by
      dsimp only [F]
      rw [← ContinuousLinearMap.comp_sub]
      exact ((a (c u)).opNorm_comp_le _).trans
        (mul_le_mul (a.norm_coe_le_norm _) ((b - d).norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg a))
    calc
      _ ≤ (‖a‖ * ‖b - d‖) * |(t : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ ↦ hbound u)
      _ ≤ (‖a‖ * ‖b - d‖) * h :=
        mul_le_mul_of_nonneg_left (by simpa using habs t)
          (mul_nonneg (norm_nonneg a) (norm_nonneg (b - d)))
      _ = h * ‖a‖ * ‖b - d‖ := by ring
  have hleft (a b d : H) : ‖V a b - V d b‖ ≤ h * ‖a - d‖ * ‖b‖ := by
    apply (ContinuousMap.norm_le (V a b - V d b)
      (mul_nonneg (mul_nonneg hh.le (norm_nonneg (a - d))) (norm_nonneg b))).mpr
    intro t
    change ‖V a b t - V d b t‖ ≤ _
    rw [hV, hV, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hInt a b 0 t) (hInt d b 0 t)]
    have hbound (u : ℝ) : ‖F a b u - F d b u‖ ≤ ‖a - d‖ * ‖b‖ := by
      dsimp only [F]
      rw [← ContinuousLinearMap.sub_comp]
      exact ((a (c u) - d (c u)).opNorm_comp_le _).trans
        (mul_le_mul ((a - d).norm_coe_le_norm _) (b.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg (a - d)))
    calc
      _ ≤ (‖a - d‖ * ‖b‖) * |(t : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ ↦ hbound u)
      _ ≤ (‖a - d‖ * ‖b‖) * h :=
        mul_le_mul_of_nonneg_left (by simpa using habs t)
          (mul_nonneg (norm_nonneg (a - d)) (norm_nonneg b))
      _ = h * ‖a - d‖ * ‖b‖ := by ring
  refine ⟨V, fun _ _ _ ↦ rfl, ?_, ?_, hright, hleft, ?_⟩
  · intro a
    apply ContinuousMap.ext
    intro t
    change ContinuousLinearMap.id ℝ E +
      (∫ u in (0 : ℝ)..(t : ℝ), (a (c u)).comp 0) = ContinuousLinearMap.id ℝ E
    simp
  · intro a b
    simp [V]
  · intro a L hL ha hsmall
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul (fun b d ↦ ?_)⟩
    rw [@dist_eq_norm H _ (V a b) (V a d), @dist_eq_norm H _ b d]
    exact (hright a b d).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hh.le)
        (norm_nonneg (b - d)))

end Hilbert16
