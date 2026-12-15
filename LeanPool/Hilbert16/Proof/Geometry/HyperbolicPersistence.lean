/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Analysis.FiniteSimpleZeroStability
public import LeanPool.Hilbert16.Proof.Geometry.ClosedReturnImages

/-!
# Persistence of finitely many simple return fixed points

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280,
especially the final sentence of the host proof at line 280.
DAG node: `G12_HyperbolicPersistence`.

The scalar conclusion retains one approximation parameter for every selected fixed point.
The geometric conclusion distinguishes actual closed return-trajectory images on a common
section. It then identifies these images with the ranges of supplied genuine periodic ODE
extensions. Periodic extension, isolation and the Floquet identity remain the separate
`G14_FloquetOrbitBridge` obligations. The field and periodic-orbit definitions below are the
existing frozen definitions from `Hilbert16.Target`.
-/

@[expose] public section

namespace Hilbert16

/-- Finitely many simple fixed points persist under uniform convergence of values and
derivatives; actual first-return arcs based at distinct section points have distinct images.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280,
especially line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
This is DAG node `G12_HyperbolicPersistence`.

The first conclusion chooses all closed isolating intervals and one positive threshold before
the approximation parameter `σ`. For each sufficiently small positive `σ`, every selected
interval contains exactly one fixed point, in its interior, whose return derivative differs
from one. This is a simple zero of the fixed-point displacement. Actual planar return
multipliers are positive; for arbitrary real maps no assertion about absolute multiplier
values is intended. The open neighborhoods witnessing `C¹` regularity may depend on `σ`, and
no regularity in that parameter or self-map property of `[a,b]` is required.

The second conclusion can be used with any injective family `x` supplied by the first one.
It requires one polynomial field `X`, a common section parametrization injective on `U`,
genuine ODE arcs of `X`, positive travel times, closed endpoints and no intermediate hit of
the entire section image. It records exactly the section intersection of each arc image and
their injectivity. The stronger smooth embedding and transversality data used by G11 to
construct these arcs are unnecessary for this image argument, so only their injectivity
consequence is requested here. In a rescaled return, compose the physical section with the
same positive affine scale at its start and end, as in G13.

The last implication consumes actual `PeriodicSolution` witnesses that agree with these arcs
over the full stated period. It proves their range identities and supplies `PeriodicOrbit`
witnesses for the same injective image family and the same field. It neither constructs a
periodic extension from arbitrary closed maps nor replaces isolation or the divergence
condition in the frozen `HyperbolicLimitCycle` predicate.

Proof, following the eight steps of the DAG node:

1. If `M = 0`, choose the empty endpoint and point families and `η = σmax`. All indexed
   scalar and geometric assertions are vacuous. If `M > 0`, any specified point in `(a,b)`
   gives `a < b`, the nondegeneracy required by `C07_FiniteSimpleZeroStability`. Thus the
   input interval is allowed to be a singleton when the fixed-point family is empty.

2. Set `f(x) = W(x) - x` and `Fσ(x) = P σ x - x`. The open-neighborhood regularity gives
   ordinary differentiability at every point of `[a,b]`. Addition and the derivative of
   `-id` give `f' = W' - 1` and `Fσ' = (P σ)' - 1` there. Each specified `p r` is therefore
   a simple zero of the `C¹` function `f` in `(a,b)`.

3. Apply `C07_FiniteSimpleZeroStability` to `f` and the distinct `p r`. It gives pairwise
   disjoint nondegenerate closed intervals `[l r,u r]` inside `(a,b)`, with `p r` in each
   interior, and one positive error tolerance `ε`. A displacement that is `ε`-close in
   values and derivatives has a unique zero on each interval, in its interior, with
   nonzero derivative. The derivative margins and strict endpoint signs in C07 ensure
   uniqueness on the entire closed interval, including exclusion of its endpoints.

4. The value and derivative errors for `Fσ-f` are exactly those for `P σ-W`. Apply the
   metric uniform-convergence characterization to both assumed limits with tolerance
   `ε/2`. Intersect the two eventual sets with `0 < σ < σmax`. The positive-side
   neighborhood criterion gives a positive `η`, which can be decreased to at most `σmax`,
   such that both errors are pointwise less than `ε/2` throughout `[a,b] for every
   `0 < σ < η`. Their suprema are at most `ε/2 < ε`. This last half-tolerance step avoids
   confusing pointwise strict bounds with a strict supremum bound.

5. Fix any such one `σ`. C07 gives one simple zero in every interval; make these finitely
   many choices at this same parameter. They form `x : Fin M → ℝ`. Disjoint intervals give
   injectivity, and the displacement equations give the asserted fixed-point and derivative
   conditions. Uniqueness is local to each chosen closed interval; other fixed points are
   allowed. Neither continuous dependence of this choice on `σ` nor a different parameter
   for each root is needed.

6. For the geometric clause, freeze one `X` and the supplied finite ODE arcs. The endpoint
   equations express actual returns to the corresponding starting section points, and
   the no-intermediate-hit condition expresses first return to the common section image.
   These are geometric inputs supplied by G11 in the host application, not consequences
   of uniform approximation. The image argument itself works for any injective starting
   coordinates and uses no global flow or minimal-period theorem.

7. Apply `G12_ClosedReturnImages`. Each starting point belongs to both its arc image and
   the section image. Conversely, a point of their intersection is reached at some
   `t ∈ [0,T r]`. At `t = 0` or `t = T r` the endpoint equations give that starting point;
   for `0 < t < T r` the avoidance hypothesis gives a contradiction. Hence the intersection
   is the singleton stated below. Equal images would give equal singleton intersections;
   section injectivity on `U` and injectivity of `x` then give equal indices.

8. For any supplied periodic extensions `Γ`, `Function.Periodic.image_Icc`, with positive
   period `T r` and base time zero, says that the global range of `Γ r` equals its image
   of `[0,T r]`. Agreement with `γ r` on that interval identifies this image with the
   already distinguished arc image `O r`. These equalities transfer injectivity to the
   global ranges. The supplied frozen `PeriodicSolution` witness and the range equality
   are precisely the witnesses required by `Hilbert16Target.PeriodicOrbit X (O r)`.
   G14 separately supplies the extensions and the isolation/Floquet data in the source
   application; no extra cycle predicate is introduced here.
-/
theorem hyperbolicPersistence
    (a b σmax : ℝ) (_ha : 0 < a) (hab : a ≤ b) (hσmax : 0 < σmax)
    (W : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (hW : ∃ V : Set ℝ,
      IsOpen V ∧ Set.Icc a b ⊆ V ∧ ContDiffOn ℝ 1 W V)
    (hP : ∀ σ ∈ Set.Ioo 0 σmax, ∃ V : Set ℝ,
      IsOpen V ∧ Set.Icc a b ⊆ V ∧ ContDiffOn ℝ 1 (P σ) V)
    (hvalue : TendstoUniformlyOn P W (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc a b))
    (hderiv : TendstoUniformlyOn (fun σ ↦ deriv (P σ)) (deriv W)
      (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc a b))
    (M : ℕ) (p : Fin M → ℝ) (hp_injective : Function.Injective p)
    (hp_interior : ∀ r, p r ∈ Set.Ioo a b)
    (hp_fixed : ∀ r, W (p r) = p r)
    (hp_simple : ∀ r, deriv W (p r) ≠ 1) :
    (∃ (l u : Fin M → ℝ) (η : ℝ),
      0 < η ∧ η ≤ σmax ∧
      (∀ r, a < l r ∧ l r < p r ∧ p r < u r ∧ u r < b) ∧
      (∀ r s, r ≠ s → Disjoint (Set.Icc (l r) (u r)) (Set.Icc (l s) (u s))) ∧
      ∀ σ ∈ Set.Ioo 0 η, ∃ x : Fin M → ℝ,
        Function.Injective x ∧
        ∀ r, x r ∈ Set.Ioo (l r) (u r) ∧
          P σ (x r) = x r ∧ deriv (P σ) (x r) ≠ 1 ∧
          ∀ y ∈ Set.Icc (l r) (u r), P σ y = y → y = x r) ∧
    (∀ (X : Hilbert16Target.PolynomialVectorField)
      (U : Set ℝ) (ι : ℝ → Hilbert16Target.Plane)
      (x : Fin M → ℝ) (T : Fin M → ℝ)
      (γ : Fin M → ℝ → Hilbert16Target.Plane),
      Set.InjOn ι U → Function.Injective x → (∀ r, x r ∈ U) →
      (∀ r, 0 < T r) →
      (∀ r, ContinuousOn (γ r) (Set.Icc 0 (T r))) →
      (∀ r, ∀ t ∈ Set.Icc 0 (T r),
        HasDerivWithinAt (γ r) (Hilbert16Target.fieldValue X (γ r t))
          (Set.Icc 0 (T r)) t) →
      (∀ r, γ r 0 = ι (x r)) →
      (∀ r, γ r (T r) = ι (x r)) →
      (∀ r, ∀ t ∈ Set.Ioo 0 (T r), γ r t ∉ ι '' U) →
      let O : Fin M → Set Hilbert16Target.Plane :=
        fun r ↦ (γ r) '' Set.Icc 0 (T r)
      (∀ r, O r ∩ (ι '' U) = {ι (x r)}) ∧
      Function.Injective O ∧
      ∀ Γ : Fin M → ℝ → Hilbert16Target.Plane,
        (∀ r, Hilbert16Target.PeriodicSolution X (Γ r) (T r)) →
        (∀ r, Set.EqOn (Γ r) (γ r) (Set.Icc 0 (T r))) →
        (∀ r, Set.range (Γ r) = O r) ∧
        Function.Injective (fun r ↦ Set.range (Γ r)) ∧
        ∀ r, Hilbert16Target.PeriodicOrbit X (O r)) := by
  constructor
  · by_cases hM : M = 0
    · subst M
      refine ⟨p, p, σmax, hσmax, le_rfl, ?_, ?_, ?_⟩
      · intro r
        exact Fin.elim0 r
      · intro r
        exact Fin.elim0 r
      · intro σ hσ
        refine ⟨p, hp_injective, ?_⟩
        intro r
        exact Fin.elim0 r
    · have hab' : a < b := by
        let r : Fin M := ⟨0, Nat.pos_of_ne_zero hM⟩
        exact lt_trans (hp_interior r).1 (hp_interior r).2
      obtain ⟨U, hU, hIU, hCW⟩ := hW
      have hWderiv (x : ℝ) (hx : x ∈ Set.Icc a b) :
          deriv (fun y ↦ W y - y) x = deriv W x - 1 := by
        have hd := hCW.differentiableOn_one.differentiableAt (hU.mem_nhds (hIU hx))
        simpa only [sub_eq_add_neg, id_eq] using
          (hd.hasDerivAt.fun_add (hasDerivAt_id x).fun_neg).deriv
      obtain ⟨l, u, ε, hε, hinterval, hdisjoint, hstable⟩ :=
        finiteSimpleZeroStability a b hab' (fun y ↦ W y - y)
          ⟨U, hU, hIU, hCW.sub contDiffOn_id⟩ M p hp_injective hp_interior
          (fun r ↦ sub_eq_zero.mpr (hp_fixed r))
          (fun r ↦ by
            rw [hWderiv (p r) (Set.Ioo_subset_Icc_self (hp_interior r))]
            exact sub_ne_zero.mpr (hp_simple r))
      have hεhalf : 0 < ε / 2 := half_pos hε
      have hv := (Metric.tendstoUniformlyOn_iff.mp hvalue) (ε / 2) hεhalf
      have hd := (Metric.tendstoUniformlyOn_iff.mp hderiv) (ε / 2) hεhalf
      obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hv.and hd)
      refine ⟨l, u, min δ σmax, lt_min hδ hσmax, min_le_right _ _,
        hinterval, hdisjoint, ?_⟩
      intro σ hσ
      have hσmax' : σ ∈ Set.Ioo 0 σmax :=
        ⟨hσ.1, lt_of_lt_of_le hσ.2 (min_le_right _ _)⟩
      have hσδ : σ ∈ Set.Ioo 0 δ :=
        ⟨hσ.1, lt_of_lt_of_le hσ.2 (min_le_left _ _)⟩
      obtain ⟨hvσ, hdσ⟩ := hsmall hσδ
      obtain ⟨V, hV, hIV, hCP⟩ := hP σ hσmax'
      have hPderiv (x : ℝ) (hx : x ∈ Set.Icc a b) :
          deriv (fun y ↦ P σ y - y) x = deriv (P σ) x - 1 := by
        have hdP := hCP.differentiableOn_one.differentiableAt (hV.mem_nhds (hIV hx))
        simpa only [sub_eq_add_neg, id_eq] using
          (hdP.hasDerivAt.fun_add (hasDerivAt_id x).fun_neg).deriv
      have hIne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
      have hvSup :
          sSup ((fun x ↦ |(P σ x - x) - (W x - x)|) '' Set.Icc a b) < ε := by
        apply lt_of_le_of_lt (csSup_le (hIne.image _) ?_) (half_lt_self hε)
        rintro _ ⟨x, hx, rfl⟩
        have hvx := hvσ x hx
        rw [Real.dist_eq, abs_sub_comm] at hvx
        simpa only [sub_sub_sub_cancel_right] using hvx.le
      have hdSup :
          sSup ((fun x ↦ |deriv (fun y ↦ P σ y - y) x -
            deriv (fun y ↦ W y - y) x|) '' Set.Icc a b) < ε := by
        apply lt_of_le_of_lt (csSup_le (hIne.image _) ?_) (half_lt_self hε)
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [hPderiv x hx, hWderiv x hx, sub_sub_sub_cancel_right]
        have hdx := hdσ x hx
        rw [Real.dist_eq, abs_sub_comm] at hdx
        exact hdx.le
      obtain ⟨x, hxinj, hx⟩ := hstable (fun y ↦ P σ y - y)
        ⟨V, hV, hIV, hCP.sub contDiffOn_id⟩ hvSup hdSup
      refine ⟨x, hxinj, ?_⟩
      intro r
      obtain ⟨hxr, hfixed, hsimple, hunique⟩ := hx r
      have hxrI : x r ∈ Set.Icc a b :=
        ⟨le_of_lt (lt_trans (hinterval r).1 hxr.1),
          le_of_lt (lt_trans hxr.2 (hinterval r).2.2.2)⟩
      refine ⟨hxr, sub_eq_zero.mp hfixed, ?_, ?_⟩
      · rw [hPderiv (x r) hxrI] at hsimple
        exact sub_ne_zero.mp hsimple
      · intro y hy hfixedy
        exact hunique y hy (sub_eq_zero.mpr hfixedy)
  · intro X U ι x T γ hι hx hxU hT _hcont _hode hstart hend havoid
    obtain ⟨hsection, himages⟩ :=
      closedReturnImages U ι hι x hx hxU T hT γ hstart hend havoid
    refine ⟨hsection, himages, ?_⟩
    intro Γ hΓ hagree
    have hrange (r : Fin M) : Set.range (Γ r) = γ r '' Set.Icc 0 (T r) := by
      calc
        Set.range (Γ r) = Γ r '' Set.Icc 0 (T r) := by
          simpa only [zero_add] using ((hΓ r).2.1.image_Icc (hT r) 0).symm
        _ = γ r '' Set.Icc 0 (T r) := (hagree r).image_eq
    refine ⟨hrange, ?_, ?_⟩
    · intro r s hrs
      apply himages
      simpa only [hrange] using hrs
    · intro r
      exact ⟨Γ r, T r, hΓ r, hrange r⟩

end Hilbert16
