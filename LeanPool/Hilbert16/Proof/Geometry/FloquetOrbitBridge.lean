/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Geometry.ClosedReturnImages
public import Mathlib.Algebra.Field.Periodic
public import LeanPool.Hilbert16.Proof.Geometry.ClosedOrbitExtension
public import LeanPool.Hilbert16.Proof.Geometry.ReturnMultiplierIdentity
public import LeanPool.Hilbert16.Proof.Geometry.ReturnOrbitIsolation

/-!
# From transverse first returns to the frozen limit-cycle predicate

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280,
especially the final sentence of `thm:host`; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14_FloquetOrbitBridge`.

The source concludes that the persisted return fixed points give distinct hyperbolic
isolated cycles. This module states the bridge to the existing definitions in
`Hilbert16.Target`, including global periodic solutions, open-set isolation and the
divergence integral in physical time. The missing analytic arguments are the explicit
G14A–G14D proof obligations; no replacement orbit or return-map definition is introduced.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- An actual smooth transverse first-return family converts every fixed point with
derivative different from one into a hyperbolic isolated periodic orbit of the same field.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280,
especially the last sentence at line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
This is DAG node `G14_FloquetOrbitBridge`. The seven steps below expand the source's
unproved orbit, isolation and multiplier bridge without changing its host construction.

`I` and `V` are open real intervals, with `V ⊆ I`. The total functions below are constrained
only on their indicated domains. The section `ι` is a smooth topological embedding on `I`;
the displayed nonzero two-dimensional determinant expresses transversality to the actual
polynomial field. The trajectory `η t u` starts at `ι u`, and `τ u` is its positive first
return time to the entire section `ι '' I`, with endpoint coordinate `P u`. The open set
`Ω` contains every closed flight strip and records a genuine smooth ODE neighborhood,
including the endpoints. There is no assertion of a complete flow for other initial data.

The first conclusion is pointwise in every hyperbolic fixed coordinate `a`. Its period is
exactly `τ a`, its orbit set `O a` is the closed flight image, and its multiplier identity
uses the frozen polynomial divergence and the physical-time solution. Isolation and the
full frozen `HyperbolicLimitCycle` predicate are both retained. The second conclusion
distinguishes finite families of closed orbit images on the common section. This last
set argument needs only fixed points, not their derivative inequality. It also applies
to an empty family. Neither `P V ⊆ V` nor a common period across the family is assumed.

Proof, following the seven steps of the DAG node:

1. Use `G14D_PolynomialJacobian` to show that `fieldValue X` is smooth, with Jacobian
   entries `eval z (pderiv j (X i))`. The trace is exactly `divergence X z` and is
   continuous. Polynomial smoothness supplies local Lipschitz bounds on compact balls.
   `G09D_SmoothODEDependence` supplies the smooth local flow near each compact reference
   segment, and uniqueness identifies it with the supplied family `η`. Transversality
   implies that the field at `ι a` is nonzero. The positivity hypothesis gives `τ a > 0`.

2. At a fixed point `a`, the endpoint identities give `η (τ a) a = η 0 a`. Apply
   `G14A_ClosedOrbitExtension` to this closed segment. Periodically repeat it using
   residues modulo `τ a`. At each seam, local uniqueness identifies the two neighboring
   solution pieces, proving smoothness and the ODE there as well as away from the seams.
   The nonzero initial velocity excludes constancy. This gives a global `PeriodicSolution`
   `γ` with period `τ a`, agreement on the closed flight interval, and range `O a`.
   No earlier section hit and uniqueness also give an embedded regular circle.

3. Apply `G14B_ReturnMultiplierIdentity` to this family in the same starting and ending
   section chart. Along the closed solution the initial-state derivative `J` of the flow
   satisfies `J' = A J`, `J(0) = Id`, where `A` is the Jacobian from step 1. Differentiating
   the two-by-two determinant gives `(det J)' = trace(A) * det J`; an integrating factor
   gives `det J(τ a) = exp(∫ divergence)`. Differentiating the return endpoint equation
   includes the term `fieldValue X (ι a) * τ'(a)`. Taking the determinant with the field
   vector eliminates this term. The flow carries that vector to itself after the closed
   period, and transversality permits cancellation of the section tangent determinant.
   Thus `P'(a) = det J(τ a) = exp(∫ divergence) > 0`. Agreement on the closed interval
   makes this precisely the integral along `γ` appearing below.

4. If that integral were zero, its exponential would be one, contradicting `P'(a) ≠ 1`.
   Its integrability follows from continuity on the compact time interval. No time change
   or rescaled vector field is used for this identity.

5. Apply `G14C_ReturnOrbitIsolation`. By continuity, on a smaller interval around `a`,
   `P' > 0` and `P' - 1` has a fixed nonzero sign; hence `P - id` has its only zero there
   at `a`. A thin annular neighborhood of the embedded regular orbit has a phase coordinate
   increasing along the field. Align its phase cut with the short given transverse section.
   Every periodic orbit wholly contained in a smaller open annulus must cross this cut,
   and its successive hits follow the same return map in the chosen interval. A strictly
   increasing interval map has no nontrivial finite cycles: its iterates would otherwise
   be strictly increasing or strictly decreasing until returning to their starting point.
   Thus every such periodic orbit crosses at `a`; ODE uniqueness identifies its full image
   with `O a`. This gives the exact open-neighborhood clause of `IsolatedOrbit`, without
   assuming that the neighborhood or the coordinate interval is invariant.

6. Pair this isolation witness with `γ`, its positive period, periodicity, ODE equation,
   nonconstancy, range equality and nonzero divergence integral. These are exactly the
   existing fields of `Hilbert16Target.HyperbolicLimitCycle X (O a)`.

7. For a finite injective family of fixed coordinates, apply `closedReturnImages` to
   the same entire section and their positive flight times. Each closed image meets the
   section exactly at its starting point: interior times are excluded by `havoid`, and
   both endpoints are that starting point. Equal images therefore give equal section
   coordinates, hence equal indices. This also gives the singleton intersection in the
   first conclusion. `Function.Periodic.image_Icc` identifies these closed images with
   the global periodic ranges constructed in step 2. Derivative inequalities are not
   needed for this last set argument, and the finite family may be empty.
-/
theorem floquetOrbitBridge
    (X : Hilbert16Target.PolynomialVectorField)
    (I V : Set ℝ) (hI_open : IsOpen I) (hI_interval : Set.OrdConnected I)
    (hV_open : IsOpen V) (hV_interval : Set.OrdConnected V) (hVI : V ⊆ I)
    (ι : ℝ → Hilbert16Target.Plane)
    (hι_smooth : ContDiffOn ℝ ∞ ι I)
    (hι_embedding : Topology.IsEmbedding (fun u : I ↦ ι u))
    (htransverse : ∀ u ∈ I,
      Hilbert16Target.fieldValue X (ι u) 0 * deriv ι u 1 -
        Hilbert16Target.fieldValue X (ι u) 1 * deriv ι u 0 ≠ 0)
    (P τ : ℝ → ℝ) (hP_smooth : ContDiffOn ℝ ∞ P V)
    (hτ_smooth : ContDiffOn ℝ ∞ τ V) (hP_mem : ∀ u ∈ V, P u ∈ I)
    (hτ_pos : ∀ u ∈ V, 0 < τ u)
    (η : ℝ → ℝ → Hilbert16Target.Plane)
    (Ω : Set (ℝ × ℝ)) (hΩ_open : IsOpen Ω)
    (hstrip : ∀ u ∈ V, ∀ t ∈ Set.Icc 0 (τ u), (t, u) ∈ Ω)
    (hη_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.1 z.2) Ω)
    (hη_ode : ∀ z ∈ Ω,
      HasDerivAt (fun t ↦ η t z.2) (Hilbert16Target.fieldValue X (η z.1 z.2)) z.1)
    (hstart : ∀ u ∈ V, η 0 u = ι u)
    (hend : ∀ u ∈ V, η (τ u) u = ι (P u))
    (havoid : ∀ u ∈ V, ∀ t ∈ Set.Ioo 0 (τ u), η t u ∉ ι '' I) :
    let O : ℝ → Set Hilbert16Target.Plane :=
      fun u ↦ (fun t ↦ η t u) '' Set.Icc 0 (τ u)
    (∀ a ∈ V, P a = a → deriv P a ≠ 1 →
      ∃ γ : ℝ → Hilbert16Target.Plane,
        Set.EqOn γ (fun t ↦ η t a) (Set.Icc 0 (τ a)) ∧
        Hilbert16Target.PeriodicSolution X γ (τ a) ∧
        Set.range γ = O a ∧
        deriv P a = Real.exp (∫ t in (0 : ℝ)..τ a, Hilbert16Target.divergence X (γ t)) ∧
        0 < deriv P a ∧
        (∫ t in (0 : ℝ)..τ a, Hilbert16Target.divergence X (γ t)) ≠ 0 ∧
        Hilbert16Target.IsolatedOrbit X (O a) ∧
        Hilbert16Target.HyperbolicLimitCycle X (O a) ∧
        O a ∩ (ι '' I) = {ι a}) ∧
    (∀ (M : ℕ) (p : Fin M → ℝ),
      Function.Injective p → (∀ r, p r ∈ V) → (∀ r, P (p r) = p r) →
        Function.Injective (fun r ↦ O (p r))) := by
  dsimp only
  have hι_inj : Set.InjOn ι I := Set.injOn_iff_injective.mpr hι_embedding.injective
  constructor
  · intro a ha hfix hhyper
    have hT := hτ_pos a ha
    -- The open flight domain contains an open time interval around the closed flight.
    have hslice : IsOpen {t : ℝ | (t, a) ∈ Ω} :=
      hΩ_open.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨l, r, hzero, hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hslice.mem_nhds (hstrip a ha 0 ⟨le_rfl, hT.le⟩))
    obtain ⟨l', r', hlast, hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hslice.mem_nhds (hstrip a ha (τ a) ⟨hT.le, le_rfl⟩))
    have hJ : ∀ t ∈ Set.Ioo l r', (t, a) ∈ Ω := by
      intro t ht
      by_cases ht0 : t < 0
      · exact hleft ⟨ht.1, ht0.trans hzero.2⟩
      by_cases htT : τ a < t
      · exact hright ⟨hlast.1.trans htT, ht.2⟩
      exact hstrip a ha t ⟨le_of_not_gt ht0, le_of_not_gt htT⟩
    have hsegment : Set.Icc 0 (τ a) ⊆ Set.Ioo l r' := by
      intro t ht
      exact ⟨hzero.1.trans_le ht.1, ht.2.trans_lt hlast.2⟩
    have hsmooth : ContDiffOn ℝ ∞ (fun t ↦ η t a) (Set.Ioo l r') :=
      hη_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn hJ
    have hclosed : η (τ a) a = η 0 a := by
      rw [hend a ha, hfix, hstart a ha]
    have hregular : Hilbert16Target.fieldValue X (η 0 a) ≠ 0 := by
      rw [hstart a ha]
      intro hz
      have ht := htransverse a (hVI ha)
      simp only [hz, Pi.zero_apply, zero_mul, sub_self, ne_eq, not_true_eq_false] at ht
    obtain ⟨γ, _, _, hagree, hperiodic, hrange, hγ_regular, hsection⟩ :=
      closedOrbitExtension X (τ a) hT (Set.Ioo l r') isOpen_Ioo
        (inferInstance : Set.OrdConnected (Set.Ioo l r')) hsegment
        (fun t ↦ η t a) hsmooth (fun t ht ↦ hη_ode (t, a) (hJ t ht))
        hclosed hregular
    obtain ⟨hmult, hpos, hnonzero⟩ := returnMultiplierIdentity X I V
      hI_open hI_interval hV_open hV_interval hVI ι hι_smooth hι_embedding htransverse
      P τ hP_smooth hτ_smooth hP_mem hτ_pos η Ω hΩ_open hstrip hη_smooth hη_ode
      hstart hend a ha hfix
    have hintegral :
        (∫ t in (0 : ℝ)..τ a, Hilbert16Target.divergence X (γ t)) =
          ∫ t in (0 : ℝ)..τ a, Hilbert16Target.divergence X (η t a) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT.le] at ht
      exact congrArg (Hilbert16Target.divergence X) (hagree ht)
    have hγ_start : γ 0 = ι a :=
      (hagree ⟨le_rfl, hT.le⟩).trans (hstart a ha)
    have hγ_avoid : ∀ t ∈ Set.Ioo 0 (τ a), γ t ∉ ι '' I := by
      intro t ht
      rw [hagree ⟨ht.1.le, ht.2.le⟩]
      exact havoid a ha t ht
    have hisolated := returnOrbitIsolation X γ (τ a) hperiodic hγ_regular
      I V hI_open hI_interval hV_open hV_interval hVI a ha ι hι_smooth
      hι_embedding htransverse hγ_start hγ_avoid P τ hP_smooth hτ_smooth hP_mem
      hτ_pos hfix rfl η Ω hΩ_open hstrip hη_smooth hη_ode hstart hend havoid
      hpos hhyper
    rw [hrange] at hisolated
    have hnonzero' :
        (∫ t in (0 : ℝ)..τ a, Hilbert16Target.divergence X (γ t)) ≠ 0 := by
      rw [hintegral]
      exact hnonzero hhyper
    refine ⟨γ, hagree, hperiodic, hrange, ?_, hpos, hnonzero', hisolated,
      ⟨hisolated, γ, τ a, hperiodic, hrange, hnonzero'⟩, ?_⟩
    · exact hintegral.symm ▸ hmult
    · rw [← hrange]
      exact (hsection I ι a hI_interval hι_inj (hVI ha) (hstart a ha)
        (havoid a ha)).2.2
  · intro M p hp hpV hpfix
    exact (closedReturnImages I ι hι_inj p hp (fun r ↦ hVI (hpV r))
      (fun r ↦ τ (p r)) (fun r ↦ hτ_pos (p r) (hpV r))
      (fun r t ↦ η t (p r)) (fun r ↦ hstart (p r) (hpV r))
      (fun r ↦ (hend (p r) (hpV r)).trans (congrArg ι (hpfix r)))
      (fun r t ht ↦ havoid (p r) (hpV r) t ht)).2

end Hilbert16
