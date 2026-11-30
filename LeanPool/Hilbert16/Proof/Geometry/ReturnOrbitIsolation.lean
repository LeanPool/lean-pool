/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import Mathlib.Analysis.ODE.ExistUnique
public import LeanPool.Hilbert16.Proof.Analysis.LocalReturnCycles
public import LeanPool.Hilbert16.Proof.Geometry.PeriodicTubeCapture

/-!
# Isolation of a periodic orbit from its transverse first-return map

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, the final sentence
of `thm:host`, line 280; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_ReturnOrbitIsolation`.

This is the isolation part of the source's passage from hyperbolic return fixed points
to isolated cycles. The conclusion is the existing `Hilbert16Target.IsolatedOrbit`,
which quantifies over every periodic orbit image contained in an open neighborhood.
The scalar exclusion and geometric capture arguments are the separate obligations
`G14C_LocalReturnCycles` and `G14C_PeriodicTubeCapture`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- A regular periodic solution whose actual transverse first return has positive
derivative different from one has an isolated orbit in the frozen target's sense.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 280,
the final assertion of `thm:host`; `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G14C_ReturnOrbitIsolation`. The proof below expands the isolation argument
omitted by the source, using the same polynomial field and the same first-return map.

The section and return-family hypotheses are those of `G14_FloquetOrbitBridge`.
`I` and `V` are open real intervals. Total functions describe data on these domains;
smoothness and the ODE are only required on the indicated open sets. In particular,
`Ω` contains the closed flight strip, including both endpoints. The reference solution
`γ` starts at `ι a`, has period `T = τ a`, and has no intervening hit on the entire
section `ι '' I`. Its agreement with `η · a` follows from ODE uniqueness and is not
an additional premise. Nonzero velocity is expressed using the existing `fieldValue`.

Proof:

1. Apply `G14C_LocalReturnCycles` to `P` on `V` at `a`. Smoothness on the open set
   gives continuity of `P'` near `a`. Choose `r > 0` with `[a-r,a+r] ⊆ V` so that
   `P' > 0` there and `P' - 1` has a constant nonzero sign. The mean-value theorem
   makes `P` strictly increasing and `P - id` strictly monotone or strictly antitone.
   Since `P a = a`, its only fixed point in `J = (a-r,a+r)` is `a`. Every finite
   closed `P`-chain contained in `J` is constant: otherwise the first unequal pair
   propagates strict increase or strict decrease through the chain, contradicting
   closure. Its constant value must therefore be `a`.

2. Apply `G14C_PeriodicTubeCapture` to precisely the supplied `X, γ, T, I, V, ι, a,
   P, τ, η, Ω` and this interval `J`. This geometric child gives an open `U` containing
   `range γ` such that every periodic solution wholly contained in `U` gives a finite
   closed first-return chain in `J`. Its construction uses uniqueness and the absence
   of earlier section hits to embed the reference circle, then constructs a thin
   annular chart with its phase-zero cut equal to the short given section. Phase speed
   along the field is positive after shrinking. The phase lift of a periodic solution
   advances by a positive integer number of turns. Consecutive cut hits follow the
   given actual first-return map and lie in `J`, which gives the required closed chain.
   The existence of this annulus and the capture assertion are conclusions of the
   geometric child, not extra hypotheses of the present theorem.

3. Let `O'` be any frozen `PeriodicOrbit X O'` contained in `U`, and unpack a witness
   `β, L` with `PeriodicSolution X β L` and `range β = O'`. Capture supplies `s : ℝ`,
   `m > 0`, and a chain `x` with `x m = x 0`, `x (k+1) = P (x k)` for `k < m`, all
   `x k ∈ J` for `k ≤ m`, and `β s = ι (x 0)`. Step 1 gives `x 0 = a`, hence
   `β s = γ 0`. The period `L` may be a repeated period; the integer `m` counts all
   turns, so no least-period premise is needed.

4. Fix any real `t` and choose `R > |t| + 1`. The curves `u ↦ β (s + u)` and `γ`
   solve the same autonomous ODE on `(-R,R)`, by the translation chain rule, and agree
   at zero. Their continuous images of `[-R,R]` are compact and lie together in a
   closed ball. `polynomialJacobian` supplies one nonnegative Lipschitz constant for
   `fieldValue X` on that ball. Apply `ODE_solution_unique_of_mem_Ioo` with initial
   time zero, this constant state ball and both trajectory membership conditions.
   It gives `β (s + t) = γ t`. Since `t` was arbitrary and real translation is a
   bijection, `range β = range γ`, hence `O' = range γ`.

5. The open set `U`, its containment of `range γ`, and the implication for every
   `PeriodicOrbit X O'` in steps 3–4 are exactly the clauses of the existing
   `Hilbert16Target.IsolatedOrbit X (Set.range γ)`.

Edge cases: both `0 < P'(a) < 1` and `1 < P'(a)` are covered. No condition
`P(V) ⊆ V`, invariant neighborhood, global completeness of the field, or minimal
period for a competing solution is used. At a center `P'(a) = 1` the hypothesis
correctly fails. The scalar map `x ↦ -x` has two-cycles, explaining why the positive
derivative input supplied by the separate multiplier theorem is retained here.
-/
theorem returnOrbitIsolation
    (X : Hilbert16Target.PolynomialVectorField)
    (γ : ℝ → Hilbert16Target.Plane) (T : ℝ)
    (hγ_periodic : Hilbert16Target.PeriodicSolution X γ T)
    (hγ_regular : ∀ t, Hilbert16Target.fieldValue X (γ t) ≠ 0)
    (I V : Set ℝ) (hI_open : IsOpen I) (hI_interval : Set.OrdConnected I)
    (hV_open : IsOpen V) (hV_interval : Set.OrdConnected V) (hVI : V ⊆ I)
    (a : ℝ) (ha : a ∈ V)
    (ι : ℝ → Hilbert16Target.Plane)
    (hι_smooth : ContDiffOn ℝ ∞ ι I)
    (hι_embedding : Topology.IsEmbedding (fun u : I ↦ ι u))
    (htransverse : ∀ u ∈ I,
      Hilbert16Target.fieldValue X (ι u) 0 * deriv ι u 1 -
        Hilbert16Target.fieldValue X (ι u) 1 * deriv ι u 0 ≠ 0)
    (hγ_start : γ 0 = ι a)
    (hγ_avoid : ∀ t ∈ Set.Ioo 0 T, γ t ∉ ι '' I)
    (P τ : ℝ → ℝ) (hP_smooth : ContDiffOn ℝ ∞ P V)
    (hτ_smooth : ContDiffOn ℝ ∞ τ V) (hP_mem : ∀ u ∈ V, P u ∈ I)
    (hτ_pos : ∀ u ∈ V, 0 < τ u)
    (hfixed : P a = a) (hperiod : τ a = T)
    (η : ℝ → ℝ → Hilbert16Target.Plane)
    (Ω : Set (ℝ × ℝ)) (hΩ_open : IsOpen Ω)
    (hstrip : ∀ u ∈ V, ∀ t ∈ Set.Icc 0 (τ u), (t, u) ∈ Ω)
    (hη_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.1 z.2) Ω)
    (hη_ode : ∀ z ∈ Ω,
      HasDerivAt (fun t ↦ η t z.2) (Hilbert16Target.fieldValue X (η z.1 z.2)) z.1)
    (hstart : ∀ u ∈ V, η 0 u = ι u)
    (hend : ∀ u ∈ V, η (τ u) u = ι (P u))
    (havoid : ∀ u ∈ V, ∀ t ∈ Set.Ioo 0 (τ u), η t u ∉ ι '' I)
    (hderiv_pos : 0 < deriv P a) (hderiv_ne : deriv P a ≠ 1) :
    Hilbert16Target.IsolatedOrbit X (Set.range γ) := by
  obtain ⟨r, hr, hrV, _, _, hchains⟩ := localReturnCycles V hV_open a ha P
    (hP_smooth.of_le (by norm_num)) hfixed hderiv_pos hderiv_ne
  have haJ : a ∈ Set.Ioo (a - r) (a + r) := ⟨by linarith, by linarith⟩
  obtain ⟨U, hU, hγU, hcapture⟩ := periodicTubeCapture X γ T hγ_periodic hγ_regular
    I V hI_open hI_interval hV_open hV_interval hVI a ha ι hι_smooth hι_embedding
    htransverse hγ_start hγ_avoid P τ hP_smooth hτ_smooth hP_mem hτ_pos hfixed hperiod
    η Ω hΩ_open hstrip hη_smooth hη_ode hstart hend havoid
    (Set.Ioo (a - r) (a + r)) isOpen_Ioo (Set.ordConnected_Ioo) haJ
    (Set.Ioo_subset_Icc_self.trans hrV)
  refine ⟨U, hU, hγU, ?_⟩
  rintro O' ⟨β, L, hβ, rfl⟩ hβU
  obtain ⟨s, m, x, d, hm, hd0, _, hclosed, hhits, hsteps⟩ := hcapture β L hβ hβU
  have hx0 : x 0 = a := hchains m x hm (fun k hk ↦ (hhits k hk).1)
    hclosed (fun k hk ↦ (hsteps k hk).2) 0 (Nat.zero_le m)
  have hinit : β s = γ 0 := by
    have hh := (hhits 0 (Nat.zero_le m)).2
    simpa only [hd0, add_zero, hx0, hγ_start] using hh
  have hβshift (u : ℝ) : HasDerivAt (fun v ↦ β (s + v))
      (Hilbert16Target.fieldValue X (β (s + u))) u := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hβ.2.2.1 (s + u)).scomp u ((hasDerivAt_id u).const_add s)
  have hβcont : Continuous (fun v ↦ β (s + v)) :=
    continuous_iff_continuousAt.mpr (fun u ↦ (hβshift u).continuousAt)
  have hγcont : Continuous γ :=
    continuous_iff_continuousAt.mpr (fun u ↦ (hγ_periodic.2.2.1 u).continuousAt)
  have heq (t : ℝ) : β (s + t) = γ t := by
    let R : ℝ := |t| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have ht : t ∈ Set.Ioo (-R) R := by
      constructor <;> dsimp [R] <;> linarith [le_abs_self t, neg_abs_le t]
    have hcompact : IsCompact
        (((fun u ↦ β (s + u)) '' Set.Icc (-R) R) ∪ (γ '' Set.Icc (-R) R)) :=
      (isCompact_Icc.image hβcont).union (isCompact_Icc.image hγcont)
    obtain ⟨B, hB⟩ := hcompact.isBounded.subset_closedBall (0 : Hilbert16Target.Plane)
    obtain ⟨K, hK⟩ := (polynomialJacobian X).2.2.2.2 0 B
    have hβball (u : ℝ) (hu : u ∈ Set.Ioo (-R) R) :
        β (s + u) ∈ Metric.closedBall (0 : Hilbert16Target.Plane) B :=
      hB (Or.inl ⟨u, Set.Ioo_subset_Icc_self hu, rfl⟩)
    have hγball (u : ℝ) (hu : u ∈ Set.Ioo (-R) R) :
        γ u ∈ Metric.closedBall (0 : Hilbert16Target.Plane) B :=
      hB (Or.inr ⟨u, Set.Ioo_subset_Icc_self hu, rfl⟩)
    exact ODE_solution_unique_of_mem_Ioo
      (v := fun _ z ↦ Hilbert16Target.fieldValue X z)
      (s := fun _ ↦ Metric.closedBall (0 : Hilbert16Target.Plane) B)
      (t₀ := 0) (fun _ _ ↦ hK) ⟨neg_neg_of_pos hR, hR⟩
      (fun u hu ↦ ⟨hβshift u, hβball u hu⟩)
      (fun u hu ↦ ⟨hγ_periodic.2.2.1 u, hγball u hu⟩)
      (by simpa only [add_zero] using hinit) ht
  apply Set.Subset.antisymm
  · rintro z ⟨t, rfl⟩
    exact ⟨t - s, by simpa [add_comm s] using (heq (t - s)).symm⟩
  · rintro z ⟨t, rfl⟩
    exact ⟨s + t, heq t⟩

end Hilbert16
