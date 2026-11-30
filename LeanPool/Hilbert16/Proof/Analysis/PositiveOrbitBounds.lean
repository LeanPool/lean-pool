/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Proof.Analysis.PositiveReferencePassage
public import LeanPool.Hilbert16.Proof.Analysis.NormalizedPositiveFlowAtlas
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Compactness.Compact

/-!
# Positive normalized saddle orbits and their smooth positive-time domains

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; the corrected forward passage estimate
expanding `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267.
DAG node: `G09C_PositiveOrbitBounds`.

The initial condition is `x(s) = 1`, and the exit is at `y = 1`. The rate is treated as an
independent parameter `r` when constructing a smooth solution family. Substitution of
`r = nu p` needs no regularity for the pointwise bounds or smoothness at fixed `p`.
All new notation below consists of local lets in the theorem type, not auxiliary definitions.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace Hilbert16

/-- The unique positive normalized orbit has uniform power bounds and smooth local extensions.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, correcting and expanding the forward
Dulac passage in manuscript §2.4, lines 265–267.

The coordinates of the field domain `Ω` are `(p,x,y)`. The independent-rate solution `Z`
has arguments `(p,r,s,y)` and is smooth on the open domain `A`, whose coordinates are
`((p,r),s,y)`. Every nonempty observation-time slice of `A` is an interval containing its
own initial time `s`; `Z p r s s = 1` there. Consequently the initial value and ODE specify
actual connected trajectories, including neighborhoods on both sides of `y = s`.
`X p s y = Z p (nu p) s y` and the exit `d p s = X p s 1` are explicit substitutions.
The set `T` is exactly the closed-in-observation-time positive passage over `P`.

The smooth domain may extend beyond the unit square. The power bounds apply only on the
original passage, while positivity, domain membership and the ODE hold on all of `A`.
Uniqueness compares continuous solutions in `Ω` with the ODE only on the interval interior;
it does not assume the competing solution is positive. No smooth selector is assumed.

The final implication permits any smooth extension `nu₀` agreeing with `nu` on `P`, and
constructs the corresponding joint smooth extension by evaluating the same `Z` at `nu₀`.
In particular one can use `nu₀ = nu` when the supplied total rate is smooth near `P`.
This does not assert joint continuity for an arbitrary discontinuous bounded rate.

Proof (the seven steps of the DAG):

1. Separate the independent rate from the possibly discontinuous rate function. Write Omega for
the given open domain of E in (p,x,y) coordinates. On the open set of ((p,r),y,x) with y>0 and
(p,x,y) in Omega, put F((p,r),y,x)=x*(-r+E(p,x,y))/y. It is jointly smooth by coordinate
permutation, composition, products and division by the nonzero positive y. Here r is an
independent real parameter; no regularity of nu is used. For fixed p in P, the section
O_p={(x,y):(p,x,y) in Omega} is open and contains the whole closed unit square.

2. Prove a compact trap for every existing finite initial segment. Fix p in P and 0<s<1; put
r=nu(p), R=nu_max and A=R+M>0. Apply ScalarPowerBarrier to any supplied actual segment with
initial value 1 and endpoint b in [s,1], using O_p and E(p,.,.). It gives
(s/y)^A<=x(y)<=(s/y)^c<=1 and strict positivity. Since y<=1, s/y>=s>0; taking logarithms and
multiplying by A>0 gives s^A<=(s/y)^A through the positive rpow formula. Thus every such segment
has graph in the fixed compact K=[s,1] times [s^A,1] in (y,x) order. This K is contained in the
positive-time field domain because s>0, 0<s^A<=1, and O_p contains the closed unit square. The
argument applies to every segment, not just to a selected solution.

3. Reach the exit by compact-trapping continuation. The initial point (s,1) lies in K. Apply
CompactTrappedContinuation to the smooth fixed-p, fixed-r nonautonomous field on its open
positive-time domain, with initial time s and target time 1. Its trapping hypothesis is exactly
step 2. Obtain an actual smooth solution on an open interval containing [s,1], and uniqueness
against any continuous domain-valued solution on that closed interval with the same initial state
and interior ODE. Apply ScalarPowerBarrier once more to its restriction to get the displayed
pointwise lower and upper bounds everywhere, including both endpoints. In particular the exit
value at y=1 is positive and less than one. This constructs the full passage before using any
full-reference dependence theorem.

4. Construct smooth independent-rate families across both time endpoints. Fix a reference triple
(p0,r0=nu(p0),s0) with p0 in P and 0<s0<1. Apply G09D to the actual compact path from step 3 on
[s0,1] for the joint field F with parameters (p,r), moving initial time s, and constant initial
state 1. Pull the open data neighborhood back by (p,r,s) mapped to ((p,r),s,1). The reference
triple lies in this open preimage and the resulting solution is jointly smooth in (p,r,s,y), with
y ranging in an open interval slightly below s0 and above 1. Every admissible s lies in that time
interval and the initial value is 1. The reference path has positive minimum at least s0^A.
Positivity of the solution is an open condition containing the reference data times the compact
interval. Apply C08_CompactProductNeighborhood and choose a smaller open time interval still
containing [s0,1], and a smaller open data neighborhood, to keep all these nearby trajectories
positive on the full product. Restrict s further to that time interval if necessary. No comparison
hypothesis on nearby independent rates is required for this local construction.

5. Glue the local families by their common initial data. For two charts from step 4 and a triple
(p,r,s) in both data domains, each observation-time interval contains s. Their intersection is an
interval containing s; both paths solve the same F at that triple, stay in its domain, and start
at 1. G09D uniqueness makes them equal throughout the intersection. Thus the local formulas agree
on their entire open overlaps in (p,r,s,y), and define a smooth positive function on their open
union. Smoothness is local: near any point choose a chart and use equality on an open
neighborhood. Substituting a fixed p and r=nu(p) gives one smooth function of (s,y) on an open set
containing every (s,y) with 0<s<1 and s<=y<=1. In particular it extends across the moving diagonal
y=s; at observation y=1 it gives a smooth exit function of s. The global glued values may be
extended arbitrarily outside this open union if total Lean function types are needed.

6. State exactly the valid conditional parameter regularity. The independent-rate family and its
ordinary partial derivative in s are smooth on the open union, by open-domain smoothness of
Frechet derivatives followed by evaluation on the fixed initial-time direction. If nu is
continuous on P, compose these continuous maps with (p,s,y) mapped to (p,nu(p),s,y): this gives
relative joint continuity of the solution and its s derivative at the passage points. If nu has a
smooth extension to a parameter neighborhood, the same substitution is smooth on the corresponding
open preimage and gives a joint smooth extension there. Without either hypothesis one keeps the
fixed-p smoothness from step 5 and the uniform numerical bounds from step 3. No parameter
derivative bound or extension to s=0 is asserted.

7. Check endpoints, emptiness and quantitative uniformity. If P is empty all assertions over p are
vacuous. At y=s the two powers equal 1 and match the initial value. For each fixed s>0 the trap is
compact and its lower edge is positive; these margins may collapse as s tends to zero. The
constants c and A=nu_max+M are independent of p, so the power bounds are uniform on P, but the
smooth local neighborhoods need not be uniform as s tends to zero. No denominator nu-1 and no
nonresonance assumption occurs.

For the explicit domain clauses, restrict each local data neighborhood to positive initial
times. The union of its observation-time intervals, at fixed `(p,r,s)`, is order-connected:
all nonempty constituent intervals contain `s`. The diagonal and initial-value identities
are preserved by the overlap uniqueness. The fiberwise open set is the preimage of `A`
under `(s,y) ↦ ((p,nu p),s,y)`. Smoothness of the exit and relative continuity of its
`s` derivative follow by setting `y = 1` in these open-domain conclusions. For a smooth
rate extension `nu₀` on `V`, use the open preimage of `A` under the smooth substitution on
`V × ℝ × ℝ`; it contains `T` because `nu₀ = nu` on `P`.
-/
theorem positiveOrbitBounds
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (P : Set Q) (_hP : IsCompact P)
    (Ω : Set (Q × ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hbox : P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ Ω)
    (E : Q → ℝ → ℝ → ℝ)
    (hE : ContDiffOn ℝ ∞ (fun z : Q × ℝ × ℝ ↦ E z.1 z.2.1 z.2.2) Ω)
    (nu : Q → ℝ) (nu_min nu_max M c : ℝ)
    (hnu_min : 0 < nu_min) (_hnu_order : nu_min ≤ nu_max)
    (hnu : ∀ p ∈ P, nu_min ≤ nu p ∧ nu p ≤ nu_max)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hrate : ∀ p ∈ P, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c ≤ nu p - E p x y)
    (herror : ∀ p ∈ P, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |E p x y| ≤ M * x * y) :
    ∃ (A : Set ((Q × ℝ) × ℝ × ℝ)) (Z : Q → ℝ → ℝ → ℝ → ℝ),
      let X : Q → ℝ → ℝ → ℝ := fun p s y ↦ Z p (nu p) s y
      let d : Q → ℝ → ℝ := fun p s ↦ X p s 1
      let T : Set (Q × ℝ × ℝ) :=
        {z | z.1 ∈ P ∧ z.2.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2.2 ∈ Icc z.2.1 1}
      IsOpen A ∧
        (∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc s 1, ((p, nu p), s, y) ∈ A) ∧
        ContDiffOn ℝ ∞
          (fun z : (Q × ℝ) × ℝ × ℝ ↦ Z z.1.1 z.1.2 z.2.1 z.2.2) A ∧
        (∀ (p : Q) (r s : ℝ), OrdConnected {y : ℝ | ((p, r), s, y) ∈ A}) ∧
        (∀ z ∈ A,
          0 < z.2.1 ∧ 0 < z.2.2 ∧ 0 < Z z.1.1 z.1.2 z.2.1 z.2.2 ∧
          (z.1.1, Z z.1.1 z.1.2 z.2.1 z.2.2, z.2.2) ∈ Ω ∧
          (z.1, z.2.1, z.2.1) ∈ A ∧ Z z.1.1 z.1.2 z.2.1 z.2.1 = 1 ∧
          HasDerivAt (Z z.1.1 z.1.2 z.2.1)
            (Z z.1.1 z.1.2 z.2.1 z.2.2 *
              (-z.1.2 + E z.1.1 (Z z.1.1 z.1.2 z.2.1 z.2.2) z.2.2) / z.2.2) z.2.2) ∧
        (∀ p ∈ P, ∃ U : Set (ℝ × ℝ), IsOpen U ∧
          {z : ℝ × ℝ | z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Icc z.1 1} ⊆ U ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ X p z.1 z.2) U ∧
          ∀ z ∈ U, 0 < z.2 ∧ 0 < X p z.1 z.2 ∧ (p, X p z.1 z.2, z.2) ∈ Ω ∧
            HasDerivAt (X p z.1)
              (X p z.1 z.2 * (-nu p + E p (X p z.1 z.2) z.2) / z.2) z.2) ∧
        (∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, X p s s = 1 ∧
          ∀ y ∈ Icc s 1,
            0 < (s / y) ^ (nu_max + M) ∧
            (s / y) ^ (nu_max + M) ≤ X p s y ∧
            X p s y ≤ (s / y) ^ c ∧ (s / y) ^ c ≤ 1) ∧
        (∀ p ∈ P, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ → ℝ,
          ContinuousOn z (Icc s 1) → z s = 1 →
          (∀ y ∈ Icc s 1, (p, z y, y) ∈ Ω) →
          (∀ y ∈ Ioo s 1, HasDerivAt z (z y * (-nu p + E p (z y) y) / y) y) →
          ∀ y ∈ Icc s 1, z y = X p s y) ∧
        (∀ p ∈ P, ContDiffOn ℝ ∞ (d p) (Ioo 0 1)) ∧
        (ContinuousOn nu P →
          ContinuousOn (fun z : Q × ℝ × ℝ ↦ X z.1 z.2.1 z.2.2) T ∧
          ContinuousOn
            (fun z : Q × ℝ × ℝ ↦ deriv (fun s ↦ X z.1 s z.2.2) z.2.1) T ∧
          ContinuousOn (fun z : Q × ℝ ↦ d z.1 z.2) (P ×ˢ Ioo 0 1) ∧
          ContinuousOn (fun z : Q × ℝ ↦ deriv (d z.1) z.2) (P ×ˢ Ioo 0 1)) ∧
        (∀ (V : Set Q) (nu₀ : Q → ℝ), IsOpen V → P ⊆ V → EqOn nu₀ nu P →
          ContDiffOn ℝ ∞ nu₀ V →
          ∃ W : Set (Q × ℝ × ℝ), IsOpen W ∧ T ⊆ W ∧
            ContDiffOn ℝ ∞
              (fun z : Q × ℝ × ℝ ↦ Z z.1 (nu₀ z.1) z.2.1 z.2.2) W ∧
            EqOn (fun z : Q × ℝ × ℝ ↦ Z z.1 (nu₀ z.1) z.2.1 z.2.2)
              (fun z : Q × ℝ × ℝ ↦ X z.1 z.2.1 z.2.2) T) := by
  classical
  let O : Q → Set (ℝ × ℝ) := fun p ↦ {z | (p, z) ∈ Ω}
  have hO (p : Q) : IsOpen (O p) :=
    hΩ.preimage (continuous_const.prodMk continuous_id)
  have hEp (p : Q) : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ E p z.1 z.2) (O p) :=
    hE.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ hz)
  have hboxp (p : Q) (hp : p ∈ P) : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ O p :=
    fun z hz ↦ hbox ⟨hp, hz⟩
  have href (p : Q) (hp : p ∈ P) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ z : ℝ → ℝ, ContinuousOn z (Icc s 1) ∧ z s = 1 ∧
        (∀ y ∈ Icc s 1, 0 < z y ∧ (p, z y, y) ∈ Ω) ∧
        (∀ y ∈ Ioo s 1,
          HasDerivAt z (z y * (-nu p + E p (z y) y) / y) y) :=
    positiveReferencePassage (O p) (hO p) (hboxp p hp) (E p) (hEp p)
      (nu p) nu_max M c (hnu_min.trans_le (hnu p hp).1) (hnu p hp).2 hM hc
      (hrate p hp) (herror p hp) s hs
  obtain ⟨A, Z, hA, hcover, hZ, hconn, hprop, huniq⟩ :=
    normalizedPositiveFlowAtlas P Ω hΩ E hE nu href
  let G : ((Q × ℝ) × ℝ × ℝ) → ℝ := fun z ↦ Z z.1.1 z.1.2 z.2.1 z.2.2
  let D : ((Q × ℝ) × ℝ × ℝ) → ℝ :=
    fun z ↦ fderiv ℝ G z ((0, 0), 1, 0)
  have hDs : ContDiffOn ℝ ∞ D A :=
    (hZ.fderiv_of_isOpen hA (by simp)).clm_apply contDiffOn_const
  have hD : ContinuousOn D A := hDs.continuousOn
  have hD_eq (p : Q) (r s y : ℝ) (hz : ((p, r), s, y) ∈ A) :
      D ((p, r), s, y) = deriv (fun t ↦ Z p r t y) s := by
    have hd := ((hZ.contDiffAt (hA.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
    have hi := (hasDerivAt_const s (p, r)).prodMk
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    simpa only [D, G, Function.comp_def, Prod.mk_zero_zero, id_eq] using
      (hd.comp_hasDerivAt s hi).deriv.symm
  have hXcont (p : Q) (hp : p ∈ P) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ContinuousOn (Z p (nu p) s) (Icc s 1) :=
    hZ.continuousOn.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy ↦ hcover p hp s hs y hy)
  have hinit (p : Q) (hp : p ∈ P) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      Z p (nu p) s s = 1 :=
    (hprop _ (hcover p hp s hs s ⟨le_rfl, hs.2.le⟩)).2.2.2.2.2.1
  refine ⟨A, Z, hA, hcover, hZ, hconn, hprop, ?_, ?_, huniq, ?_, ?_, ?_⟩
  · intro p hp
    let f : (ℝ × ℝ) → ((Q × ℝ) × ℝ × ℝ) := fun z ↦ ((p, nu p), z)
    have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
    refine ⟨f ⁻¹' A, hA.preimage hf.continuous,
      (fun z hz ↦ hcover p hp z.1 hz.1 z.2 hz.2),
      hZ.comp (s := f ⁻¹' A) hf.contDiffOn (fun _ hz ↦ hz), ?_⟩
    intro z hz
    obtain ⟨_, hy, hpos, hmem, _, _, hode⟩ := hprop (f z) hz
    exact ⟨hy, hpos, hmem, hode⟩
  · intro p hp s hs
    refine ⟨hinit p hp s hs, ?_⟩
    exact (scalarPowerBarrier (O p) (hO p) (hboxp p hp) (E p) (hEp p)
      (nu p) nu_max M c (hnu_min.trans_le (hnu p hp).1) (hnu p hp).2 hM hc
      (hrate p hp) (herror p hp) s 1 hs ⟨hs.2.le, le_rfl⟩
      (Z p (nu p) s) (hXcont p hp s hs) (hinit p hp s hs)
      (fun y hy ↦ (hprop _ (hcover p hp s hs y hy)).2.2.2.1)
      (fun y hy ↦ (hprop _ (hcover p hp s hs y ⟨hy.1.le, hy.2.le⟩)).2.2.2.2.2.2)).1
  · intro p hp
    exact hZ.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const))
      (fun s hs ↦ hcover p hp s hs 1 ⟨hs.2.le, le_rfl⟩)
  · intro hnuC
    let T : Set (Q × ℝ × ℝ) :=
      {z | z.1 ∈ P ∧ z.2.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2.2 ∈ Icc z.2.1 1}
    let f : (Q × ℝ × ℝ) → ((Q × ℝ) × ℝ × ℝ) :=
      fun z ↦ ((z.1, nu z.1), z.2)
    have hf : ContinuousOn f T :=
      (continuousOn_fst.prodMk
        (hnuC.comp (s := T) continuousOn_fst (fun _ hz ↦ hz.1))).prodMk continuousOn_snd
    have hm : MapsTo f T A := fun z hz ↦ hcover z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2
    have hx : ContinuousOn (fun z : Q × ℝ × ℝ ↦ Z z.1 (nu z.1) z.2.1 z.2.2) T :=
      hZ.continuousOn.comp hf hm
    have hdx : ContinuousOn
        (fun z : Q × ℝ × ℝ ↦ deriv (fun s ↦ Z z.1 (nu z.1) s z.2.2) z.2.1) T :=
      (hD.comp hf hm).congr (fun z hz ↦ (hD_eq z.1 (nu z.1) z.2.1 z.2.2 (hm hz)).symm)
    have he : MapsTo (fun z : Q × ℝ ↦ (z.1, z.2, (1 : ℝ))) (P ×ˢ Ioo 0 1) T :=
      fun z hz ↦ ⟨hz.1, hz.2, hz.2.2.le, le_rfl⟩
    have heC : ContinuousOn (fun z : Q × ℝ ↦ (z.1, z.2, (1 : ℝ)))
        (P ×ˢ Ioo 0 1) := continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const)
    exact ⟨hx, hdx, hx.comp heC he, hdx.comp heC he⟩
  · intro V nu₀ hV hPV heq hnu₀
    let f : (Q × ℝ × ℝ) → ((Q × ℝ) × ℝ × ℝ) :=
      fun z ↦ ((z.1, nu₀ z.1), z.2)
    let S : Set (Q × ℝ × ℝ) := {z | z.1 ∈ V}
    have hS : IsOpen S := hV.preimage continuous_fst
    have hf : ContDiffOn ℝ ∞ f S :=
      (contDiffOn_fst.prodMk (hnu₀.comp contDiffOn_fst (fun z hz ↦ hz))).prodMk
        contDiffOn_snd
    let W : Set (Q × ℝ × ℝ) := S ∩ f ⁻¹' A
    have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hS hA
    have hTW : {z : Q × ℝ × ℝ | z.1 ∈ P ∧ z.2.1 ∈ Ioo (0 : ℝ) 1 ∧
        z.2.2 ∈ Icc z.2.1 1} ⊆ W := by
      intro z hz
      refine ⟨hPV hz.1, ?_⟩
      change ((z.1, nu₀ z.1), z.2.1, z.2.2) ∈ A
      rw [heq hz.1]
      exact hcover z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2
    refine ⟨W, hW, hTW, hZ.comp (hf.mono inter_subset_left) (fun z hz ↦ hz.2), ?_⟩
    intro z hz
    dsimp only
    rw [heq hz.1]

end Hilbert16
