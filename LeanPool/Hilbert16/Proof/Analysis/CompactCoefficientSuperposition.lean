/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.CompactSuperpositionRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import LeanPool.Hilbert16.Proof.Analysis.UniformFirstOrderRemainder

/-!
# Smooth superposition with a compact coefficient range

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B1B_CompactCoefficientSuperposition`.

This expands an analytic step of the parameter-dependent Lyapunov–Perron construction
underlying the source's invariant-manifold invocation. It concerns genuine smoothness
in the Banach sup norm on bounded continuous paths over an arbitrary topological space.
Uniform estimates use compact subsets of the finite-dimensional value space.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace Hilbert16

/-- Compact-coefficient superposition is smooth in the bounded-path sup norm.

Source: §2.4, proof of `lem:dulac`, lines 265–267, expanded by the eight proof steps of
`G09A2B1B_CompactCoefficientSuperposition`. This is an agent expansion of an omitted
analytic argument, not a quoted source theorem or a new target assumption.

`X` and `Y` abbreviate Mathlib's bounded continuous path spaces. The witness `N` is a
curried total function on `Q`, but its formula, smoothness and uniqueness are restricted
to `V`. There is no assertion about an extension outside this open set and no normed
vector space structure is required on the subtype `V`. Products have the max norm.
No value is defined by a deferred proof.

The scalar coefficient is held fixed in the finite-dimensional derivative on the right.
The arbitrary joint direction `a i` has parameter component `(a i).1` and path component
`(a i).2`; only the latter is evaluated at `t`. The case `n = 0` is included and gives the
value formula. `iteratedFDeriv` has a continuous multilinear map as its value, so its
explicit `ContinuousOn` clause uses the operator norm. `ContDiffOn` asserts smoothness
before any pointwise derivative identification. `F` may be infinite-dimensional and
nonseparable; finite-dimensionality is required only of `Q` and `E`.

Proof to be formalized in stage 3:

1. Represent G on the ambient normed space Z=(Q×E)×R and set U=(V×E)×R, D=V×X. Both sets are open.
   Apply G09A2B1B1_ContinuousCompactSuperposition to obtain the pointwise lift N and its
   continuity on D. Use a total extension, for example zero when p∉V, only to express ordinary
   ambient derivatives; the formula and uniqueness are asserted on D. The theorem is trivial if V
   is empty. This construction is valid for every Banach target, including operator spaces.

2. Fix z0=(p0,y0)∈D. Choose r>0 such that closedBall(p0,r)⊆V by shrinking an open-ball radius. Put
   R=||y0||+1 and C=(closedBall(p0,r)×closedBall(0,R))×[0,1]. The generic closed-ball theorem
   recorded by M_G09_CompactParameterBall applies after finite-dimensional properness for Q and E.
   Finite products make C compact. Each factor is convex, hence C is convex, and C⊆U. If
   ||(h,v)||<min(r,1), then both ((p0,y0(t)),theta(t)) and ((p0+h,y0(t)+v(t)),theta(t)) lie in C
   for every t. Their difference is ((h,v(t)),0), with norm at most ||(h,v)|| by the BCF norm
   inequality. The complete segment is also in C. This compact set is in the finite-dimensional
   value space Z, never in X.

3. First assume only C1 regularity of G on U. Let I:Q×E→L[R]Z be I(h,w)=((h,w),0), and define
   A(z)=(fderiv R G z).comp I. This holds the coefficient fixed. The open-domain derivative
   theorem at orders (1,0), followed by operator composition with the constant I, gives continuity
   of A on U. Lift A by the continuous-superposition child into BCF(T,(Q×E)→L[R]F). The
   coefficient-operator child gives a fixed CLM L sending this coefficient path to an operator
   Q×X→L[R]Y. Define DN(z)=L(lift(A)(z)); it is continuous on D, with
   (DN(p,y)(h,v))(t)=D_(p,w)G(p,y(t),theta(t))(h,v(t)). The operator space is Banach because F is
   Banach.

4. For epsilon>0 apply the existing uniformFirstOrderRemainder theorem to G on U and the compact
   convex C of step 2. It gives delta>0 before any t or increment is chosen. If
   ||(h,v)||<min(r,1,delta), the two pointwise arguments lie in C and are within delta. Its
   remainder inequality gives, at each t,
   ||N(z0+(h,v))(t)-N(z0)(t)-(DN(z0)(h,v))(t)||≤epsilon*||((h,v(t)),0)||≤epsilon*||(h,v)||. The
   BCF norm criterion transfers this nonnegative bound to the norm in Y. Since epsilon is
   arbitrary, this is the little-o remainder at zero. M_G09D_FrechetRemainderCriterion yields
   HasFDerivAt N (DN(z0)) z0 and hence fderiv N z0=DN(z0). The zero increment is covered without
   division. This proves genuine Frechet differentiability and derivative continuity for every C1
   input.

5. Prove by induction on m the stronger statement: for every Banach codomain F and every G that is
   C^m on U, its continuous lift is C^m on D. For m=0 use the continuous-superposition child and
   the C0/continuity equivalence. For the successor assume G is C^(m+1). Step 4 supplies
   differentiability. The partial coefficient A=DG composed with I is C^m on U by
   M_C11_ContDiffFrechetDerivative and M_G09D_ContDiffOperatorComposition. Apply the induction
   hypothesis with Banach target (Q×E)→L[R]F to A, not to G. Its lift is C^m on D. Composing with
   the fixed continuous linear L preserves C^m by the elementary smooth linear chain rule. Since
   fderiv N= L∘lift(A) on D, the derivative map is C^m there. M_G09D_ContDiffFiniteSuccessor gives
   C^(m+1) for N. The analytic-order side clause of the general Mathlib criterion is vacuous for
   finite m. Quantification over F is essential, and no parameter domain is shrunk with m.

6. For the stated C-infinity G, step 5 supplies every finite order on the same D.
   M_G09D_ContDiffAllOrders yields C-infinity N. Apply the already registered ordinary iterated-
   derivative continuity theorem on the open D: for every n the n-th derivative is a continuous-
   multilinear-map-valued continuous function in its operator norm. These statements are in the
   Banach sup norm and do not follow merely from evaluation identities.

7. Fix t∈T. Let ev_t:Y→L[R]F and J_t:Q×X→L[R](Q×E) be the norm-at-most-one maps supplied by the
   coefficient-operator child. Define G_t(p,w)=G((p,w),theta(t)), smooth on S=V×E by composition
   with the fixed affine insertion. On D, ev_t∘N=G_t∘J_t. At z∈D, use the linear postcomposition
   leaf to identify D^n(ev_t∘N)(z) with ev_t applied to D^nN(z). Use the linear precomposition
   leaf with S and J_t: S is open and J_t⁻¹(S)=D, so both are uniquely differentiable; their
   within derivatives are the ordinary ones at these interior points. It identifies
   D^n(G_t∘J_t)(z) on increments a_i with D^nG_t(J_t z) on J_t(a_i). The two composite functions
   agree on an open neighborhood of z, so their iterated derivatives agree there (iterating
   locality of the derivative). Substitution gives the required formula, with
   J_t(h_i,v_i)=(h_i,v_i(t)). For n=0 it reduces to the pointwise value formula. No global
   smoothness of G_t outside S is assumed.

8. The derivative D^nG_t is precisely the derivative of G in (p,w) with the third argument
   theta(t) fixed, so the displayed identity has the stated meaning and slot order. Extensionality
   gives uniqueness of N on V×X; for total extensions only this restricted uniqueness follows.
   Empty T makes all pointwise claims vacuous and all path values zero; empty V makes all domain
   claims vacuous. Dimension-zero spaces, coefficient endpoints and constant G are permitted.
   Local compact bounds depend on the chosen p0,y0 and derivative order; no global-in-y or common-
   all-orders bound and no uniform continuity in t have entered the proof.

The continuous-lift child uses tolerance `epsilon/2` before taking a supremum, because
strict pointwise bounds need not give a strict sup bound on noncompact `T`. Only ordinary
continuity of `theta` and each input path is assumed. The coefficient may attain both
endpoints of `[0,1]`. Empty `T`, empty `V`, and zero-dimensional `Q` or `E` are allowed.
For constant `G`, the lift is the corresponding constant path with zero positive-order
derivatives. For scalar `G(p,w,u) = u*w`, it is bounded multiplication by `theta`.
-/
theorem compactCoefficientSuperposition
    {T Q E F : Type*} [TopologicalSpace T]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : Set Q) (hV : IsOpen V)
    (theta : T → ℝ) (htheta : Continuous theta)
    (htheta_range : ∀ t : T, 0 ≤ theta t ∧ theta t ≤ 1)
    (G : Q → E → ℝ → F)
    (hG : ContDiffOn ℝ ∞ (fun z : (Q × E) × ℝ ↦ G z.1.1 z.1.2 z.2)
      ((V ×ˢ univ) ×ˢ univ)) :
    let X := BoundedContinuousFunction T E
    let Y := BoundedContinuousFunction T F
    ∃ N : Q → X → Y,
      (∀ p ∈ V, ∀ y : X, ∀ t : T, N p y t = G p (y t) (theta t)) ∧
      ContDiffOn ℝ ∞ (fun z : Q × X ↦ N z.1 z.2) (V ×ˢ univ) ∧
      (∀ n : ℕ,
        ContinuousOn (iteratedFDeriv ℝ n (fun z : Q × X ↦ N z.1 z.2)) (V ×ˢ univ)) ∧
      (∀ n : ℕ, ∀ p ∈ V, ∀ y : X, ∀ a : Fin n → Q × X, ∀ t : T,
        (iteratedFDeriv ℝ n (fun z : Q × X ↦ N z.1 z.2) (p, y) a) t =
          iteratedFDeriv ℝ n (fun z : Q × E ↦ G z.1 z.2 (theta t)) (p, y t)
            (fun i ↦ ((a i).1, (a i).2 t))) ∧
      (∀ N' : Q → X → Y,
        (∀ p ∈ V, ∀ y : X, ∀ t : T, N' p y t = G p (y t) (theta t)) →
        ∀ p ∈ V, ∀ y : X, N' p y = N p y) := by
  dsimp only
  obtain ⟨N, hN, _, huniq⟩ := continuousCompactSuperposition V hV theta htheta
    htheta_range (fun z : (Q × E) × ℝ ↦ G z.1.1 z.1.2 z.2) hG.continuousOn
  have hs : ContDiffOn ℝ ∞ N (V ×ˢ univ) :=
    compactSuperposition_contDiffOn V hV theta htheta htheta_range
      (fun z : (Q × E) × ℝ ↦ G z.1.1 z.1.2 z.2) hG N hN
  have hD : IsOpen (V ×ˢ (univ : Set (BoundedContinuousFunction T E))) :=
    hV.prod isOpen_univ
  refine ⟨fun p y ↦ N (p, y), hN, hs, ?_, ?_, ?_⟩
  · intro n
    exact ContinuousOn.continuousOn_iteratedFDeriv hs hD (by simp)
  · intro n p hp y a t
    let ev : BoundedContinuousFunction T F →L[ℝ] F :=
      BoundedContinuousFunction.evalCLM ℝ t
    let J : (Q × BoundedContinuousFunction T E) →L[ℝ] (Q × E) :=
      (ContinuousLinearMap.id ℝ Q).prodMap (BoundedContinuousFunction.evalCLM ℝ t)
    let Gt : Q × E → F := fun z ↦ G z.1 z.2 (theta t)
    have hS : IsOpen (V ×ˢ (univ : Set E)) := hV.prod isOpen_univ
    have hGt : ContDiffOn ℝ ∞ Gt (V ×ˢ univ) :=
      hG.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun z hz ↦ ⟨hz, mem_univ _⟩)
    have hpre : J ⁻¹' (V ×ˢ (univ : Set E)) = V ×ˢ univ := by
      ext z
      simp [J]
    have heq : (ev ∘ N) =ᶠ[nhds (p, y)] (Gt ∘ J) := by
      filter_upwards [hD.mem_nhds (show (p, y) ∈ V ×ˢ univ from ⟨hp, mem_univ _⟩)]
        with z hz
      exact hN z.1 hz.1 z.2 t
    have hpost := ev.iteratedFDeriv_comp_left (x := (p, y))
      (hs.contDiffAt (hD.mem_nhds ⟨hp, mem_univ _⟩)) (i := n) (by simp)
    have hchain : iteratedFDeriv ℝ n (Gt ∘ J) (p, y) =
        (iteratedFDeriv ℝ n Gt (p, y t)).compContinuousLinearMap (fun _ ↦ J) := by
      have hh := J.iteratedFDerivWithin_comp_right hGt hS.uniqueDiffOn
        (hS.preimage J.continuous).uniqueDiffOn
        (show J (p, y) ∈ V ×ˢ univ from ⟨hp, mem_univ _⟩) (i := n) (by simp)
      rw [hpre] at hh
      rw [iteratedFDerivWithin_of_isOpen _ hD ⟨hp, mem_univ _⟩,
        iteratedFDerivWithin_of_isOpen _ hS ⟨hp, mem_univ _⟩] at hh
      exact hh
    change (iteratedFDeriv ℝ n N (p, y) a) t = _
    calc
      (iteratedFDeriv ℝ n N (p, y) a) t =
          iteratedFDeriv ℝ n (ev ∘ N) (p, y) a := by rw [hpost]; rfl
      _ = iteratedFDeriv ℝ n (Gt ∘ J) (p, y) a :=
        congrArg (fun f ↦ f a) (heq.iteratedFDeriv ℝ n).self_of_nhds
      _ = _ := by rw [hchain]; rfl
  · intro N' hN' p hp y
    exact huniq (fun z ↦ N' z.1 z.2) hN' p hp y

end Hilbert16
