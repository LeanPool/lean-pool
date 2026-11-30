/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import LeanPool.Hilbert16.Proof.Analysis.GraphStraighteningChart
public import LeanPool.Hilbert16.Proof.Analysis.GraphStraighteningPullback

/-!
# Straightening smooth parameter families of invariant graphs

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A3_GraphStraightening`.

The coordinate map and the pullback field are explicit. The proof combines a joint
chart construction with the inverse-matrix field calculation.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology ContDiff

namespace Hilbert16

/-- Jointly smooth invariant graphs tangent to the two axes can be straightened
on a common parameter and state neighborhood, preserving the linearization.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
This is the eight-step agent expansion recorded in `G09A3_GraphStraightening`.

`U` is the open parameter domain, `Ω` is the open field domain, and `R` is the
radius of the supplied graph intervals. The rates need neither positivity nor
separate regularity hypotheses for this coordinate calculation. In applications
they are the positive smooth rates supplied by the saddle construction.

The local let-bindings specify `K`, its off-diagonal state derivatives `a,b`,
its determinant `d`, and its pullback `Z` by the two-by-two inverse formula.
The algebraic formula defines `Z` as a total function, but all its regularity and
inverse assertions are restricted to the returned domain where `d > 1/2`.
For each parameter in `V`, `H` is a partial homeomorphism with source exactly `B`
and total forward function exactly `K p`. The inverse is jointly smooth on the
actual open image `T`. The common output square `C` lies in each target, and the
positive-radius closed parameter ball `P` lies inside `V` and is compact.

The pointwise axis equalities parametrize exactly the corresponding graph pieces,
so they express that each coordinate axis segment maps onto the given graph
segment. The invertible derivative witness identifies the explicit `Z` with the
usual pullback by the derivative inverse; the exact conjugacy is also provided
separately for the subsequent axis-division theorem.

Proof:

1. Smooth coordinate map and state derivative. Work in the open joint domains of Y, hs and hu.
Define a(p,u,v)=partial_v hu(p,v), b(p,u,v)=partial_u hs(p,u), d=1-a*b,
K(p,u,v)=(u+hu(p,v),v+hs(p,u)) and F(p,z)=(p,K(p,z)). The full derivatives of hs and hu are
C-infinity by M_C11_ContDiffFrechetDerivative with m=n=infinity (infinity+1=infinity).
Evaluating these derivatives on the fixed scalar-coordinate direction gives a and b by
M_C11_ContDiffCLMEvaluation, and coordinate substitution uses M_C11_ContDiffComposition. Pairing
and elementary addition/multiplication give joint smoothness of K,F,a,b,d. Differentiating in
the state variables with the chain, addition and pair rules yields A(p,z)=D_z K_p(z),
A(x,y)=(x+a*y,b*x+y). At z=0 the graph hypotheses give a=b=0, d=1, K_p(0)=0 and A(p,0)=I.
Partial derivatives here are evaluated inside the open smoothness domains.

2. Joint inverse chart at the base point. Since K_p(0)=0 throughout a parameter neighborhood,
differentiating the constant map p↦K_p(0) gives D_pK(p0,0)=0. The full derivative of F at (p0,0)
is therefore the identity on R^m×R². Joint smoothness implies C1 at this point; the
finite-dimensional real product is complete. Apply M_G11_C1InverseChartSource to F and this
identity continuous linear equivalence. Its associated OpenPartialHomeomorph e0 has forward
function F and (p0,0) in its open source. This is a single product inverse chart, so no
unrelated per-parameter choice of inverses is being made.

3. Restrict once to a common product with nonsingular derivative. Intersect e0.source with the
joint graph smoothness domains, the preimage under F of the open Y-domain, and the open set
|a*b|<1/2. This intersection O is open and contains (p0,0), since F(p0,0)=(p0,0) and a=b=0
there. The product-topology neighborhood basis supplies an open parameter neighborhood V1 and a
square B=(-r,r)^2, r>0, with V1×B contained in O. Concretely choose a sufficiently small
positive-radius ball in the finite product max norm inside O, then take a smaller parameter ball
and square. Restrict e0 by V1×B using M_C09_OpenChartRestriction. Call the result e1. Its source
is exactly V1×B; its target T1 is the open image F(V1×B). On this product d>1/2. The state
inverse is the explicit linear map Ainv(x,y)=((x-a*y)/d,(y-b*x)/d): multiplication gives
A*Ainv=Ainv*A=I. This supplies an actual continuous linear equivalence at every source point,
not just a determinant assertion.

4. Smooth inverse on the whole image and fiberwise charts. At a source point q=(p,z), write
L=D_pK(q). The full derivative is DF(q)(eta,w)=(eta,L(eta)+A(q)w), whose continuous linear
inverse is (eta,w)↦(eta,Ainv(q)(w-L(eta))). These formulas verify both inverse identities by
substitution. For every y in T1, e1 is C-infinity at e1.symm(y) because this point lies in the
open smoothness domain and e1 has forward function F. Apply M_G11A_SmoothInverseChart at each
such y with the displayed derivative equivalence. Thus e1.symm is C-infinity on all of T1. In
particular this conclusion does not use an inference from C-infinity at one point to C-infinity
on a neighborhood. If e1.symm(p,y)=(q,z), the right inverse identity reads F(q,z)=(p,y), hence
q=p. Define G(p,y) as its state component. The two inverse identities now read G(p,K_p(z))=z on
V1×B and K_p(G(p,y))=y on T1. Also T1={(p,y):p in V1 and y in K_p(B)}. For fixed p, K_p(B) is
open as the inverse image of T1 under y↦(p,y). Slicing K and G gives smooth inverse maps B and
K_p(B), and the inverse is jointly smooth on T1. If bundled partial homeomorphisms are needed
later, use these open sources/targets, restricted inverse identities and the corresponding
continuous functions as the data.

5. A common inverse rectangle and compact parameter neighborhood. Because (p0,0) belongs to the
open T1, the product-neighborhood basis gives an open V2 containing p0 and delta>0 with
V2×(-delta,delta)^2 contained in T1. Replace V1 by V=V1 intersect V2 and restrict e1 to V×B. The
inverse preserves parameters, so its new target is exactly T=T1 intersect (V×R²), and still
contains V×(-delta,delta)^2. Thus G(p,y) lies in B on this common output rectangle, and inverse
identities hold on their stated domains. Choose epsilon>0 with the parameter ball of radius
epsilon about p0 contained in V, and let P be the closed ball of radius epsilon/2. Then P is
contained in V and is compact by M_G09_CompactParameterBall. In dimension zero this is the
singleton parameter space. If a closed coordinate rectangle is needed, use [-r/2,r/2]^2 inside
B. All maps are smooth on the larger open domains, so their restrictions cover P and this common
closed rectangle as well. Shrinking V does not shrink B separately for different p.

6. Explicit smooth pullback and exact conjugacy. On V×B let W(p,z)=Y(p,K_p(z)). Its smoothness
follows from M_C11_ContDiffComposition, since step 3 ensures every image lies in the Y-domain.
Since d>1/2, M_G09A1_SmoothReciprocal gives smoothness of d^(-1) on this same product. Define
Z1=(W1-a*W2)/d and Z2=(W2-b*W1)/d. These are smooth by scalar addition, multiplication and
pairing. The inverse-matrix computation in step 3 shows Z=Ainv*W=(D_zK_p)^(-1)Y(p,K_p(z)).
Direct substitution gives Z1+a*Z2=W1 and b*Z1+Z2=W2, i.e. D_zK_p(z) Z(p,z)=Y(p,K_p(z)). At zero,
W=Y(p,0)=0 and hence Z(p,0)=0. No inverse or quotient is used where d might vanish.

7. Graph images and vanishing transverse components. For |u|<r, hu(p,0)=0 and hence
K_p(u,0)=(u,hs(p,u)); varying u gives exactly the stated stable graph piece. The graph tangency
hypothesis gives W2=b*W1 there. Substitution into Z2=(W2-b*W1)/d gives Z2(p,u,0)=0. For |v|<r,
hs(p,0)=0 gives K_p(0,v)=(hu(p,v),v) and the unstable tangency identity gives W1=a*W2, hence
Z1(p,0,v)=0. These calculations also cover the origin and signed graph coordinates. They use
only the supplied tangency hypotheses and the explicit formulas, without a stable-manifold
existence claim.

8. Unchanged state linearization. Fix p in V and differentiate the two exact scalar conjugacy
identities from step 6 at z=0. In the first, the derivative of a*Z2 is
a(p,0)*D_zZ2(p,0)+Z2(p,0)*D_za(p,0)=0 because both scalar values vanish; in the second,
D_z(b*Z1)(p,0)=0 for the same reason. These are instances of M_G14D_MulFDeriv and
M_G14D_AddFDeriv. The chain rule gives D_zW(p,0)=D_zY(p,K_p(0)) composed with
D_zK_p(0)=diag(-mu(p),lam(p)), since K_p(0)=0 and D_zK_p(0)=I. Therefore
D_zZ1(p,0)(x,y)=-mu(p)*x and D_zZ2(p,0)(x,y)=lam(p)*y. Pairing gives the claimed diagonal
derivative. This calculation explains exactly why the differentiated coordinate factors
contribute zero: the equilibrium hypothesis is essential. Together with steps 4–7 it proves
every conclusion on the common neighborhood.

For zero graphs, `K` is the identity and `Z = Y` on the neighborhood. The parameter
dimension may be zero. Resonant or zero rates do not affect this coordinate lemma.
The input square need not equal its image, and the output radius may differ from
the input radius. All regularity is on open domains. In particular, smoothness of
the inverse on its entire target is proved pointwise using nonsingular derivatives;
it is not inferred merely from `ContDiffAt` at the base point. The equilibrium
hypothesis is used to remove the extra derivative terms in the linearization.
-/
theorem graphStraightening {m : ℕ}
    (U : Set (Fin m → ℝ)) (hU : IsOpen U) (p₀ : Fin m → ℝ) (hp₀ : p₀ ∈ U)
    (Ω : Set ((Fin m → ℝ) × (ℝ × ℝ))) (hΩ : IsOpen Ω)
    (hzero_mem : ∀ p ∈ U, (p, (0 : ℝ × ℝ)) ∈ Ω)
    (Y : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ))
    (hY : ContDiffOn ℝ ∞ (fun q ↦ Y q.1 q.2) Ω)
    (hYzero : ∀ p ∈ U, Y p 0 = 0)
    (mu lam : (Fin m → ℝ) → ℝ)
    (hlinear : ∀ p ∈ U, ∀ z : ℝ × ℝ,
      fderiv ℝ (Y p) 0 z = (-mu p * z.1, lam p * z.2))
    (R : ℝ) (hR : 0 < R) (hs hu : (Fin m → ℝ) → ℝ → ℝ)
    (hhs : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × ℝ ↦ hs q.1 q.2)
      (U ×ˢ Ioo (-R) R))
    (hhu : ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × ℝ ↦ hu q.1 q.2)
      (U ×ˢ Ioo (-R) R))
    (hjets : ∀ p ∈ U,
      hs p 0 = 0 ∧ hu p 0 = 0 ∧ deriv (hs p) 0 = 0 ∧ deriv (hu p) 0 = 0)
    (htangent : ∀ p ∈ U, ∀ t ∈ Ioo (-R) R,
      (Y p (t, hs p t)).2 = deriv (hs p) t * (Y p (t, hs p t)).1 ∧
      (Y p (hu p t, t)).1 = deriv (hu p) t * (Y p (hu p t, t)).2) :
    let K : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ) :=
      fun p z ↦ (z.1 + hu p z.2, z.2 + hs p z.1)
    let a : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ deriv (hu p) z.2
    let b : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ deriv (hs p) z.1
    let d : (Fin m → ℝ) → (ℝ × ℝ) → ℝ := fun p z ↦ 1 - a p z * b p z
    let Z : (Fin m → ℝ) → (ℝ × ℝ) → (ℝ × ℝ) := fun p z ↦
      (((Y p (K p z)).1 - a p z * (Y p (K p z)).2) / d p z,
        ((Y p (K p z)).2 - b p z * (Y p (K p z)).1) / d p z)
    ∃ (V : Set (Fin m → ℝ)) (r ε δ : ℝ)
      (H : (Fin m → ℝ) → OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      let P := Metric.closedBall p₀ ε
      let I := Ioo (-r) r
      let B := I ×ˢ I
      let C := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
      let T := {q : (Fin m → ℝ) × (ℝ × ℝ) | q.1 ∈ V ∧ q.2 ∈ K q.1 '' B}
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      0 < r ∧ r < R ∧ 0 < ε ∧ P ⊆ V ∧ IsCompact P ∧ 0 < δ ∧
      IsOpen T ∧ V ×ˢ C ⊆ T ∧
      (∀ p ∈ V, (H p).source = B ∧ (H p).target = K p '' B ∧
        ∀ z : ℝ × ℝ, H p z = K p z) ∧
      (∀ p ∈ V, ∀ z ∈ B, (p, K p z) ∈ Ω ∧ (1 : ℝ) / 2 < d p z) ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ K q.1 q.2) (V ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ (H q.1).symm q.2) T ∧
      ContDiffOn ℝ ∞ (fun q : (Fin m → ℝ) × (ℝ × ℝ) ↦ Z q.1 q.2) (V ×ˢ B) ∧
      (∀ p ∈ V, K p 0 = 0 ∧ Z p 0 = 0 ∧
        fderiv ℝ (K p) 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
      (∀ p ∈ V, ∀ t ∈ I,
        K p (t, 0) = (t, hs p t) ∧ K p (0, t) = (hu p t, t) ∧
        (Z p (0, t)).1 = 0 ∧ (Z p (t, 0)).2 = 0) ∧
      (∀ p ∈ V, ∀ z ∈ B, ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        HasFDerivAt (K p) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z ∧
        Z p z = A.symm (Y p (K p z))) ∧
      (∀ p ∈ V, ∀ z ∈ B, fderiv ℝ (K p) z (Z p z) = Y p (K p z)) ∧
      (∀ p ∈ V, ∀ z : ℝ × ℝ,
        fderiv ℝ (Z p) 0 z = (-mu p * z.1, lam p * z.2)) := by
  intro K a b d Z
  obtain ⟨V, r, ε, δ, H, hV, hpV, hVU, hr, hrR, hε, hPV, hP, hδ, hT, hVC,
    hH, hdomain, hK, hHi, ha, hb, hA⟩ :=
    graphStraighteningChart U hU p₀ hp₀ Ω hΩ hzero_mem R hR hs hu hhs hhu hjets
  refine ⟨V, r, ε, δ, H, hV, hpV, hVU, hr, hrR, hε, hPV, hP, hδ, hT, hVC,
    hH, hdomain, hK, hHi, ?_⟩
  exact graphStraighteningPullback V hV r R hr hrR Ω hΩ Y hY
    (fun p hp ↦ hYzero p (hVU hp)) mu lam (fun p hp ↦ hlinear p (hVU hp)) hs hu
    (fun p hp ↦ hjets p (hVU hp)) (fun p hp ↦ htangent p (hVU hp))
    hdomain hK ha hb hA

end Hilbert16
