/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ThreeFactorPolynomialInvariance
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevCornerEnumeration
public import LeanPool.Hilbert16.Algebra.MvPolynomial.ThreeFactorFieldDegree
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.PositiveInterpolation
public import LeanPool.Hilbert16.Algebra.MvPolynomial.PartialDegreeBound
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Connected.Basic
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevAffineSaddleWeights
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevWeightedField
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevEdgeComponents

/-!
# Invariant source curves and independently prescribed saddle ratios

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–213;
the curves and boundary are those of §2.1. DAG node: `G03_InvariantSaddles`.

The polynomial functions below lift the already defined Chebyshev data to coordinates
`0 = x`, `1 = y`. The field uses the frozen target's `PolynomialVectorField` and
`fieldValue`. Pair coordinates are used only for the source geometry and derivative
statements. The conclusion includes equality with the original scalar curve functions.

Corners and open edges are actual subsets of the source boundary. An enumeration
labels every corner once; arbitrary labels are allowed, so in particular any cyclic
enumeration is allowed. Counterclockwise direction is specified geometrically: positive
x velocity on the bottom segment and negative x velocity on the upper boundary.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Hilbert16.InvariantSaddles

open Hilbert16Target (Plane PolynomialVectorField)

/-- The last label, at which the source varies the ratio, §2.2, line 213. -/
def lastCorner (s : ℕ) : Fin (ChebyshevGeometry.size s) := Fin.last (4 * s ^ 2 + 1)

/-- Pair coordinates expressed in the frozen target plane; source §2.1. -/
def coordinates (p : ℝ × ℝ) : Plane := ![p.1, p.2]

/-- The evaluated target polynomial field in pair coordinates; source §2.2, line 207. -/
def pairValue (X : PolynomialVectorField) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Hilbert16Target.fieldValue X (coordinates p) 0,
    Hilbert16Target.fieldValue X (coordinates p) 1)

/-- The source `A`, as an actual bivariate polynomial, §2.1, line 179. -/
def polynomialA (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.C (1 / 2 : ℝ) *
    (ChebyshevData.T s).eval₂ MvPolynomial.C (MvPolynomial.X 0)) ^ 2 +
      MvPolynomial.X 1 ^ 2 - 1

/-- The source `B = A + εR(y)`, as a polynomial, §2.1, lines 177–179. -/
def polynomialB (s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  polynomialA s + MvPolynomial.C (ChebyshevData.epsilon s) *
    (ChebyshevData.R s).eval₂ MvPolynomial.C (MvPolynomial.X 1)

/-- The source bottom factor `C = c₀ - y`, as a polynomial, §2.1, line 179. -/
def polynomialC : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ChebyshevData.bottomLevel - MvPolynomial.X 1

/-- The three source polynomials in the order `A,B,C`, §2.2, line 207. -/
def componentPolynomial (s : ℕ) : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![polynomialA s, polynomialB s, polynomialC]

/-- Actual boundary intersections of two distinct source factors, §2.1, `lem:geom`. -/
def corners (s : ℕ) : Set (ℝ × ℝ) :=
  {p | p ∈ ChebyshevData.boundary s ∧
    ∃ i j : Fin 3, i ≠ j ∧
      ChebyshevGeometry.factor s i p = 0 ∧ ChebyshevGeometry.factor s j p = 0}

/-- A labeling of exactly all source corners, §2.2, line 213.
No spectral, ODE, or saddle-ratio hypothesis occurs in this predicate. -/
def IsCornerEnumeration (s : ℕ) (p : Fin (ChebyshevGeometry.size s) → ℝ × ℝ) : Prop :=
  Function.Injective p ∧ Set.range p = corners s

/-- The boundary with all actual corners removed, source §2.2, line 209. -/
def regularBoundary (s : ℕ) : Set (ℝ × ℝ) :=
  ChebyshevData.boundary s \ corners s

/-- A nonempty connected component of the punctured source boundary is an open edge.
Source: §2.1, `lem:geom`, and the boundary connections in §2.2, lines 209–213. -/
def IsOpenEdge (s : ℕ) (E : Set (ℝ × ℝ)) : Prop :=
  ∃ p ∈ regularBoundary s, E = connectedComponentIn (regularBoundary s) p

/-- Constant and linear polynomial coefficients for the three source weights.
Source: the fixed-grid interpolation and last-node variation, §2.2, lines 199–213. -/
structure AffineWeights where
  /-- Constant part of each weight. -/
  base : Fin 3 → MvPolynomial (Fin 2) ℝ
  /-- Coefficient of the parameter in each weight. -/
  slope : Fin 3 → MvPolynomial (Fin 2) ℝ

/-- The source weights, affine coefficient by coefficient in `τ`, §2.2, line 213. -/
def AffineWeights.weight (W : AffineWeights) (τ : ℝ) (i : Fin 3) :
    MvPolynomial (Fin 2) ℝ :=
  W.base i + MvPolynomial.C τ * W.slope i

/-- The polynomial rotation `J∇F = (-∂yF,∂xF)`, source §2.2, lines 205–207. -/
def rotatedGradient (F : MvPolynomial (Fin 2) ℝ) : PolynomialVectorField :=
  ![-MvPolynomial.pderiv 1 F, MvPolynomial.pderiv 0 F]

/-- Exactly the source field `w_A BC J∇A + w_B AC J∇B + w_C AB J∇C`, §2.2. -/
def field (s : ℕ) (W : AffineWeights) (τ : ℝ) : PolynomialVectorField :=
  fun i ↦
    W.weight τ 0 * polynomialB s * polynomialC * rotatedGradient (polynomialA s) i +
    W.weight τ 1 * polynomialA s * polynomialC * rotatedGradient (polynomialB s) i +
    W.weight τ 2 * polynomialA s * polynomialB s * rotatedGradient polynomialC i

/-- Invariance throughout every open solution interval, source §2.2, line 209.
No global existence of solutions away from the compact boundary is asserted. -/
def ZeroCurveInvariant (V : (ℝ × ℝ) → ℝ × ℝ) (F : (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (I : Set ℝ), IsOpen I → OrdConnected I →
    ∀ (γ : ℝ → ℝ × ℝ), IsIntegralCurveOn γ (fun _ ↦ V) I →
      ∀ t₀ ∈ I, F (γ t₀) = 0 → ∀ t ∈ I, F (γ t) = 0

/-- A genuine planar saddle with the forward stable-to-unstable ratio `ν`.
Source: the diagonal corner linearization and ratio in §2.2, lines 209–213.
The continuous linear equivalence conjugates the full derivative to `diag(-μ,λ)`;
thus these are its two eigenvalues, with `μ,λ > 0`, and the ratio is `μ/λ`. -/
def HasForwardSaddleRatio (V : (ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ) (ν : ℝ) : Prop :=
  V p = 0 ∧ ∃ (μ rate : ℝ) (P : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)),
    0 < μ ∧ 0 < rate ∧ μ / rate = ν ∧
      ∀ z : ℝ × ℝ, P (fderiv ℝ V p z) = (-μ * (P z).1, rate * (P z).2)

/-- An entire open edge is one complete oriented heteroclinic trajectory.
Source: §2.2, lines 209–213, with the time-change proof in `G03_RegularArcOrbit`.
The image is exactly `E`; injectivity excludes a constant or periodic trajectory. -/
def IsCompleteConnection (V : (ℝ × ℝ) → ℝ × ℝ) (E : Set (ℝ × ℝ))
    (a b : ℝ × ℝ) : Prop :=
  a ≠ b ∧ V a = 0 ∧ V b = 0 ∧ ∃ γ : ℝ → ℝ × ℝ,
    Function.Injective γ ∧ Set.range γ = E ∧
      (∀ t, HasDerivAt γ (V (γ t)) t) ∧
      Tendsto γ atBot (𝓝 a) ∧ Tendsto γ atTop (𝓝 b)

/-- The parameter-dependent source ratio, §2.2, line 213.
Only the final corner receives `τ`; the radius used below is `ν(last)/2`. -/
def prescribedRatio (s : ℕ) (ν : Fin (ChebyshevGeometry.size s) → ℝ) (τ : ℝ)
    (k : Fin (ChebyshevGeometry.size s)) : ℝ :=
  ν k + if k = lastCorner s then τ else 0

/-- Independent positive forward saddle ratios on the exact Chebyshev polycycle.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–213;
DAG node `G03_InvariantSaddles`. The two conclusions first supply a complete corner
enumeration and then work for every such enumeration, including any chosen cyclic one.
The edge endpoints are chosen before `τ`, so their positions, orientation and geometric
connection images are fixed for the whole parameter interval. Joint analyticity is a
conclusion for the actual polynomial field, not an input hypothesis.

Proof (the ten steps of the DAG):
1. `G01_ChebyshevGeometry` gives the `4s²+2` distinct boundary corners, exactly two
   vanishing factors at each, regular edges, and one counterclockwise Jordan contour.
   The upper rows have `2s` nodes each; the bottom row has the two `A=C` auxiliary
   nodes and the two `B=C` corners. These four nodes are distinct and `4 ≤ 2s`.
   This gives the enumeration existence and identifies the connected components used
   in `IsOpenEdge`. Unused `A=C` points are outside the boundary.
2. For arbitrary weights put `D_ij = ∂xF_i ∂yF_j - ∂yF_i ∂xF_j`. The identity
   `∇F_i · J∇F_j = -D_ij` gives the polynomial cofactor identity
   `X(F_i)=F_i K_i`, where `K_i=-∑_{j≠i} w_j F_ℓ D_ij` and `ℓ` is the third label.
   Evaluation commutes with the univariate lifts and formal derivatives; hence these
   polynomials evaluate to exactly the existing `ChebyshevData.A,B,C`.
3. Analytic polynomial evaluation gives the needed regularity. Along a solution,
   `h=F_i∘γ` satisfies `h'=K_i(γ)h`. On each compact time segment the coefficient is
   bounded; Gronwall, also applied with reversed time, proves zero-set invariance.
   This is `G03_CofactorFlowInvariance` and includes singular intersections.
4. `G03_PartialDegreeBound` bounds the gradients of `A,B` by `2s-1` and that of `C`
   by zero. Each unweighted summand has component degree at most `4s`, including
   `AB J∇C`. Weights of degree at most `8s-2` give field degree at most `12s-2`.
5. On an edge with active factor `F_i`, the field is `w_i F_j F_ℓ J∇F_i` with
   strictly positive coefficient and nonzero gradient. It has positive x velocity
   on the bottom and negative x velocity on the upper boundary. There are no other
   zeros on the boundary, and every intersection corner is a zero.
6. At a corner put `d=F_ℓ(p)<0`, `D=D_ij(p)≠0` and `a=dD`. Differentiating the
   cofactor identities at this equilibrium, the invertible matrix with rows
   `∇F_i(p),∇F_j(p)` conjugates the derivative to `diag(-a w_j(p),a w_i(p))`.
   Derivatives of weights disappear because they multiply vanishing factors.
7. If `a>0`, prescribe `w_j(p)=ν_k`, `w_i(p)=1`; if `a<0`, prescribe
   `w_i(p)=ν_k`, `w_j(p)=1`. Put the third value equal to one and all values at the
   unused bottom nodes equal to one. A swap of coordinates in the second case gives
   stable eigenvalue `-μ` and unstable eigenvalue `λ`, with `μ/λ=ν_k` in both cases.
8. Apply `G02_PositiveInterpolation` to the three tables on the same grid. Its
   squared Lagrange formula gives globally positive weights, the exact nodal values,
   and degree at most `8s-2`. This constructs one field realizing all ratios.
9. Parameterize each closed edge by its x coordinate in the stated orientation.
   It is a regular smooth arc `c:[0,1]→ℝ²` with distinct corner endpoints. Set
   `a_edge=(X(c)·c')/(c'·c')`, using the coordinate dot product. This is C¹ near
   `[0,1]`, is positive inside and zero at both endpoints, and `X(c)=a_edge c'`.
   The time integral of `1/a_edge` diverges at both endpoints, since a C¹ speed
   vanishing there is bounded above by a constant times distance to the endpoint.
   `G03_RegularArcOrbit` inverts this time change and supplies the injective global
   trajectory with the exact edge image and the two required infinite-time limits.
10. Change only the numerator weight at the last node from `ν_last` to `ν_last+τ`.
    For `|τ|<ν_last/2` all nodal values stay positive. The interpolation formula is
    linear in the table entries, hence yields `W.base + C τ * W.slope` with the
    same degree bounds. The resulting field is polynomial jointly in `(τ,x,y)`,
    hence real analytic by `G03_MvPolynomialAnalytic`. All preceding properties hold
    for this interval; only the last ratio changes. Edge time parametrizations may
    vary, but their sets, oriented endpoints and all corner positions stay fixed.
-/
theorem invariantSaddles (s : ℕ) (hs : 2 ≤ s) :
    (∀ (i : Fin 3) (p : ℝ × ℝ),
      MvPolynomial.eval (coordinates p) (componentPolynomial s i) =
        ChebyshevGeometry.factor s i p) ∧
    (∃ p : Fin (ChebyshevGeometry.size s) → ℝ × ℝ, IsCornerEnumeration s p) ∧
    ∀ (p : Fin (ChebyshevGeometry.size s) → ℝ × ℝ), IsCornerEnumeration s p →
      ∀ (ν : Fin (ChebyshevGeometry.size s) → ℝ), (∀ k, 0 < ν k) →
        0 < ν (lastCorner s) / 2 ∧ ∃ W : AffineWeights,
          AnalyticOnNhd ℝ
            (fun z : ℝ × (ℝ × ℝ) ↦ pairValue (field s W z.1) z.2) Set.univ ∧
          (∀ τ : ℝ, |τ| < ν (lastCorner s) / 2 →
            (∀ (i : Fin 3) (z : Plane), 0 < MvPolynomial.eval z (W.weight τ i)) ∧
            (∀ i : Fin 3, (W.weight τ i).totalDegree ≤ 8 * s - 2) ∧
            (∀ i : Fin 2, (field s W τ i).totalDegree ≤ 12 * s - 2) ∧
            (∀ i : Fin 3, ZeroCurveInvariant (pairValue (field s W τ))
              (ChebyshevGeometry.factor s i)) ∧
            (∀ z ∈ ChebyshevData.boundary s,
              pairValue (field s W τ) z = 0 ↔ z ∈ corners s) ∧
            (∀ k, HasForwardSaddleRatio (pairValue (field s W τ)) (p k)
              (prescribedRatio s ν τ k)) ∧
            (∀ z ∈ regularBoundary s,
              (z.2 = ChebyshevData.bottomLevel ∧ 0 < (pairValue (field s W τ) z).1) ∨
              (ChebyshevData.bottomLevel < z.2 ∧ (pairValue (field s W τ) z).1 < 0))) ∧
          (∀ E : Set (ℝ × ℝ), IsOpenEdge s E →
            ∃ a ∈ corners s, ∃ b ∈ corners s, ∀ τ : ℝ,
              |τ| < ν (lastCorner s) / 2 →
                IsCompleteConnection (pairValue (field s W τ)) E a b) := by
  classical
  have evalLift (P : Polynomial ℝ) (i : Fin 2) (z : Plane) :
      MvPolynomial.eval z (P.eval₂ MvPolynomial.C (MvPolynomial.X i)) = P.eval (z i) := by
    have hcomp : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℝ := by
      ext a
      simp
    rw [Polynomial.hom_eval₂, hcomp, MvPolynomial.eval_X]
    rfl
  have heval (i : Fin 3) (p : ℝ × ℝ) :
      MvPolynomial.eval (coordinates p) (componentPolynomial s i) =
        ChebyshevGeometry.factor s i p := by
    fin_cases i <;>
      simp [componentPolynomial, polynomialA, polynomialB, polynomialC,
        ChebyshevGeometry.factor, ChebyshevData.A, ChebyshevData.B, ChebyshevData.C,
        ChebyshevData.H, ChebyshevData.q, ChebyshevData.f, evalLift, coordinates] <;> ring
  obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
  refine ⟨heval, ⟨g.vertex, g.vertex_injective, g.vertex_range_eq_intersections⟩, ?_⟩
  intro p hp ν hν
  refine ⟨half_pos (hν (lastCorner s)), ?_⟩
  have hA : (polynomialA s).totalDegree ≤ 2 * s := by
    have hlift := MvPolynomial.totalDegree_univariateLift_le (ChebyshevData.T s) (0 : Fin 2)
    have hT : (ChebyshevData.T s).natDegree = s := by
      simp [ChebyshevData.T, Polynomial.Chebyshev.natDegree_T]
    rw [hT] at hlift
    unfold polynomialA
    apply (MvPolynomial.totalDegree_sub_C_le _ 1).trans
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_pow _ _).trans
      have hm := MvPolynomial.totalDegree_mul
        (MvPolynomial.C (1 / 2 : ℝ))
        ((ChebyshevData.T s).eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)))
      simp only [MvPolynomial.totalDegree_C, zero_add] at hm
      omega
    · simp only [MvPolynomial.totalDegree_X_pow]
      omega
  have hB : (polynomialB s).totalDegree ≤ 2 * s := by
    have hR : (ChebyshevData.R s).natDegree ≤ 2 * s := by
      unfold ChebyshevData.R
      exact (Polynomial.natDegree_prod_le _ _).trans (by simp)
    have hlift := (MvPolynomial.totalDegree_univariateLift_le
      (ChebyshevData.R s) (1 : Fin 2)).trans hR
    unfold polynomialB
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le hA
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hlift)
  have hC : polynomialC.totalDegree ≤ 1 := by
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have hdegree (W : AffineWeights) (τ : ℝ)
      (hW : ∀ i : Fin 3, (W.weight τ i).totalDegree ≤ 8 * s - 2) (k : Fin 2) :
      (field s W τ k).totalDegree ≤ 12 * s - 2 := by
    exact (threeFactorFieldDegree (polynomialA s) (polynomialB s) polynomialC
      (W.weight τ) (2 * s) (8 * s - 2) (by omega) hA hB hC hW k).trans (by omega)
  have hanalytic (W : AffineWeights) : AnalyticOnNhd ℝ
      (fun z : ℝ × (ℝ × ℝ) ↦ pairValue (field s W z.1) z.2) Set.univ := by
    let coords : Fin 2 → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) :=
      ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))]
    have hpoly (P : MvPolynomial (Fin 2) ℝ) : AnalyticOnNhd ℝ
        (fun z : ℝ × (ℝ × ℝ) ↦ MvPolynomial.eval (coordinates z.2) P) Set.univ := by
      have hcoords (z : ℝ × (ℝ × ℝ)) :
          (fun i ↦ coords i z) = coordinates z.2 := by
        ext i
        fin_cases i <;> rfl
      simpa only [hcoords] using AnalyticOnNhd.eval_continuousLinearMap' coords P
    have hw (i : Fin 3) : AnalyticOnNhd ℝ
        (fun z : ℝ × (ℝ × ℝ) ↦ MvPolynomial.eval (coordinates z.2) (W.weight z.1 i))
        Set.univ := by
      simpa only [AffineWeights.weight, map_add, map_mul, MvPolynomial.eval_C,
        Pi.add_apply, Pi.mul_apply] using
        (hpoly (W.base i)).fun_add (analyticOnNhd_fst.mul (hpoly (W.slope i)))
    have hcomponent (i : Fin 2) : AnalyticOnNhd ℝ
        (fun z : ℝ × (ℝ × ℝ) ↦ Hilbert16Target.fieldValue (field s W z.1)
          (coordinates z.2) i) Set.univ := by
      simpa only [field, Hilbert16Target.fieldValue, map_add, map_mul,
        Pi.add_apply, Pi.mul_apply] using
        ((((hw 0).mul (hpoly (polynomialB s))).mul (hpoly polynomialC)).mul
          (hpoly (rotatedGradient (polynomialA s) i))).add
          ((((hw 1).mul (hpoly (polynomialA s))).mul (hpoly polynomialC)).mul
            (hpoly (rotatedGradient (polynomialB s) i))) |>.fun_add
          ((((hw 2).mul (hpoly (polynomialA s))).mul (hpoly (polynomialB s))).mul
            (hpoly (rotatedGradient polynomialC i)))
    exact (hcomponent 0).prod (hcomponent 1)
  have hinvariant (W : AffineWeights) (τ : ℝ) (i : Fin 3) :
      ZeroCurveInvariant (pairValue (field s W τ)) (ChebyshevGeometry.factor s i) := by
    have hF : (fun z : ℝ × ℝ ↦ MvPolynomial.eval (coordinates z)
        (componentPolynomial s i)) = ChebyshevGeometry.factor s i := funext (heval i)
    intro I hI hIord γ hγ t₀ ht₀ hz
    rw [← hF] at hz ⊢
    exact threeFactorPolynomialInvariance (polynomialA s) (polynomialB s) polynomialC
      (W.weight τ) i I hI hIord γ hγ t₀ ht₀ hz
  have hcornerzero (W : AffineWeights) (τ : ℝ) (z : ℝ × ℝ) (hz : z ∈ corners s) :
      pairValue (field s W τ) z = 0 := by
    obtain ⟨_, i, j, hij, hi, hj⟩ := hz
    rw [← heval i z] at hi
    rw [← heval j z] at hj
    fin_cases i <;> fin_cases j <;>
      simp_all [componentPolynomial, pairValue, field, Hilbert16Target.fieldValue]
  have hzeros (W : AffineWeights) (τ : ℝ)
      (horientation : ∀ z ∈ regularBoundary s,
        (z.2 = ChebyshevData.bottomLevel ∧ 0 < (pairValue (field s W τ) z).1) ∨
        (ChebyshevData.bottomLevel < z.2 ∧ (pairValue (field s W τ) z).1 < 0)) :
      ∀ z ∈ ChebyshevData.boundary s, pairValue (field s W τ) z = 0 ↔ z ∈ corners s := by
    intro z hz
    refine ⟨?_, hcornerzero W τ z⟩
    intro hv
    by_contra hc
    rcases horientation z ⟨hz, hc⟩ with h | h <;> simpa [hv] using h.2
  have hcorners : range g.vertex = corners s := g.vertex_range_eq_intersections
  have hdynamics (W : AffineWeights) (τ : ℝ)
      (hw : ∀ (i : Fin 3) (z : Plane), 0 < MvPolynomial.eval z (W.weight τ i)) :=
    chebyshevWeightedField s hs g (componentPolynomial s) (W.weight τ) heval hw
  have horientation (W : AffineWeights) (τ : ℝ)
      (hw : ∀ (i : Fin 3) (z : Plane), 0 < MvPolynomial.eval z (W.weight τ i)) :
      ∀ z ∈ regularBoundary s,
        (z.2 = ChebyshevData.bottomLevel ∧ 0 < (pairValue (field s W τ) z).1) ∨
        (ChebyshevData.bottomLevel < z.2 ∧ (pairValue (field s W τ) z).1 < 0) := by
    change ∀ z ∈ ChebyshevData.boundary s \ corners s, _
    rw [← hcorners]
    exact (hdynamics W τ hw).1
  have hconnections (W : AffineWeights)
      (hw : ∀ τ : ℝ, |τ| < ν (lastCorner s) / 2 →
        ∀ (i : Fin 3) (z : Plane), 0 < MvPolynomial.eval z (W.weight τ i)) :
      ∀ E : Set (ℝ × ℝ), IsOpenEdge s E →
        ∃ a ∈ corners s, ∃ b ∈ corners s, ∀ τ : ℝ,
          |τ| < ν (lastCorner s) / 2 →
            IsCompleteConnection (pairValue (field s W τ)) E a b := by
    intro E hE
    obtain ⟨z, hz, rfl⟩ := hE
    have hz' : z ∈ ChebyshevData.boundary s \ range g.vertex := by
      simpa only [regularBoundary, hcorners] using hz
    obtain ⟨e, he⟩ := g.connectedComponentIn_eq_edge z hz'
    have hv (j : Fin (ChebyshevGeometry.size s)) : g.vertex j ∈ corners s :=
      hcorners ▸ mem_range_self j
    refine ⟨g.vertex e, hv e, g.vertex (ChebyshevGeometry.next e),
      hv (ChebyshevGeometry.next e), ?_⟩
    intro τ hτ
    obtain ⟨γ, hinj, hrange, hode, hbot, htop⟩ := (hdynamics W τ (hw τ hτ)).2 e
    have hne : g.vertex e ≠ g.vertex (ChebyshevGeometry.next e) := by
      intro h
      have hi := g.edge_injective e (by norm_num : (0 : ℝ) ∈ Icc 0 1)
        (by norm_num : (1 : ℝ) ∈ Icc 0 1)
        (by simpa only [g.edge_start, g.edge_finish] using h)
      norm_num at hi
    refine ⟨hne, hcornerzero W τ _ (hv e),
      hcornerzero W τ _ (hv (ChebyshevGeometry.next e)), γ, hinj, ?_, hode, hbot, htop⟩
    simpa only [regularBoundary, ← hcorners, he] using hrange
  suffices hweights : ∃ W : AffineWeights,
      ∀ τ : ℝ, |τ| < ν (lastCorner s) / 2 →
        (∀ (i : Fin 3) (z : Plane), 0 < MvPolynomial.eval z (W.weight τ i)) ∧
        (∀ i : Fin 3, (W.weight τ i).totalDegree ≤ 8 * s - 2) ∧
        (∀ k, HasForwardSaddleRatio (pairValue (field s W τ)) (p k)
          (prescribedRatio s ν τ k)) by
    obtain ⟨W, hW⟩ := hweights
    refine ⟨W, hanalytic W, ?_, hconnections W (fun τ hτ ↦ (hW τ hτ).1)⟩
    intro τ hτ
    obtain ⟨hpos, hdeg, hratios⟩ := hW τ hτ
    have hdir := horientation W τ hpos
    exact ⟨hpos, hdeg, hdegree W τ hdeg, hinvariant W τ, hzeros W τ hdir,
      hratios, hdir⟩
  obtain ⟨base, slope, hweights⟩ := chebyshevAffineSaddleWeights s hs g
    (componentPolynomial s) heval p hp.1 (hp.2.trans hcorners.symm) ν hν (lastCorner s)
  exact ⟨⟨base, slope⟩, hweights⟩

end Hilbert16.InvariantSaddles
