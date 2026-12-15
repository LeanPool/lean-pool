/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HeightControl
public import LeanPool.Hilbert16.Algebra.MvPolynomial.UnivariateLiftDegree
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import LeanPool.Hilbert16.Proof.Geometry.BandSampling
public import LeanPool.Hilbert16.Proof.Geometry.BoundaryEdgeEndpoints
public import LeanPool.Hilbert16.Proof.Geometry.SamplingEdgeCoordinates
public import LeanPool.Hilbert16.Proof.Geometry.SamplingConcentrationZeros
public import LeanPool.Hilbert16.Proof.Geometry.SamplingConcentrationDegrees
public import LeanPool.Hilbert16.Proof.Geometry.SamplingQuadraticZeros
public import LeanPool.Hilbert16.Algebra.MvPolynomial.TensorLagrangeIndicator
public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry

/-!
# Edge samples and their polynomial indicators

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–231;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node: `G04_EdgeSamples`.

The edges, samples, component labels, and concentration polynomial are exactly those of
`SamplingData`. `Specification` packages conclusions about these objects, including regular
closed-edge coordinates and the coordinate-independent quadratic-zero assertion. None of its
fields is an input hypothesis of `exists_edgeSamples`.

The indicators use ordinary, unsquared tensor Lagrange bases. On an edge with two samples
both values are one. No positivity of an indicator, or constancy on an entire edge, is claimed.
The sole postponed proof is the named existence theorem at the end of this module.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.EdgeSampling

open Set SamplingData
open scoped Topology ContDiff

/-- Evaluate a source bivariate polynomial at the pair coordinates used by the host.
Source: §2.1 and §2.3, with coordinate `0 = x` and coordinate `1 = y`. -/
def evalAt (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2) P

/-- The ordinary tensor Lagrange indicator of a set on a finite horizontal grid.
Source: §2.3, line 227. The outer basis is in `y` and each inner basis is in `x`.
Only membership at the given grid points enters the coefficients; bases are not squared. -/
def indicatorPolynomial {n : ℕ} (c : Fin n → ℝ) (R : Fin n → Finset ℝ)
    (E : Set (ℝ × ℝ)) : MvPolynomial (Fin 2) ℝ := by
  classical
  exact ∑ i : Fin n,
    (Lagrange.basis Finset.univ c i).eval₂ MvPolynomial.C (MvPolynomial.X 1) *
      ∑ x ∈ R i, MvPolynomial.C (if (x, c i) ∈ E then (1 : ℝ) else 0) *
        (Lagrange.basis (R i) id x).eval₂ MvPolynomial.C (MvPolynomial.X 0)

/-- All sampling conclusions for the exact source host, §2.3, lines 217–227.

Finite rows and regular edge coordinates are witnesses, not assumptions. The polynomial
indicators are the explicit formula above, and all zero statements concern the existing `Z`.
The quadratic conclusion applies to every regular C² parameter on an open edge near a sample;
the supplied closed-edge coordinates make this condition nonvacuous and support integration.
-/
structure Specification (s : ℕ) where
  /-- All actual open edges, with their exact total count. -/
  edges_finite : (openEdges s).Finite
  edges_count : (openEdges s).ncard = 4 * s ^ 2 + 2
  component_unique : ∀ E ∈ openEdges s, ∃! F, IsComponentEdge s F E
  edgesA_count : {E | IsComponentEdge s .A E}.ncard = 2 * s ^ 2
  edgesB_count : {E | IsComponentEdge s .B E}.ncard = 2 * s ^ 2 + 1
  edgesC_count : {E | IsComponentEdge s .C E}.ncard = 1
  /-- The finite horizontal rows contain every real solution of their defining equation. -/
  rowA : Fin s → Finset ℝ
  /-- Abscissae of the roots in each horizontal row for the second component. -/
  rowB : Fin (s + 1) → Finset ℝ
  rowA_iff : ∀ i x, x ∈ rowA i ↔ ChebyshevData.A s (x, d s i) = 0
  rowB_iff : ∀ i x, x ∈ rowB i ↔ ChebyshevData.B s (x, e s i) = 0
  rowA_count : ∀ i, (rowA i).card = 2 * s
  rowB_count : ∀ i, (rowB i).card = 2 * s
  rowA_regular : ∀ i, ∀ x ∈ rowA i,
    x ∈ Ioo (-1 : ℝ) 1 ∧ deriv (ChebyshevData.q s) x ≠ 0
  rowB_regular : ∀ i, ∀ x ∈ rowB i,
    x ∈ Ioo (-1 : ℝ) 1 ∧ deriv (ChebyshevData.q s) x ≠ 0
  /-- Samples belong to actual open edges, and never to vertices. -/
  samples_finite : (samples s).Finite
  samples_in_boundary : samples s ⊆ ChebyshevData.boundary s \ vertices s
  samples_on_edges : ∀ p ∈ samples s, ∃ E ∈ openEdges s, p ∈ E
  edgeA_samples : ∀ E, IsComponentEdge s .A E →
    (edgeSamples s E).ncard = 1 ∧ edgeSamples s E ⊆ samplesA s
  edgeB_samples : ∀ E, IsComponentEdge s .B E →
    ((edgeSamples s E).ncard = 1 ∨ (edgeSamples s E).ncard = 2) ∧
      edgeSamples s E ⊆ samplesB s
  edgeC_samples : ∀ E, IsComponentEdge s .C E → edgeSamples s E = samplesC
  /-- One regular coordinate on the entire closure of each actual open edge. -/
  param : {E // E ∈ openEdges s} → ℝ → ℝ × ℝ
  param_open_image : ∀ E, param E '' Ioo 0 1 = E.val
  param_closed_image : ∀ E, param E '' Icc 0 1 = closure E.val
  param_injective : ∀ E, InjOn (param E) (Icc 0 1)
  param_smooth : ∀ E, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (param E) t
  param_regular : ∀ E, ∀ t ∈ Icc (0 : ℝ) 1, deriv (param E) t ≠ 0
  param_endpoints : ∀ E, param E 0 ∈ vertices s ∧ param E 1 ∈ vertices s
  /-- Exact source degree and zero-set assertions, including endpoint positivity. -/
  Z_nonnegative : ∀ p, 0 ≤ evalAt (Z s) p
  Z_degree : (Z s).totalDegree = 8 * s + 2
  UA_degree : (heightProductA s).totalDegree = s
  UB_degree : (heightProductB s).totalDegree = s + 1
  Z_zero_iff : ∀ p, evalAt (Z s) p = 0 ↔ p ∈ samples s
  Z_at_vertices : ∀ p ∈ vertices s, 0 < evalAt (Z s) p
  Z_on_closed_edge : ∀ E ∈ openEdges s, ∀ p ∈ closure E,
    (evalAt (Z s) p = 0 ↔ p ∈ edgeSamples s E) ∧
      (p ∉ edgeSamples s E → 0 < evalAt (Z s) p)
  /-- Nondegenerate quadratic zeros in every regular local edge parameter.
  The coefficient may depend on the sample and parameter, and is strictly positive. -/
  quadratic : ∀ E ∈ openEdges s, ∀ (γ : ℝ → ℝ × ℝ) (t₀ : ℝ) (U : Set ℝ),
    IsOpen U → t₀ ∈ U → ContDiffOn ℝ 2 γ U → MapsTo γ U E →
    γ t₀ ∈ edgeSamples s E → deriv γ t₀ ≠ 0 →
    let z : ℝ → ℝ := fun t ↦ evalAt (Z s) (γ t)
    ∃ c : ℝ, 0 < c ∧ z t₀ = 0 ∧ deriv z t₀ = 0 ∧
      deriv (deriv z) t₀ = 2 * c ∧
      Filter.Tendsto (fun t ↦ z t / (t - t₀) ^ 2) (𝓝[≠] t₀) (𝓝 c) ∧
      ∃ η : ℝ, 0 < η ∧ Ioo (t₀ - η) (t₀ + η) ⊆ U ∧
        ∀ t, |t - t₀| < η →
          c / 2 * (t - t₀) ^ 2 ≤ z t ∧ z t ≤ 2 * c * (t - t₀) ^ 2
  /-- Indicator values are required on the entire same-component sample grid. -/
  indicatorA_value : ∀ E, ∀ p ∈ samplesA s,
    evalAt (indicatorPolynomial (d s) rowA E) p =
      @ite ℝ (p ∈ E) (Classical.propDecidable _) 1 0
  indicatorB_value : ∀ E, ∀ p ∈ samplesB s,
    evalAt (indicatorPolynomial (e s) rowB E) p =
      @ite ℝ (p ∈ E) (Classical.propDecidable _) 1 0
  indicatorA_degree : ∀ E, (indicatorPolynomial (d s) rowA E).totalDegree ≤ 3 * s - 2
  indicatorB_degree : ∀ E, (indicatorPolynomial (e s) rowB E).totalDegree ≤ 3 * s - 1

/-- The source sampler for a chosen component and edge, §2.3, line 227.
Its data are the explicit unsquared interpolants for `A,B`, and exactly `1` for `C`.
Use the unique active component of an actual open edge when forming perturbations. -/
def Specification.sampler {s : ℕ} (h : Specification s)
    (F : PerturbationFamily.Component) (E : Set (ℝ × ℝ)) : MvPolynomial (Fin 2) ℝ :=
  match F with
  | .A => indicatorPolynomial (d s) h.rowA E
  | .B => indicatorPolynomial (e s) h.rowB E
  | .C => 1

/-- Sampling, quadratic zeros, and explicit polynomial indicators for the original host.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–231;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node: `G04_EdgeSamples`.

Proof (to be formalized in stage 3):

1. HeightControl orders the distinct source levels as
   `c₀ < e₀ < c₁ < d₁ < c₂ < e₁ < ... < c_(2s-1) < d_s < c_(2s) < e_s`.
   Thus `R(d_l)<0`, `R(e_l)>0`, and no sampler height is a vertex height. At an A
   sample the other factors satisfy `B=epsilon*R(d_l)<0` and `C<0`; at a B sample
   they satisfy `A=-epsilon*R(e_l)<0` and `C<0`. The midpoint (0,c₀) is interior
   to the C edge, since its endpoints have abscissas ±b with b>1.

2. Apply G04B_BandSampling, using G01 geometry, HeightControl, and G01L levels.
   Each of s A bands has 2s edges with one sample each. The interior s-1 B bands
   have 2s edges each, the top has s edges with two samples, and the bottom has
   s-1 edges with two samples and two exterior edges with one. Add the single C
   edge. These are exactly the connected components used by openEdges; each has
   one active component. They give the claimed counts and sample incidence.
   Every row has exactly 2s distinct roots, all in (-1,1), with q' nonzero:
   its q-level lies strictly between 0 and 1/4. Use these roots as rowA and rowB.
   Their finite union proves samples_finite. Every sample has a unique open edge.

3. The regular closed-edge coordinates of G01 parametrize these components.
   To identify the two descriptions, each G01 open arc is connected and is open
   in the boundary with vertices removed by its local regular graph description.
   Its complement there is a finite union of the other such open arcs, so it is
   also closed. A connected component cannot meet two of these disjoint arcs;
   therefore the arcs are precisely openEdges. Transfer G01's coordinates, smoothness,
   injectivity and nonzero derivatives. Compactness of the closed image, density
   of (0,1) in [0,1], and continuity identify the closed image with the closure.
   Its only points outside the open edge are its two endpoint vertices.

4. Each factor of Z is a sum of real squares. The first vanishes exactly where
   A=0 and y=d_l, the second where B=0 and y=e_l, and the last at (0,c₀).
   Hence Z is nonnegative everywhere, and its entire real zero set is samples.
   Samples lie in open edges and never at vertices. Thus Z is positive at vertices
   and on every closed edge away from its own sample set. This also proves that
   an endpoint of one edge cannot contribute a sample from another edge.

5. At an A sample (a,d_l), the implicit graph has
   `y'(a)=-q'(a)/(2*d_l)≠0`. The simple height root has
   `heightProductA'(d_l)=∏_(k≠l)(d_l-d_k)≠0`. Restricted to this graph, Z=g²h with
   `g(x)=heightProductA(y(x))` and `h=(B²+U_B²)(C²+x²)>0` at the sample.
   For B use `y'(a)=-q'(a)/H'(e_l)≠0` and `g(x)=heightProductB(y(x))`, with
   `h=(A²+U_A²)(C²+x²)>0`. For C use y=c₀, g(x)=x, and
   `h=(A²+heightProductA(c₀)²)(B²+heightProductB(c₀)²)>0` at x=0.
   G04Q_PositiveSquareZero yields a positive coefficient g'(a)²h(a), zero
   first derivative, second derivative twice that coefficient, the punctured
   quotient limit, and positive two-sided quadratic bounds.

6. For any C² curve γ in the open edge with nonzero velocity at a sample,
   differentiate its active equation. The y derivative of that equation is
   nonzero (2y for A, H'(y) for B, and -1 for C), so nonzero velocity forces
   the x velocity to be nonzero. Locally γ is the same graph composed with its
   x coordinate. The reparameterization clause of G04Q multiplies the coefficient
   by the square of this nonzero x velocity. This proves quadratic as stated;
   shrink its neighborhood within the given open U to obtain the displayed η.
   Apply this separately at both samples of a double-sample edge.

7. The recurrence for T_s gives degree s and leading coefficient 2^(s-1).
   Thus f has degree s, and A,B have total degree 2s. The monic height products
   heightProductA,heightProductB have degrees s,s+1. Since s≥2, the first two factors of Z
     have degree
   at most 4s each, and its last factor has degree 2, giving the upper bound
   8s+2. On specializing y=0 the first two factors have degree 4s with leading
   coefficient c^4, where c=2^(s-2)≠0 is the leading coefficient of f.
   The last factor becomes x²+c₀². Their product has degree 8s+2 and leading
   coefficient c^8≠0. Specialization cannot increase total degree, proving equality.

8. For A use indicatorPolynomial with the s heights d and their rowA root sets;
   for B use the s+1 heights e and rowB. Distinct heights and the finite root sets
   permit Lagrange.eval_basis_self and eval_basis_of_ne. At any grid point, both
   sums collapse to its prescribed membership indicator. This works for every E,
   and in particular gives one at both samples on a double-sample B edge.
   Lagrange.natDegree_basis bounds the outer/inner degrees by s-1 and 2s-1
   for A, and s and 2s-1 for B. Use G02_UnivariateLiftDegree to lift them into the
   two variables without increasing degree, add the bounds
   under multiplication, and bound the finite sums: 3s-2 and 3s-1, respectively.
   The C sampler is definitionally 1. No squared basis, off-grid positivity,
   or constant-on-edge assertion is used. Collect all witnesses into Specification.
-/
theorem exists_edgeSamples (s : ℕ) (hs : 2 ≤ s) : Nonempty (Specification s) := by
  classical
  let b := bandSampling s hs
  obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
  let RA (i : Fin s) := (b.a_rows i).1.toFinset
  let RB (i : Fin (s + 1)) := (b.b_rows i).1.toFinset
  have hRA (i : Fin s) (x : ℝ) : x ∈ RA i ↔ ChebyshevData.A s (x, d s i) = 0 := by
    simp [RA]
  have hRB (i : Fin (s + 1)) (x : ℝ) :
      x ∈ RB i ↔ ChebyshevData.B s (x, e s i) = 0 := by simp [RB]
  have hRAC (i : Fin s) : (RA i).card = 2 * s := by
    rw [← Set.ncard_eq_toFinset_card _ (b.a_rows i).1]
    exact (b.a_rows i).2.1
  have hRBC (i : Fin (s + 1)) : (RB i).card = 2 * s := by
    rw [← Set.ncard_eq_toFinset_card _ (b.b_rows i).1]
    exact (b.b_rows i).2.1
  have hfinA : (samplesA s).Finite := by
    apply (Set.finite_iUnion (fun i : Fin s ↦
      (b.a_rows i).1.image (fun x : ℝ ↦ (x, d s i)))).subset
    rintro ⟨x, y⟩ ⟨⟨i, hi⟩, hz⟩
    dsimp at hi
    subst y
    exact mem_iUnion.mpr ⟨i, x, hz, rfl⟩
  have hfinB : (samplesB s).Finite := by
    apply (Set.finite_iUnion (fun i : Fin (s + 1) ↦
      (b.b_rows i).1.image (fun x : ℝ ↦ (x, e s i)))).subset
    rintro ⟨x, y⟩ ⟨⟨i, hi⟩, hz⟩
    dsimp at hi
    subst y
    exact mem_iUnion.mpr ⟨i, x, hz, rfl⟩
  have hlabel {F G : PerturbationFamily.Component} {E : Set (ℝ × ℝ)}
      (hF : IsComponentEdge s F E) (hG : IsComponentEdge s G E) : F = G := by
    obtain ⟨K, hK, hu⟩ := b.unique_component E hF.1
    exact (hu F hF).trans (hu G hG).symm
  have hAc (E) (hE : IsComponentEdge s .A E) : (edgeSamples s E).ncard = 1 := by
    rcases (b.exhaustive E).mp hE.1 with ⟨i, hi⟩ | ⟨i, hi⟩ | hi | hi | hi | hi
    · exact ((b.a_bands i).2.2 E hi).2.2.2
    · cases hlabel hE hi.1
    · cases hlabel hE hi.1
    · cases hlabel hE hi.1
    · cases hlabel hE hi.1
    · cases hlabel hE hi
  have hBc (E) (hE : IsComponentEdge s .B E) :
      (edgeSamples s E).ncard = 1 ∨ (edgeSamples s E).ncard = 2 := by
    rcases (b.exhaustive E).mp hE.1 with ⟨i, hi⟩ | ⟨i, hi⟩ | hi | hi | hi | hi
    · cases hlabel hE hi.1
    · exact Or.inl ((b.b_middle i).2.2 E hi).2.2.2
    · exact Or.inr (b.b_top.2.2 E hi).2.2.2
    · exact Or.inr (b.b_valley.2.2 E hi).2.2
    · exact Or.inl (b.b_outer.2.2 E hi).2.2
    · cases hlabel hE hi
  have hAsub (E) (hE : IsComponentEdge s .A E) : edgeSamples s E ⊆ samplesA s := by
    rintro p ⟨hpE, (hpA | hpB) | hpC⟩
    · exact hpA
    · exact ((ne_of_lt (b.b_sample_signs p hpB).2.1) (hE.2.2 hpE)).elim
    · exact ((ne_of_lt (b.c_sample_signs p hpC).2.1) (hE.2.2 hpE)).elim
  have hBsub (E) (hE : IsComponentEdge s .B E) : edgeSamples s E ⊆ samplesB s := by
    rintro p ⟨hpE, (hpA | hpB) | hpC⟩
    · exact ((ne_of_lt (b.a_sample_signs p hpA).2.1) (hE.2.2 hpE)).elim
    · exact hpB
    · exact ((ne_of_lt (b.c_sample_signs p hpC).2.2) (hE.2.2 hpE)).elim
  have hCeq (E) (hE : IsComponentEdge s .C E) : edgeSamples s E = samplesC := by
    obtain ⟨w, hw, hc, hrest⟩ := b.c_edge
    have heq : E = {p : ℝ × ℝ | -w < p.1 ∧ p.1 < w ∧ p.2 = ChebyshevData.bottomLevel} := by
      have : E ∈ {E' | IsComponentEdge s .C E'} := hE
      rwa [hc, mem_singleton_iff] at this
    rw [heq]
    exact hrest.2.2.2.2
  choose param hparam using fun E : {E // E ∈ openEdges s} ↦
    samplingEdgeCoordinate s g E.val E.property
  have hZnon (p) : 0 ≤ evalAt (Z s) p := (samplingConcentrationZeros s p).1
  have hZzero (p) : evalAt (Z s) p = 0 ↔ p ∈ samples s :=
    (samplingConcentrationZeros s p).2
  have hZvertex (p) (hp : p ∈ vertices s) : 0 < evalAt (Z s) p := by
    apply lt_of_le_of_ne (hZnon p)
    intro hz
    exact (b.samples_on_edges ((hZzero p).mp hz.symm)).2 hp
  have hclosedSample (E) (hE : E ∈ openEdges s) (p) (hp : p ∈ closure E)
      (hps : p ∈ samples s) : p ∈ E := by
    by_contra hn
    obtain ⟨v, w, hvw, hv, hw, he⟩ := openEdge_endpoints_of_geometry s g E hE
    have hmem : p ∈ ({v, w} : Set (ℝ × ℝ)) := he ▸ ⟨hp, hn⟩
    rcases hmem with rfl | rfl
    · exact (b.samples_on_edges hps).2 hv
    · exact (b.samples_on_edges hps).2 hw
  obtain ⟨hZD, hAD, hBD⟩ := samplingConcentrationDegrees s hs
  refine ⟨{
    edges_finite := b.total_count.1
    edges_count := b.total_count.2
    component_unique := b.unique_component
    edgesA_count := b.a_count.2
    edgesB_count := b.b_count.2
    edgesC_count := b.c_count.2
    rowA := RA
    rowB := RB
    rowA_iff := hRA
    rowB_iff := hRB
    rowA_count := hRAC
    rowB_count := hRBC
    rowA_regular := fun i x hx ↦ (b.a_rows i).2.2 x ((hRA i x).mp hx)
    rowB_regular := fun i x hx ↦ (b.b_rows i).2.2 x ((hRB i x).mp hx)
    samples_finite := (hfinA.union hfinB).union (Set.finite_singleton _)
    samples_in_boundary := b.samples_on_edges
    samples_on_edges := fun p hp ↦ (b.unique_sample_edge p hp).exists
    edgeA_samples := fun E hE ↦ ⟨hAc E hE, hAsub E hE⟩
    edgeB_samples := fun E hE ↦ ⟨hBc E hE, hBsub E hE⟩
    edgeC_samples := hCeq
    param := param
    param_open_image := fun E ↦ (hparam E).1
    param_closed_image := fun E ↦ (hparam E).2.1
    param_injective := fun E ↦ (hparam E).2.2.1
    param_smooth := fun E ↦ (hparam E).2.2.2.1
    param_regular := fun E ↦ (hparam E).2.2.2.2.1
    param_endpoints := fun E ↦ (hparam E).2.2.2.2.2
    Z_nonnegative := hZnon
    Z_degree := hZD
    UA_degree := hAD
    UB_degree := hBD
    Z_zero_iff := hZzero
    Z_at_vertices := hZvertex
    Z_on_closed_edge := ?_
    quadratic := samplingQuadraticZeros s hs
    indicatorA_value := ?_
    indicatorB_value := ?_
    indicatorA_degree := ?_
    indicatorB_degree := ?_
  }⟩
  · intro E hE p hp
    have hz : evalAt (Z s) p = 0 ↔ p ∈ edgeSamples s E := by
      rw [hZzero]
      exact ⟨fun h ↦ ⟨hclosedSample E hE p hp h, h⟩, fun h ↦ h.2⟩
    refine ⟨hz, fun hn ↦ lt_of_le_of_ne (hZnon p) ?_⟩
    exact fun he ↦ hn (hz.mp he.symm)
  · intro E p hp
    obtain ⟨⟨i, hi⟩, hz⟩ := hp
    have heq : p = (p.1, d s i) := Prod.ext rfl hi
    have hr : p.1 ∈ RA i := (hRA i p.1).mpr (heq ▸ hz)
    have h := (tensorLagrangeIndicator (d s) RA b.distinct_heights.1
      (fun i ↦ (hRAC i).le) E).1 i p.1 hr
    change evalAt (indicatorPolynomial (d s) RA E) (p.1, d s i) = _ at h
    simpa only [← heq] using h
  · intro E p hp
    obtain ⟨⟨i, hi⟩, hz⟩ := hp
    have heq : p = (p.1, e s i) := Prod.ext rfl hi
    have hr : p.1 ∈ RB i := (hRB i p.1).mpr (heq ▸ hz)
    have h := (tensorLagrangeIndicator (e s) RB b.distinct_heights.2.1
      (fun i ↦ (hRBC i).le) E).1 i p.1 hr
    change evalAt (indicatorPolynomial (e s) RB E) (p.1, e s i) = _ at h
    simpa only [← heq] using h
  · intro E
    have h := (tensorLagrangeIndicator (d s) RA b.distinct_heights.1
      (fun i ↦ (hRAC i).le) E).2
    change (indicatorPolynomial (d s) RA E).totalDegree ≤ _ at h
    omega
  · intro E
    have h := (tensorLagrangeIndicator (e s) RB b.distinct_heights.2.1
      (fun i ↦ (hRBC i).le) E).2
    change (indicatorPolynomial (e s) RB E).totalDegree ≤ _ at h
    omega

end Hilbert16.EdgeSampling
