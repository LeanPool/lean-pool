/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevData
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.PositiveInterpolation
public import LeanPool.Hilbert16.Proof.Geometry.SamplingData
public import LeanPool.Hilbert16.Proof.Geometry.PerturbationFamily

/-!
# The specified source host family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 170–237; `coord/PROOF_ROUTE.md`, Section 2. DAG node: `D_HostSourceFamily`.

The cyclic geometry is the existing `ChebyshevGeometry.Geometry`, including its actual
source vertices, boundary partition, endpoints and positively oriented regular arcs.
`Labeling` additionally identifies those arrays with the existing `SamplingData` sets.
These are geometric input specifications: their existence belongs to G01/G03/G04, and
no existence theorem, return map, gap regularity or rank assertion is assumed here.

Every polynomial coefficient below is given by a formula. The interpolation rows are
the real roots of the actual source polynomials restricted to the prescribed heights.
The bottom row includes both A=C auxiliary nodes as well as the two B=C corners.
The incoming component receives the ratio; the outgoing component receives one.
This is the forward stable-to-unstable convention, including the corrected Dulac direction.
Samplers use ordinary, unsquared Lagrange interpolation of the full edge sample set.

All fields are evaluated using the frozen target's `fieldValue`. No new definition of
a planar polynomial field, connection, branch hit or separatrix gap is introduced.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSourceFamily

open Hilbert16Target PerturbationFamily

/-- The one index type for source corners, outgoing edges and gap parameters, §2.1. -/
abbrev Edge (s : ℕ) := Fin (ChebyshevGeometry.size s)

/-- The incoming edge at corner `k`, in the cyclic order of source §2.2. -/
def previous {s : ℕ} (k : Edge s) : Edge s :=
  ⟨(k.val + ChebyshevGeometry.size s - 1) % ChebyshevGeometry.size s,
    Nat.mod_lt _ (by unfold ChebyshevGeometry.size; omega)⟩

/-- The source's last corner, whose ratio alone varies with `τ`, §2.2, line 213. -/
def last (s : ℕ) : Edge s :=
  ⟨4 * s ^ 2 + 1, by unfold ChebyshevGeometry.size; omega⟩

/-- Convert the geometry's actual active factor `0=A,1=B,2=C` to the existing
perturbation-component labels; source §§2.1–2.3. -/
def component {s : ℕ} (g : ChebyshevGeometry.Geometry s) (e : Edge s) : Component :=
  match (g.active e).val with
  | 0 => .A
  | 1 => .B
  | _ => .C

/-- The open image of a source edge in its existing positive parametrization, §2.1. -/
def edgeSet {s : ℕ} (g : ChebyshevGeometry.Geometry s) (e : Edge s) : Set (ℝ × ℝ) :=
  g.edge e '' Set.Ioo 0 1

/-- A cyclic labeling of exactly the source vertices and open edges, §§2.1–2.3.
The geometry already supplies injectivity, endpoints, a disjoint exhaustive partition,
smoothness, regularity and the positive `J∇F` direction. The added fields identify this
with `SamplingData`'s intrinsic sets and component labels. They are geometric obligations,
not assumptions about the field's dynamics or its splitting Jacobian. -/
structure Labeling (s : ℕ) where
  /-- The existing full geometry of the exact Chebyshev boundary. -/
  geometry : ChebyshevGeometry.Geometry s
  /-- No auxiliary interpolation point is counted as a boundary vertex. -/
  vertex_set : Set.range geometry.vertex = SamplingData.vertices s
  /-- Every intrinsic open edge occurs, with no extra edge. -/
  edge_set : Set.range (edgeSet geometry) = SamplingData.openEdges s
  /-- The label is that of the actual active source component. -/
  component_edge : ∀ e,
    SamplingData.IsComponentEdge s (component geometry e) (edgeSet geometry e)
  /-- The two incident branches at a corner belong to distinct source components. -/
  incident_distinct : ∀ k, component geometry (previous k) ≠ component geometry k

/-- The source construction inputs, §2.2: `s≥2`, a genuine cyclic source labeling and
arbitrary positive nominal forward ratios. This contains no freely chosen polynomials. -/
structure Data (s : ℕ) where
  /-- The standing source hypothesis. -/
  two_le : 2 ≤ s
  /-- Exact source geometry and its labels. -/
  labeling : Labeling s
  /-- The prescribed ratios in cyclic corner order. -/
  ratio : Edge s → ℝ
  /-- Positivity of all nominal ratios, with no nonresonance assumption. -/
  ratio_pos : ∀ k, 0 < ratio k

/-- The full source corner-grid heights `c₀,c₁,…,c₂ₛ`, §2.2, line 199. -/
def rowHeight (s : ℕ) (j : Fin (2 * s + 1)) : ℝ :=
  if h : j.val = 0 then ChebyshevData.bottomLevel
  else ChebyshevData.level s ⟨j.val - 1, by omega⟩

/-- Restrict an actual bivariate source polynomial to a horizontal line, §§2.2–2.3.
Coordinate zero remains the univariate indeterminate and coordinate one is the height. -/
def atHeight (F : MvPolynomial (Fin 2) ℝ) (y : ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun i ↦ if i = 0 then Polynomial.X else Polynomial.C y) F

/-- All distinct real abscissas of a horizontal polynomial slice, §§2.2–2.3.
The source slices used below are nonzero for `s≥2`; their root counts are geometry
obligations. `Polynomial.roots` provides the finite data without an existence placeholder. -/
def rowRoots (F : MvPolynomial (Fin 2) ℝ) (y : ℝ) : Finset ℝ := by
  classical
  exact (atHeight F y).roots.toFinset

/-- The complete source interpolation grid, §2.2, line 199. Upper rows are the A=B
rows. At the bottom, the union retains all four A=C and B=C nodes, including the two
auxiliary nodes outside the boundary. It is not restricted to the vertex set. -/
def interpolationRows (s : ℕ) (j : Fin (2 * s + 1)) : Finset ℝ := by
  classical
  exact if j.val = 0 then
    rowRoots (SamplingData.APolynomial s) ChebyshevData.bottomLevel ∪
      rowRoots (SamplingData.BPolynomial s) ChebyshevData.bottomLevel
  else rowRoots (SamplingData.APolynomial s) (rowHeight s j)

/-- Only the last forward ratio changes, exactly as in source §2.2, line 213.
The expression is total; positivity is required only on `|τ| < ratio(last)/2`. -/
def perturbedRatio {s : ℕ} (d : Data s) (τ : ℝ) (k : Edge s) : ℝ :=
  d.ratio k + if k = last s then τ else 0

/-- The source parameter radius preserving all nodal positive values, §2.2, line 213. -/
def ratioRadius {s : ℕ} (d : Data s) : ℝ := d.ratio (last s) / 2

/-- The positive weight table of source §2.2, lines 211–213.
At corner `k`, the incoming component receives `ν_k(τ)` and the other two receive 1.
Indeed with `u=F_out,v=F_in`, the diagonal entries are `-dD*w_in,dD*w_out`,
where the positive boundary direction makes `dD>0`. The forward ratio is therefore
`w_in/w_out`. The finite correction sum uses vertex injectivity, so at most one
summand is nonzero. All values at the unused A=C nodes are exactly 1. -/
def nodalValue {s : ℕ} (d : Data s) (F : Component) (τ : ℝ)
    (j : Fin (2 * s + 1)) (x : ℝ) : ℝ := by
  classical
  exact 1 + ∑ k : Edge s,
    if d.labeling.geometry.vertex k = (x, rowHeight s j) ∧
        component d.labeling.geometry (previous k) = F
    then perturbedRatio d τ k - 1 else 0

/-- The three squared Lagrange weights of source §2.2, lines 199–203.
This calls the existing `positiveInterpolant` on the complete source grid. -/
def weight {s : ℕ} (d : Data s) (F : Component) (τ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  positiveInterpolant (rowHeight s) (interpolationRows s) (nodalValue d F τ)

/-- Ordinary tensor Lagrange interpolation of an entire edge sample indicator, source
§2.3, line 227. For source A/B grids, every listed row point is a component sample;
membership in `edgeSamples` includes both points when an edge has two samples.
Neither basis is squared, preserving the source degrees `3s-2` and `3s-1`. -/
def samplerOnRows {n : ℕ} (s : ℕ) (heights : Fin n → ℝ)
    (rows : Fin n → Finset ℝ) (E : Set (ℝ × ℝ)) : MvPolynomial (Fin 2) ℝ := by
  classical
  exact ∑ j : Fin n,
    (Lagrange.basis Finset.univ heights j).eval₂ MvPolynomial.C (MvPolynomial.X 1) *
      (Lagrange.interpolate (rows j) id
        (fun x ↦ if (x, heights j) ∈ SamplingData.edgeSamples s E then 1 else 0)).eval₂
          MvPolynomial.C (MvPolynomial.X 0)

/-- The exact source A/B sampler polynomials and `P_C=1`, §2.3, lines 219–232.
The row heights and curve polynomials are the existing `SamplingData` objects. -/
def sampler {s : ℕ} (d : Data s) (e : Edge s) : MvPolynomial (Fin 2) ℝ :=
  match component d.labeling.geometry e with
  | .A => samplerOnRows s (SamplingData.d s)
      (fun j ↦ rowRoots (SamplingData.APolynomial s) (SamplingData.d s j))
      (edgeSet d.labeling.geometry e)
  | .B => samplerOnRows s (SamplingData.e s)
      (fun j ↦ rowRoots (SamplingData.BPolynomial s) (SamplingData.e s j))
      (edgeSet d.labeling.geometry e)
  | .C => 1

/-- The existing perturbation constructor's input, now fixed to exactly the source
polynomials, sampler levels, component labels and full sample indicators, §2.3. -/
def perturbationData {s : ℕ} (d : Data s) : PerturbationFamily.Data (Edge s) where
  A := SamplingData.APolynomial s
  B := SamplingData.BPolynomial s
  C := SamplingData.CPolynomial
  heightProductA := SamplingData.heightProductA s
  heightProductB := SamplingData.heightProductB s
  component := component d.labeling.geometry
  P := sampler d

/-- The polynomial tangent `J∇F=(-∂yF,∂xF)`, source §2.2, line 205.
The partial derivatives reuse the existing polynomial gradient. -/
def rotatedGradient (F : MvPolynomial (Fin 2) ℝ) : PolynomialVectorField :=
  fun i ↦ if i = 0 then -PerturbationFamily.gradient F 1
    else PerturbationFamily.gradient F 0

/-- The unperturbed source field `X₀(τ)=w_A BC J∇A+w_B AC J∇B+w_C AB J∇C`,
§2.2, lines 205–213. All three weights are the specified squared interpolants. -/
def unperturbedField {s : ℕ} (d : Data s) (τ : ℝ) : PolynomialVectorField :=
  let p := perturbationData d
  fun i ↦
    weight d .A τ * PerturbationFamily.complementProduct p .A * rotatedGradient p.A i +
    weight d .B τ * PerturbationFamily.complementProduct p .B * rotatedGradient p.B i +
    weight d .C τ * PerturbationFamily.complementProduct p .C * rotatedGradient p.C i

/-- The explicit source polynomial family `X(T,q,τ)`, §2.3, lines 234–237.
The single cyclic edge index is shared by perturbation directions and q coordinates. -/
def polynomialField {s : ℕ} (d : Data s) (T : ℝ) (q : Edge s → ℝ) (τ : ℝ) :
    PolynomialVectorField :=
  PerturbationFamily.field (perturbationData d) (unperturbedField d τ) T q

/-- Planar evaluation of the actual source polynomial family, §2.3, lines 234–237.
This is exactly the frozen target evaluation, in coordinates `0=x,1=y`. -/
def field {s : ℕ} (d : Data s) (T : ℝ) (q : Edge s → ℝ) (τ : ℝ) : Plane → Plane :=
  Hilbert16Target.fieldValue (polynomialField d T q τ)

/-- The source parameter space `(q,τ)` used by the gap map, §§2.3–2.5. -/
abbrev Parameters (s : ℕ) := (Edge s → ℝ) × ℝ

/-- The evaluated source family with the combined parameter used by local section
and gap constructions, §§2.3–2.5. It uses the same edge coordinates as `polynomialField`. -/
def parameterField {s : ℕ} (d : Data s) (T : ℝ) (p : Parameters s) : Plane → Plane :=
  field d T p.1 p.2

end Hilbert16.HostSourceFamily
