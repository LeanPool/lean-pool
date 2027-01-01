/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.SetTheory.ZFC.PSet

/-!
# The abstract interface

We do not develop the theory of regular strongly local Dirichlet forms. Instead we record,
as fields of a structure, exactly the properties of the energy density `Γ` and of the local
form domain `𝓕_loc` that the paper uses. Each field is a statement proved in the paper or
taken from the literature; the reference is given in its docstring.

Notation: `Floc U f` means `f ∈ 𝓕_loc(U)`; `Γ f` is a version of the energy density of `f`,
which is meaningful (almost everywhere) on any open `U` with `Floc U f`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

/-- The energy-density interface for a metric measure space `(X, d, μ)`, where `d` is the
intrinsic distance of a regular strongly local Dirichlet form with energy-dominant `μ`. -/
structure EnergyStructure (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  /-- The reference measure. -/
  μ : Measure X
  /-- `μ` has full support (paper, Section 1.2). -/
  isOpenPosMeasure : μ.IsOpenPosMeasure
  /-- `Floc U f` : the function `f` belongs to the local form domain `𝓕_loc(U)`. -/
  Floc : Set X → (X → ℝ) → Prop
  /-- A version of the energy density `Γ(f) = dΓ(f)/dμ`. Convention (needed only to see that
  the fields below are satisfiable): for an arbitrary `f`, let `U_f` be the largest open set with
  `f ∈ 𝓕_loc(U_f)` (it exists by `Floc_sUnion`); `Γ f` is a Borel version of the energy density
  of `f` on `U_f`, extended by `0`, the version being chosen once for each class of functions
  modulo `μ`-null sets and additive constants. -/
  Γ : (X → ℝ) → X → ℝ
  /-- Energy densities are nonnegative (we use a nonnegative version). -/
  Γ_nonneg : ∀ f x, 0 ≤ Γ f x
  /-- Locality of the local form domain: membership can be checked on an open cover. -/
  Floc_sUnion {S : Set (Set X)} {f : X → ℝ} :
    (∀ U ∈ S, IsOpen U) → (∀ U ∈ S, Floc U f) → Floc (⋃₀ S) f
  /-- Paper, Lemma `Lipschitz-calculus`(a) (intrinsic Rademacher theorem, [DSS21, Thm 1.1(a)]):
  a `k`-Lipschitz function on an open set `U` lies in `𝓕_loc(U)` and `Γ(f) ≤ k²` a.e. on `U`. -/
  lipschitz {U : Set X} {f : X → ℝ} {k : NNReal} :
    IsOpen U → LipschitzOnWith k f U → Floc U f ∧ ∀ᵐ x ∂μ.restrict U, Γ f x ≤ (k : ℝ) ^ 2
  /-- Paper, Lemma `Lipschitz-calculus`(c): if `f ∈ C(U) ∩ 𝓕_loc(U)` and `Γ(f) ≤ q` a.e. on `U`
  with `q` continuous, then for every `x ∈ U` and `k > √(q x)`, `f` is `k`-Lipschitz on a
  neighbourhood of `x`. -/
  slope {U : Set X} {f q : X → ℝ} {x : X} {k : NNReal} :
    IsOpen U → ContinuousOn f U → Floc U f → ContinuousOn q U →
    (∀ᵐ y ∂μ.restrict U, Γ f y ≤ q y) → x ∈ U → Real.sqrt (q x) < k →
    ∃ V ∈ 𝓝 x, LipschitzOnWith k f V
  -- Γ-calculus on `𝓕_loc` ([FOT, §3.2]), stated so that it holds in a genuine strongly local
  -- regular Dirichlet space with the convention on `Γ` above.
  /-- `𝓕_loc(U) ⊆ 𝓕_loc(V)` for `V ⊆ U` (definition of `𝓕_loc`). -/
  Floc_mono : ∀ {U V : Set X} {f : X → ℝ}, V ⊆ U → Floc U f → Floc V f
  /-- `𝓕_loc(U)` is a linear space. -/
  tk_lin : ∀ {U : Set X} {f g : X → ℝ} (a b : ℝ), Floc U f → Floc U g →
    Floc U (fun z => a * f z + b * g z)
  /-- Γ-calculus [FOT, §3.2]: `√Γ` is subadditive on `𝓕_loc(U)`. -/
  tk_add_le : ∀ {U : Set X} {f g : X → ℝ}, IsOpen U → Floc U f → Floc U g →
    ∀ᵐ z ∂μ.restrict U, Real.sqrt (Γ (fun z => f z + g z) z) ≤ Real.sqrt (Γ f z) + Real.sqrt (Γ g z)
  /-- Γ-calculus [FOT, §3.2]: `𝓕_loc(X)` is stable under scalars and `Γ(af) = a²Γ(f)`. -/
  tk_smul : ∀ (f : X → ℝ) (a : ℝ), Floc univ f →
    Floc univ (fun z => a * f z) ∧ ∀ᵐ z ∂μ, Γ (fun z => a * f z) z = a ^ 2 * Γ f z
  /-- Strong locality: `Γ(f + a) = Γ(f)` for constants `a` [FOT, §3.2]. -/
  Γ_add_const : ∀ (f : X → ℝ) (a : ℝ), Γ (fun z => f z + a) = Γ f
  /-- Strong locality of `Γ`. -/
  Γ_local : ∀ f g : X → ℝ, ∀ U : Set X, IsOpen U → (∀ x ∈ U, f x = g x) →
    ∀ᵐ x ∂μ.restrict U, Γ f x = Γ g x
  /-- `Γ` depends only on the a.e. class (strong locality [FOT, §3.2]). -/
  Γ_congr : ∀ f f' : X → ℝ, f =ᵐ[μ] f' → Γ f =ᵐ[μ] Γ f'
  /-- Truncation rule [FOT, Cor. 3.2.1 and Thm. 3.2.2]: `|f - a| ∈ 𝓕_loc` and
  `Γ(|f - a|) ≤ Γ(f)` for `f ∈ 𝓕_loc`. -/
  wc_abs : ∀ (f : X → ℝ) (a : ℝ), Floc univ f →
    Floc univ (fun z => |f z - a|) ∧ ∀ᵐ z ∂μ, Γ (fun z => |f z - a|) z ≤ Γ f z
  /-- Product rule [FOT, Thm. 3.2.2, Lemma 3.2.5]: `𝓕_loc ∩ L^∞` is an algebra and
  `√Γ(uv) ≤ |u| √Γ(v) + |v| √Γ(u)`. -/
  wc_mul : ∀ u v : X → ℝ, Floc univ u → Floc univ v → (∃ M, ∀ z, |u z| ≤ M) →
    (∃ M, ∀ z, |v z| ≤ M) → Floc univ (fun z => u z * v z) ∧ ∀ᵐ z ∂μ,
      Real.sqrt (Γ (fun z => u z * v z) z) ≤ |u z| * Real.sqrt (Γ v z) + |v z| * Real.sqrt (Γ u z)
  /-- Chain rule [FOT, Thm. 3.2.2] for continuous `u ∈ 𝓕_loc` with values in an open interval
  `I` on which `Φ` is `C¹`: `Γ(Φ ∘ u) ≤ Φ'(u)² Γ(u)`. -/
  wc_chain : ∀ (Φ Φ' : ℝ → ℝ) (I : Set ℝ) (u : X → ℝ), IsOpen I → (∀ z, u z ∈ I) →
    (∀ r ∈ I, HasDerivAt Φ (Φ' r) r) → ContinuousOn Φ' I → Continuous u → Floc univ u →
    Floc univ (fun z => Φ (u z)) ∧ ∀ᵐ z ∂μ, Γ (fun z => Φ (u z)) z ≤ Φ' (u z) ^ 2 * Γ u z

/-- Geodesic spaces, in the weak form used in the paper: any two points are joined by a
curve `γ` with `γ 0 = x`, `γ 1 = y` and `d(γ a, γ b) ≤ d(x,y) |a - b|`.
Under Assumption 1.1(b) the intrinsic distance is a complete locally compact length metric
(Stollmann 2010), hence geodesic by the Hopf–Rinow–Cohn-Vossen theorem [BBI01, §2.5]. -/
class GeodesicSpace (X : Type*) [MetricSpace X] : Prop where
  exists_curve : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ a b : ℝ, dist (γ a) (γ b) ≤ dist x y * |a - b|

/-- A continuous function which is a.e. nonnegative for a measure of full support is
nonnegative everywhere. -/
theorem nonneg_of_ae_nonneg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {g : X → ℝ} (hg : Continuous g)
    (h : ∀ᵐ x ∂μ, 0 ≤ g x) (x : X) : 0 ≤ g x := by
  by_contra hx
  have hU : IsOpen {y | g y < 0} := isOpen_lt hg continuous_const
  have hpos : 0 < μ {y | g y < 0} := hU.measure_pos μ ⟨x, not_le.mp hx⟩
  have hzero : μ {y | ¬ 0 ≤ g y} = 0 := ae_iff.mp h
  simp only [not_le] at hzero
  exact (ne_of_gt hpos) hzero

end LiYau
