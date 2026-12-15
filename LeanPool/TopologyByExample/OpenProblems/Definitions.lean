/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.CategoryTheory.Category.Init
public import LeanPool.TopologyByExample.Axioms.SetTheoryFoundation
public import LeanPool.TopologyByExample.Axioms.Diamond
public import LeanPool.TopologyByExample.Axioms.BinarySouslinTree
public import LeanPool.TopologyByExample.Axioms.ClubGuessingStar
public import LeanPool.TopologyByExample.Axioms.TowerNumber
public import LeanPool.TopologyByExample.Theorems.SelectionCovers
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Definitions for Open Problems in Topology

This module supplies clean, pure-topology definitions extending Mathlib and `TopologyByExample`
so that open problems across general topology, set-theoretic topology, compacta, `βℕ`, selection
principles, `C_p`-theory, topological groups, continuum theory, and classical dimension theory
can be stated faithfully with explicit standing separation conventions.

All definitions are purely definitional (`def` / `abbrev` / `structure`) and introduce no axioms
and no `sorry`.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function
open TopologyByExample.CardinalCharacteristics TopologyByExample.SetTheory
open TopologyByExample.SelectionPrinciples
open scoped Cardinal

namespace TopologyByExample.OpenProblems

universe u v

/-! ### 1. Covering, Separation, and Generalized Metric Properties -/

/-- A topological space `X` is a *D-space* (van Douwen) if for every neighborhood assignment
`N : X → Set X` (with `x ∈ N x` and `IsOpen (N x)`), there exists a closed discrete subset
`D : Set X` such that `⋃ d ∈ D, N d = univ`. -/
def IsDSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, x ∈ N x ∧ IsOpen (N x)) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ ⋃ d ∈ D, N d = univ

/-- A topological space `X` is *linearly Lindelöf* if every open cover of `X` that is linearly
ordered by set inclusion has a countable subcover. -/
def LinearlyLindelofSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    (∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ⊆ V ∨ V ⊆ U) →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ ⋃₀ 𝒱 = univ

/-- A topological space `X` is a *Dowker space* if it is normal and `T₁`, yet fails to be
countably paracompact (equivalently, `X × I` is not normal). -/
def IsDowkerSpace (X : Type u) [TopologicalSpace X] : Prop :=
  NormalSpace X ∧ T1Space X ∧ ¬ CountablyParacompactSpace X

/-- A family `ℱ` of subsets of `X` is *discrete* if every point has a neighborhood meeting at
most one member of `ℱ`. -/
def IsDiscreteFamily {X : Type u} [TopologicalSpace X] {ι : Type v} (F : ι → Set X) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ i j, (U ∩ F i).Nonempty → (U ∩ F j).Nonempty → i = j

/-- A family `F : ι → Set X` is *closure-preserving* if for every `J : Set ι`,
`closure (⋃ i ∈ J, F i) = ⋃ i ∈ J, closure (F i)`. -/
def IsClosurePreserving {X : Type u} [TopologicalSpace X] {ι : Type v} (F : ι → Set X) : Prop :=
  ∀ J : Set ι, closure (⋃ i ∈ J, F i) = ⋃ i ∈ J, closure (F i)

/-- A family `F : ι → Set X` is *locally countable* if every point has an open neighborhood
meeting only countably many members of `F`. -/
def IsLocallyCountable {X : Type u} [TopologicalSpace X] {ι : Type v} (F : ι → Set X) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ {i : ι | (U ∩ F i).Nonempty}.Countable

/-- A family `F : ι → Set X` is *point-countable* if every point belongs to only countably many
members of `F`. -/
def IsPointCountable {X : Type u} {ι : Type v} (F : ι → Set X) : Prop :=
  ∀ x : X, {i : ι | x ∈ F i}.Countable

/-- A topological space `X` is *collectionwise Hausdorff* if every closed discrete subset can be
separated by pairwise disjoint open sets. -/
def IsCollectionwiseHausdorff (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsClosed D → IsDiscrete D →
    ∃ U : D → Set X, (∀ x : D, IsOpen (U x) ∧ (x : X) ∈ U x) ∧
      Pairwise (fun x y => Disjoint (U x) (U y))

/-- A topological space `X` is *collectionwise normal* if every discrete family of closed subsets
can be separated by pairwise disjoint open sets. -/
def IsCollectionwiseNormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type u) (F : ι → Set X), (∀ i, IsClosed (F i)) → IsDiscreteFamily F →
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ F i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j))

/-- A topological space `X` is *monotonically normal* (Heath–Lutzer–Zenor) if it is `T₁` and
admits an operator `H` assigning to each pair `(x, U)` with `x ∈ U` open an open set `H x U`
containing `x` such that `H x U ∩ H y V ≠ ∅` implies `x ∈ V ∨ y ∈ U`. -/
def IsMonotonicallyNormal (X : Type u) [TopologicalSpace X] : Prop :=
  T1Space X ∧ ∃ H : X → Set X → Set X,
    (∀ x U, IsOpen U → x ∈ U → IsOpen (H x U) ∧ x ∈ H x U) ∧
    (∀ x y U V, IsOpen U → x ∈ U → IsOpen V → y ∈ V →
      (H x U ∩ H y V).Nonempty → x ∈ V ∨ y ∈ U)

/-- A topological space `X` is *screenable* if every open cover has a `σ`-disjoint open
refinement. -/
def IsScreenable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 : ℕ → Set (Set X),
      (∀ n, (∀ V ∈ 𝒱 n, IsOpen V ∧ ∃ U ∈ 𝒰, V ⊆ U) ∧ (𝒱 n).PairwiseDisjoint id) ∧
      ⋃ n, ⋃₀ 𝒱 n = univ

/-- A topological space `X` is *subparacompact* if every open cover has a `σ`-discrete closed
refinement. -/
def IsSubparacompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ (ι : ℕ → Type u) (F : ∀ n, ι n → Set X),
      (∀ n, IsDiscreteFamily (F n) ∧ ∀ i, IsClosed (F n i) ∧ ∃ U ∈ 𝒰, F n i ⊆ U) ∧
      ⋃ n, ⋃ i, F n i = univ

/-- A topological space `X` is *meta-Lindelöf* if every open cover has a point-countable open
refinement. -/
def IsMetaLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ (ι : Type u) (V : ι → Set X),
      IsPointCountable V ∧ (∀ i, IsOpen (V i) ∧ ∃ U ∈ 𝒰, V i ⊆ U) ∧ ⋃ i, V i = univ

/-- A topological space `X` is *para-Lindelöf* if every open cover has a locally countable open
refinement. -/
def IsParaLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ (ι : Type u) (V : ι → Set X),
      IsLocallyCountable V ∧ (∀ i, IsOpen (V i) ∧ ∃ U ∈ 𝒰, V i ⊆ U) ∧ ⋃ i, V i = univ

/-- The star of a point `x` with respect to a family `𝒰` of subsets of `X`. -/
def starPoint {X : Type u} (x : X) (𝒰 : Set (Set X)) : Set X :=
  ⋃₀ {U ∈ 𝒰 | x ∈ U}

/-- The star of a set `A` with respect to a family `𝒰` of subsets of `X`. -/
def starSet {X : Type u} (A : Set X) (𝒰 : Set (Set X)) : Set X :=
  ⋃₀ {U ∈ 𝒰 | (A ∩ U).Nonempty}

/-- A topological space `X` is a *Moore space* if it is regular, `T₁`, and developable (admits
a sequence of open covers whose point-stars form a neighborhood base at every point). -/
def IsMooreSpace (X : Type u) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ T1Space X ∧
    ∃ 𝒢 : ℕ → Set (Set X),
      (∀ n, (∀ U ∈ 𝒢 n, IsOpen U) ∧ ⋃₀ 𝒢 n = univ) ∧
      (∀ x U, IsOpen U → x ∈ U → ∃ n, starPoint x (𝒢 n) ⊆ U)

/-- A topological space `X` is *stratifiable* (an `M₃`-space, Ceder–Borges) if it is `T₁` and
assigns to every open set `U` and `n : ℕ` an open set `G n U` such that `closure (G n U) ⊆ U`,
`⋃ n, G n U = U`, and `U ⊆ V → G n U ⊆ G n V`. -/
def IsStratifiableSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T1Space X ∧ ∃ G : ℕ → Set X → Set X,
    (∀ n U, IsOpen U → IsOpen (G n U) ∧ closure (G n U) ⊆ U) ∧
    (∀ U, IsOpen U → ⋃ n, G n U = U) ∧
    (∀ n U V, IsOpen U → IsOpen V → U ⊆ V → G n U ⊆ G n V)

/-- A topological space `X` is an *M₁-space* (Ceder) if it is regular, `T₁`, and admits a
`σ`-closure-preserving topological basis. -/
def IsM1Space (X : Type u) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ T1Space X ∧
    ∃ (ι : ℕ → Type u) (B : ∀ n, ι n → Set X),
      (∀ n, IsClosurePreserving (B n)) ∧
      IsTopologicalBasis (⋃ n, range (B n))

/-- A topological space `X` has a *point-countable base* if it admits a topological basis
`B` such that every point belongs to only countably many members of `B`. -/
def HasPointCountableBase (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ B : Set (Set X), IsTopologicalBasis B ∧ ∀ x : X, {U ∈ B | x ∈ U}.Countable

/-- A topological space `X` has a *`σ`-disjoint base* if it admits a topological basis that is
a countable union of pairwise disjoint families. -/
def HasSigmaDisjointBase (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ B : ℕ → Set (Set X), (∀ n, (B n).PairwiseDisjoint id) ∧ IsTopologicalBasis (⋃ n, B n)

/-- A family `𝒩` of subsets of `X` is a *network* if every open set is a union of members of
`𝒩`. -/
def IsNetwork {X : Type u} [TopologicalSpace X] (𝒩 : Set (Set X)) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U

/-- A topological space `X` is *cosmic* if it is regular, `T₁`, and has a countable network. -/
def IsCosmicSpace (X : Type u) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ T1Space X ∧ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsNetwork 𝒩

/-- A topological space `X` is a *`k`-space* (compactly generated) if a subset is closed
whenever its intersection with every compact subset is closed in that compact subset. -/
def IsKSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, (∀ K : Set X, IsCompact K → IsClosed ((Subtype.val : K → X) ⁻¹' F)) → IsClosed F

/-- A topological space `X` is *star-compact* (`1`-starcompact, Reed / van Douwen–Reed–Roscoe–Tree)
if for every open cover `𝒰` there is a finite subfamily `𝒱 ⊆ 𝒰` with `starSet (⋃₀ 𝒱) 𝒰 = univ`. -/
def StarCompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ starSet (⋃₀ 𝒱) 𝒰 = univ

/-- A topological space `X` is *star-Lindelöf* if for every open cover `𝒰` there is a countable
subset `C ⊆ X` with `starSet C 𝒰 = univ`. -/
def StarLindelofSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ C : Set X, C.Countable ∧ starSet C 𝒰 = univ

/-- A topological space `X` is *1½-star-Lindelöf* (Bonanzinga–Matveev) if for every open cover
`𝒰` there is a countable subfamily `𝒱 ⊆ 𝒰` such that `starSet (⋃₀ 𝒱) 𝒰 = univ`. -/
def OneHalfStarLindelofSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ starSet (⋃₀ 𝒱) 𝒰 = univ

/-- A topological space `X` is *resolvable* (Hewitt) if it has two disjoint dense subsets. -/
def IsResolvableSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ A B : Set X, Dense A ∧ Dense B ∧ Disjoint A B

/-- A topological space `X` is *`κ`-resolvable* if it admits `κ` pairwise disjoint dense
subsets. -/
def IsKappaResolvable (X : Type u) [TopologicalSpace X] (κ : Type v) : Prop :=
  ∃ D : κ → Set X, (∀ i, Dense (D i)) ∧ Pairwise (fun i j => Disjoint (D i) (D j))

/-- A topological space `X` is *sober* if every nonempty irreducible closed subset is the closure
of a unique point. -/
def IsSoberSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsClosed F → IsIrreducible F → ∃! x : X, closure ({x} : Set X) = F

/-- A subset `K` of `X` is *saturated* if it equals the intersection of all open sets containing
it. -/
def IsSaturatedSet {X : Type u} [TopologicalSpace X] (K : Set X) : Prop :=
  K = ⋂₀ {U : Set X | IsOpen U ∧ K ⊆ U}

/-- A topological space `X` is *well-filtered* if whenever a downward-directed family of compact
saturated sets has intersection inside an open set `U`, some member already lies inside `U`. -/
def IsWellFilteredSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (ℱ : Set (Set X)) (U : Set X), ℱ.Nonempty → IsOpen U →
    (∀ K ∈ ℱ, IsCompact K ∧ IsSaturatedSet K) →
    (∀ K₁ ∈ ℱ, ∀ K₂ ∈ ℱ, ∃ K₃ ∈ ℱ, K₃ ⊆ K₁ ∩ K₂) →
    ⋂₀ ℱ ⊆ U → ∃ K ∈ ℱ, K ⊆ U

/-- A topological space `X` is *cleavable* (splittable, Arhangel'skii) over a space `Y` if for
every subset `A ⊆ X` there is a continuous map `f : X → Y` with `f ⁻¹' (f '' A) = A`. -/
def IsCleavableOver (X : Type u) [TopologicalSpace X] (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ A : Set X, ∃ f : X → Y, Continuous f ∧ f ⁻¹' (f '' A) = A

/-- A topological space `X` is a *generalized ordered (GO) space* if it is Hausdorff and admits
a linear order whose order-convex open sets form a topological basis. -/
def IsGOSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ∃ (_ : LinearOrder X),
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ ∀ U ∈ B, OrdConnected U

/-- A topological space `X` is *weakly orderable* if there exists a linear order `o` on `X`
whose open rays `{y | y < a}` and `{y | a < y}` are open in `X` (equivalently, the order
topology of `o` is coarser than the given topology). -/
def IsWeaklyOrderable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ o : LinearOrder X, ∀ a : X,
    IsOpen {y : X | o.lt y a} ∧ IsOpen {y : X | o.lt a y}

/-- A topological space `X` admits a *continuous weak selection* (van Mill–Wattel) if there is
a continuous function `f : X × X → X` with `f (x, y) = f (y, x)` and `f (x, y) ∈ {x, y}` for
all `x, y`. -/
def HasWeakSelection (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ f : X × X → X, Continuous f ∧
    (∀ x y, f (x, y) = f (y, x)) ∧ (∀ x y, f (x, y) = x ∨ f (x, y) = y)

/-- A subspace `A ⊆ X` is *`C`-embedded* in `X` if every continuous real-valued function on `A`
extends to a continuous real-valued function on `X`. -/
def IsCEmbedded {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ f : C(A, ℝ), ∃ g : C(X, ℝ), ∀ a : A, g a = f a

/-- A subspace `A ⊆ X` is *`C*`-embedded* in `X` if every bounded continuous real-valued
function on `A` extends to a continuous real-valued function on `X`. -/
def IsCStarEmbedded {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ f : C(A, ℝ), (∃ M : ℝ, ∀ a : A, |f a| ≤ M) → ∃ g : C(X, ℝ), ∀ a : A, g a = f a

/-! ### 2. Convergence, Compacta, and Homogeneity -/

/-- A topological space `X` is *homogeneous* if for all `x, y : X` there exists a
self-homeomorphism sending `x` to `y`. -/
def IsHomogeneousSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x y : X, ∃ h : X ≃ₜ X, h x = y

/-- A topological space `X` is *countably dense homogeneous (CDH)* if it is separable and for
any two countable dense subsets `D₁, D₂` there is a self-homeomorphism mapping `D₁` onto `D₂`. -/
def IsCountablyDenseHomogeneous (X : Type u) [TopologicalSpace X] : Prop :=
  SeparableSpace X ∧ ∀ D₁ D₂ : Set X, D₁.Countable → Dense D₁ → D₂.Countable → Dense D₂ →
    ∃ h : X ≃ₜ X, h '' D₁ = D₂

/-- A topological space `X` is an *Efimov space* if it is an infinite compact Hausdorff space
containing neither a nontrivial convergent sequence nor an embedded copy of `βℕ`. -/
def IsEfimovSpace (X : Type u) [TopologicalSpace X] : Prop :=
  Infinite X ∧ CompactSpace X ∧ T2Space X ∧
    ¬ HasNontrivialConvergentSequence X ∧ ¬ ContainsBetaNat X

/-- A topological space `X` has a *small diagonal* (Hušek) if every uncountable subset of
`(X × X) \ Δ` contains an uncountable subset whose closure is disjoint from the diagonal `Δ`. -/
def HasSmallDiagonal (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ S : Set (X × X), ¬ S.Countable → (∀ p ∈ S, p.1 ≠ p.2) →
    ∃ T ⊆ S, ¬ T.Countable ∧ ∀ p ∈ closure T, p.1 ≠ p.2

/-- A topological space `X` is *monolithic* (Arhangel'skii) if for every subset `A ⊆ X`, the
closure `closure A` has a network of cardinality at most `max ℵ₀ #A`. -/
def IsMonolithicSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ∃ 𝒩 : Set (Set (closure A)),
    IsNetwork 𝒩 ∧ #𝒩 ≤ max ℵ₀ #A

/-- A topological space `X` is *angelic* (Fremlin) if every relatively countably compact subset
`A` has compact closure and every point in `closure A` is the limit of a sequence in `A`. -/
def IsAngelicSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, (∀ s : ℕ → X, (∀ n, s n ∈ A) → ∃ x : X, MapClusterPt x atTop s) →
    IsCompact (closure A) ∧
      ∀ x ∈ closure A, ∃ s : ℕ → X, (∀ n, s n ∈ A) ∧ Tendsto s atTop (𝓝 x)

/-- A subset `A` of `X` is *radially closed* if it contains the limit of every convergent
well-ordered subset of `A`. -/
def IsRadiallyClosed {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (S : Set X) (_ : Nonempty S) (_ : LinearOrder S) (_ : WellFoundedLT S) (x : X),
    S ⊆ A → Tendsto (Subtype.val : S → X) atTop (𝓝 x) → x ∈ A

/-- A topological space `X` is *pseudoradial* if every radially closed subset is closed. -/
def IsPseudoradialSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsRadiallyClosed A → IsClosed A

/-- The one-step sequential closure of `A ⊆ X`. -/
def seqClosureStep {X : Type u} [TopologicalSpace X] (A : Set X) : Set X :=
  {x : X | ∃ s : ℕ → X, (∀ n, s n ∈ A) ∧ Tendsto s atTop (𝓝 x)}

/-- Finite `n`-step iterated sequential closure of `A ⊆ X`. -/
def seqClosureNat {X : Type u} [TopologicalSpace X] : ℕ → Set X → Set X
  | 0, A => A
  | n + 1, A => seqClosureStep (seqClosureNat n A)

/-- A space `X` has *sequential order at most `n : ℕ`* (Arhangel'skii–Franklin) if for every
subset `A`, the `n`-th sequential closure equals `closure A`. -/
def HasFiniteSequentialOrderLe (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ A : Set X, seqClosureNat n A = closure A

/-- A point `x : X` is a *weak P-point* if `x ∉ closure C` for every countable subset
`C ⊆ {x}ᶜ`. -/
def IsWeakPPoint {X : Type u} [TopologicalSpace X] (x : X) : Prop :=
  ∀ C : Set X, C.Countable → x ∉ C → x ∉ closure C

/-! ### 3. Cardinal Invariants of Topological Spaces and the Continuum -/

/-- The *weight* `w(X)` of a topological space: the minimum cardinality of a topological basis
(raw unfloored cardinal via `sInf`; likewise for the remaining cardinal invariants below). -/
noncomputable def topWeight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = κ}

/-- The *density* `d(X)` of a topological space: the minimum cardinality of a dense subset. -/
noncomputable def topDensity (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ D : Set X, Dense D ∧ #D = κ}

/-- The *cellularity* `c(X)` (Souslin number): the supremum of cardinalities of pairwise
disjoint families of nonempty open sets. -/
noncomputable def topCellularity (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | ∃ 𝒰 : Set (Set X),
    (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧ 𝒰.PairwiseDisjoint id ∧ #𝒰 = κ}

/-- The *character* `χ(x, X)` at a point `x : X`: minimum cardinality of a neighborhood base
at `x`. -/
noncomputable def topCharacterAt (X : Type u) [TopologicalSpace X] (x : X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ ℬ : Set (Set X),
    (∀ U ∈ ℬ, IsOpen U ∧ x ∈ U) ∧
    (∀ U, IsOpen U → x ∈ U → ∃ V ∈ ℬ, V ⊆ U) ∧ #ℬ = κ}

/-- The *character* `χ(X) = sup_{x ∈ X} χ(x, X)`. -/
noncomputable def topCharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ x : X, topCharacterAt X x

/-- The *pseudocharacter* `ψ(X)` (for `T₁` spaces): minimum `κ` such that every singleton is
an intersection of at most `κ` open sets. -/
noncomputable def topPseudocharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ x : X, sInf {κ : Cardinal.{u} | ∃ 𝒰 : Set (Set X),
    (∀ U ∈ 𝒰, IsOpen U) ∧ ⋂₀ 𝒰 = {x} ∧ #𝒰 = κ}

/-- The *tightness* `t(X)`: minimum `κ` such that `x ∈ closure A` implies `x ∈ closure B` for
some `B ⊆ A` with `#B ≤ κ`. -/
noncomputable def topTightness (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ (A : Set X) (x : X), x ∈ closure A →
    ∃ B ⊆ A, #B ≤ κ ∧ x ∈ closure B}

/-- The *spread* `s(X)`: supremum of cardinalities of discrete subspaces of `X`. -/
noncomputable def topSpread (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | ∃ D : Set X, IsDiscrete D ∧ #D = κ}

/-- The *extent* `e(X)`: supremum of cardinalities of closed discrete subspaces of `X`. -/
noncomputable def topExtent (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ #D = κ}

/-- The *Lindelöf degree* `L(X)`: minimum `κ` such that every open cover has a subcover of
cardinality at most `κ`. -/
noncomputable def topLindelofDegree (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = univ}

/-- The *netweight* `nw(X)`: minimum cardinality of a network for `X`. -/
noncomputable def topNetWeight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ 𝒩 : Set (Set X), IsNetwork 𝒩 ∧ #𝒩 = κ}

/-- The *`π`-weight* `πw(X)`: minimum cardinality of a `π`-base (family of nonempty open sets
such that every nonempty open set contains one). -/
noncomputable def topPiWeight (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ P : Set (Set X),
    (∀ U ∈ P, IsOpen U ∧ U.Nonempty) ∧
    (∀ V, IsOpen V → V.Nonempty → ∃ U ∈ P, U ⊆ V) ∧ #P = κ}

/-- The *`π`-character* `πχ(x, X)` at `x : X`: minimum cardinality of a local `π`-base at `x`. -/
noncomputable def topPiCharacterAt (X : Type u) [TopologicalSpace X] (x : X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ P : Set (Set X),
    (∀ U ∈ P, IsOpen U ∧ U.Nonempty) ∧
    (∀ V, IsOpen V → x ∈ V → ∃ U ∈ P, U ⊆ V) ∧ #P = κ}

/-- The *`π`-character* `πχ(X) = sup_{x ∈ X} πχ(x, X)`. -/
noncomputable def topPiCharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ x : X, topPiCharacterAt X x

/-- The *hereditary density* `hd(X) = sup_{Y ⊆ X} d(Y)`. -/
noncomputable def topHereditaryDensity (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ Y : Set X, topDensity Y

/-- The *hereditary Lindelöf degree* `hL(X) = sup_{Y ⊆ X} L(Y)`. -/
noncomputable def topHereditaryLindelof (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ Y : Set X, topLindelofDegree Y

/-- The number of open subsets `o(X)` of `X`. -/
noncomputable def openSetCount (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  #{U : Set X | IsOpen U}

/-- Eventual domination `f ≤* g` on `ℕ → ℕ`. -/
def EventuallyLeNat (f g : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, f n ≤ g n

/-- The *bounding number* `𝔟`: least cardinality of an unbounded family in `(ℕ → ℕ, ≤*)`. -/
noncomputable def boundingNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), #F = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ F, ¬ EventuallyLeNat f g}

/-- The *dominating number* `𝔡`: least cardinality of a dominating family in `(ℕ → ℕ, ≤*)`. -/
noncomputable def dominatingNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), #F = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ F, EventuallyLeNat g f}

/-- The *splitting number* `𝔰`: least cardinality of a splitting family of subsets of `ℕ`. -/
noncomputable def splittingNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ S : Set (Set ℕ), IsSplittingFamily S ∧ #S = κ}

/-- The *ultrafilter number* `𝔲`: least cardinality of a filter base generating a free
ultrafilter on `ℕ`. -/
noncomputable def ultrafilterNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ (U : Ultrafilter ℕ) (B : Set (Set ℕ)),
    IsFreeUltrafilter U ∧ #B = κ ∧ (∀ b ∈ B, b ∈ U) ∧ ∀ a ∈ U, ∃ b ∈ B, b ⊆ a}

/-- A family `ℐ ⊆ Set ℕ` is *independent* if every finite Boolean combination of distinct
members is infinite. -/
def IsIndependentFamily (ℐ : Set (Set ℕ)) : Prop :=
  ∀ (F G : Finset (Set ℕ)), (↑F : Set (Set ℕ)) ⊆ ℐ → (↑G : Set (Set ℕ)) ⊆ ℐ →
    Disjoint F G → ((⋂ a ∈ F, a) ∩ (⋂ b ∈ G, bᶜ)).Infinite

/-- The *independence number* `𝔦`: least cardinality of a maximal independent family on `ℕ`. -/
noncomputable def independenceNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ ℐ : Set (Set ℕ), ℐ.Infinite ∧ IsIndependentFamily ℐ ∧
    (∀ A : Set ℕ, A ∉ ℐ → ¬ IsIndependentFamily (insert A ℐ)) ∧ #ℐ = κ}

/-- `cov(ℳ)`: least cardinality of a family of meagre subsets of `ℝ` covering `ℝ`. -/
noncomputable def covMeagre : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ ℱ : Set (Set ℝ), (∀ M ∈ ℱ, IsMeagre M) ∧ ⋃₀ ℱ = univ ∧ #ℱ = κ}

/-- `non(ℳ)`: least cardinality of a non-meagre subset of `ℝ`. -/
noncomputable def nonMeagre : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ A : Set ℝ, ¬ IsMeagre A ∧ #A = κ}

/-! ### 4. Selection Principles, Special Sets of Reals, and MAD Families -/

/-- Scheepers's single-choice selection principle `S₁(𝒜, ℬ)`: for every sequence `(𝒰_n)` in `𝒜`,
there exist `U_n ∈ 𝒰_n` such that `{U_n | n : ℕ} ∈ ℬ`. -/
def SelectionS1 {X : Type u} (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ range U ∈ ℬ

/-- Scheepers's finite-choice selection principle `S_fin(𝒜, ℬ)`: for every sequence `(𝒰_n)` in
`𝒜`, there exist finite `ℱ_n ⊆ 𝒰_n` such that `⋃ n, ℱ_n ∈ ℬ`. -/
def SelectionSfin {X : Type u} (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ ℱ : ℕ → Set (Set X), (∀ n, (ℱ n).Finite ∧ ℱ n ⊆ 𝒰 n) ∧ (⋃ n, ℱ n) ∈ ℬ

/-- Scheepers's union-finite selection principle `U_fin(𝒜, ℬ)`: for every sequence `(𝒰_n)` in
`𝒜` without a finite subcover, there exist finite `ℱ_n ⊆ 𝒰_n` such that `{⋃₀ ℱ_n | n} ∈ ℬ`. -/
def SelectionUfin {X : Type u} (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜 ∧ NoFiniteSubcover (𝒰 n)) →
    ∃ ℱ : ℕ → Set (Set X), (∀ n, (ℱ n).Finite ∧ ℱ n ⊆ 𝒰 n) ∧ range (fun n => ⋃₀ ℱ n) ∈ ℬ

/-- A topological space `X` is *Menger* (`S_fin(𝒪, 𝒪)`). -/
def IsMengerSpace (X : Type u) [TopologicalSpace X] : Prop :=
  SelectionSfin (openCovers X) (openCovers X)

/-- A topological space `X` is *Rothberger* (`S₁(𝒪, 𝒪)`). -/
def IsRothbergerSpace (X : Type u) [TopologicalSpace X] : Prop :=
  SelectionS1 (openCovers X) (openCovers X)

/-- A topological space `X` is *Hurewicz* (`U_fin(𝒪, Γ)`). -/
def IsHurewiczSpace (X : Type u) [TopologicalSpace X] : Prop :=
  SelectionUfin (openCovers X) (gammaCovers X)

/-- A topological space `X` is a *`γ`-space* (Gerlits–Nagy, `S₁(Ω, Γ)`). -/
def IsGammaSpace (X : Type u) [TopologicalSpace X] : Prop :=
  SelectionS1 (omegaCovers X) (gammaCovers X)

/-- A subset `X ⊆ ℝ` has *strong measure zero* (Borel) if for every sequence of positive reals
`ε : ℕ → ℝ`, `X` can be covered by intervals of diameters `≤ ε n`. -/
def IsStrongMeasureZero (X : Set ℝ) : Prop :=
  ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
    ∃ c : ℕ → ℝ, X ⊆ ⋃ n, Metric.ball (c n) (ε n)

/-- A topological space `X` is a *Q-set* if it is uncountable, separable metrizable, and every
subset is a `G_δ` set. -/
def IsQSet (X : Type u) [TopologicalSpace X] : Prop :=
  ¬ Countable X ∧ SeparableSpace X ∧ MetrizableSpace X ∧ ∀ A : Set X, IsGδ A

/-- A MAD family `𝒜` on `ℕ` is *completely separable* (Erdős–Shelah) if every `X ⊆ ℕ` that is
not covered by finitely many members of `𝒜` (up to a finite set) contains some member of `𝒜`. -/
def IsCompletelySeparableMAD (𝒜 : Set (Set ℕ)) : Prop :=
  IsMADFamily 𝒜 ∧ ∀ X : Set ℕ,
    (∀ F : Finset (Set ℕ), (↑F : Set (Set ℕ)) ⊆ 𝒜 → (X \ ⋃ a ∈ F, a).Infinite) →
    ∃ a ∈ 𝒜, a ⊆ X

/-! ### 5. `βℕ`, Ultrafilters, and Stone–Čech Remainders -/

/-- The Stone–Čech remainder `ℕ* = βℕ \ ℕ`, realized as the subspace of free ultrafilters on
`ℕ` inside `Ultrafilter ℕ`. -/
abbrev BetaNatRemainder : Type :=
  {U : Ultrafilter ℕ // IsFreeUltrafilter U}

/-- The Stone–Čech remainder `κ*` of a discrete space `κ`: all non-principal ultrafilters on
`κ`. -/
abbrev BetaDiscreteRemainder (κ : Type u) : Type u :=
  {U : Ultrafilter κ // ∀ x : κ, U ≠ pure x}

/-- The *Rudin–Keisler preorder* `U ≤_RK V` on `Ultrafilter ℕ`: `U` is the pushforward of `V`
along some function `f : ℕ → ℕ`. -/
def IsRudinKeislerBelow (U V : Ultrafilter ℕ) : Prop :=
  ∃ f : ℕ → ℕ, V.map f = U

/-- A free ultrafilter `U` on `ℕ` is a *Q-point* if for every partition of `ℕ` into finite
sets there is a member of `U` meeting each piece in at most one point. -/
def IsQPointUltrafilter (U : Ultrafilter ℕ) : Prop :=
  IsFreeUltrafilter U ∧ ∀ f : ℕ → ℕ, (∀ k, (f ⁻¹' {k}).Finite) →
    ∃ A ∈ U, ∀ k, (A ∩ f ⁻¹' {k}).Subsingleton

/-- A free ultrafilter `U` on `ℕ` is *selective* (Ramsey) if it is both a P-point and a
Q-point. -/
def IsSelectiveUltrafilter (U : Ultrafilter ℕ) : Prop :=
  IsPPointUltrafilter U ∧ IsQPointUltrafilter U

/-- A free ultrafilter `U` on `ℕ` is *rapid* if for every `f : ℕ → ℕ` there is an infinite set
`A ∈ U` whose `n`-th element exceeds `f n`. -/
def IsRapidUltrafilter (U : Ultrafilter ℕ) : Prop :=
  IsFreeUltrafilter U ∧ ∀ f : ℕ → ℕ, ∃ A ∈ U, ∀ n : ℕ, {a ∈ A | a ≤ f n}.ncard ≤ n

/-- An autohomeomorphism `h : ℕ* ≃ₜ ℕ*` is *trivial* if it is induced by a bijection between
two cofinite subsets of `ℕ`. -/
def IsTrivialBetaNatAutohomeo (h : BetaNatRemainder ≃ₜ BetaNatRemainder) : Prop :=
  ∃ (A B : Set ℕ) (e : A ≃ B), Aᶜ.Finite ∧ Bᶜ.Finite ∧
    ∀ U : BetaNatRemainder, ∀ S : Set ℕ,
      S ∈ (h U).val ↔ (Subtype.val : A → ℕ) '' (e ⁻¹' ((Subtype.val : B → ℕ) ⁻¹' S)) ∈ U.val

/-- A point `p ∈ βX \ X` (represented as an element of `StoneCech X` outside `range pure`) is
a *remote point* of `X` if it does not lie in the closure of any nowhere dense subset of `X`. -/
def IsRemotePoint {X : Type u} [TopologicalSpace X] (p : StoneCech X) : Prop :=
  p ∉ range (stoneCechUnit : X → StoneCech X) ∧
    ∀ D : Set X, IsNowhereDense D → p ∉ closure (stoneCechUnit '' D)

/-! ### 6. `C_p`-Theory and Function Spaces -/

/-- The space `C_p(X)` of continuous real-valued functions on `X` equipped with the topology of
pointwise convergence (induced from `X → ℝ`). -/
def CpSpace (X : Type u) [TopologicalSpace X] : Type u :=
  {f : X → ℝ // Continuous f}

/-- Pointwise convergence topology on `C_p(X)`. -/
instance instTopologicalSpaceCpSpace (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (CpSpace X) :=
  instTopologicalSpaceSubtype

/-- Two spaces `X` and `Y` are *`t`-equivalent* if `C_p(X)` and `C_p(Y)` are homeomorphic. -/
def AreTEquivalent (X : Type u) [TopologicalSpace X] (Y : Type v) [TopologicalSpace Y] : Prop :=
  Nonempty (CpSpace X ≃ₜ CpSpace Y)

/-- Two spaces `X` and `Y` are *`l`-equivalent* if there is a linear homeomorphism between
`C_p(X)` and `C_p(Y)`. -/
def AreLEquivalent (X : Type u) [TopologicalSpace X] (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∃ h : CpSpace X ≃ₜ CpSpace Y,
    (∀ f g : CpSpace X, ∀ x : Y,
      (h ⟨fun t => f.val t + g.val t, f.property.add g.property⟩).val x =
      (h f).val x + (h g).val x) ∧
    (∀ (c : ℝ) (f : CpSpace X) (x : Y),
      (h ⟨fun t => c * f.val t,
        (continuous_const : Continuous fun _ : X => c).mul f.property⟩).val x =
      c * (h f).val x)

/-! ### 7. Topological Groups and Topological Algebra -/

/-- A topological group `G` is *precompact* (totally bounded) if for every open neighborhood `U`
of `1`, finitely many left translates of `U` cover `G`. -/
def IsPrecompactGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧
    ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∃ F : Finset G, ⋃ g ∈ F, (fun x => g * x) '' U = univ

/-- A topological group `G` is *`ω`-narrow* (Guran) if for every open neighborhood `U` of `1`,
countably many left translates of `U` cover `G`. -/
def IsOmegaNarrowGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧
    ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∃ C : Set G, C.Countable ∧ ⋃ g ∈ C, (fun x => g * x) '' U = univ

/-- A Hausdorff topological group `(G, τ)` is *minimal* (Stephenson) if it admits no strictly
coarser Hausdorff group topology. -/
def IsMinimalGroup (G : Type u) [Group G] [t : TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
    ∀ t' : TopologicalSpace G, t ≤ t' → @IsTopologicalGroup G t' _ → @T2Space G t' → t' = t

/-- A topological group `G` is a *SIN group* (small invariant neighborhoods) if every
neighborhood of `1` contains a conjugation-invariant open neighborhood of `1`. -/
def IsSinGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧
    ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V ⊆ U ∧ ∀ g x, x ∈ V → g * x * g⁻¹ ∈ V

/-- A topological group `G` is *FSIN* (functionally SIN / balanced) if every bounded
right-uniformly continuous real-valued function is left-uniformly continuous. -/
def IsBoundedFSINGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧
    ∀ f : G → ℝ, (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      (∀ ε > 0, ∃ U, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ x y, x * y⁻¹ ∈ U → |f x - f y| < ε) →
      (∀ ε > 0, ∃ V, IsOpen V ∧ (1 : G) ∈ V ∧ ∀ x y, x⁻¹ * y ∈ V → |f x - f y| < ε)

/-- A group `G` is *Markov topologizable* if it admits a non-discrete Hausdorff group
topology. -/
def IsMarkovTopologizable (G : Type u) [Group G] : Prop :=
  ∃ t : TopologicalSpace G, @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ ¬ @DiscreteTopology G t

/-- A topological group `G` has a *separable metrizable quotient* if there exists a closed
normal subgroup `N` (equivalently a continuous open group epimorphism onto a non-trivial
separable metrizable Hausdorff topological group). -/
def HasInfiniteSeparableMetrizableQuotient (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H),
    IsTopologicalGroup H ∧ T2Space H ∧ Infinite H ∧ SeparableSpace H ∧ MetrizableSpace H ∧
    ∃ φ : G →* H, Continuous φ ∧ IsOpenMap φ ∧ Surjective φ

/-! ### 8. Continuum Theory and Vietoris Hyperspaces -/

/-- A *continuum* (general topology convention) is a nondegenerate, compact, connected,
Hausdorff space. -/
def IsContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  Nontrivial X ∧ CompactSpace X ∧ ConnectedSpace X ∧ T2Space X

/-- A *metric continuum* is a metrizable continuum. -/
def IsMetricContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ MetrizableSpace X

/-- A continuum `X` is *decomposable* if it is the union of two proper subcontinua. -/
def IsDecomposableContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∃ A B : Set X,
    IsCompact A ∧ IsConnected A ∧ A ≠ univ ∧
    IsCompact B ∧ IsConnected B ∧ B ≠ univ ∧
    A ∪ B = univ

/-- A continuum `X` is *indecomposable* if it is a continuum that is not decomposable. -/
def IsIndecomposableContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ¬ IsDecomposableContinuum X

/-- A continuum `X` is *hereditarily indecomposable* if every nondegenerate subcontinuum is
indecomposable. -/
def IsHereditarilyIndecomposable (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ K : Set X, IsCompact K → IsConnected K → K.Nontrivial →
    IsIndecomposableContinuum K

/-- A continuum `X` is *hereditarily decomposable* if every nondegenerate subcontinuum is
decomposable. -/
def IsHereditarilyDecomposable (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ K : Set X, IsCompact K → IsConnected K → K.Nontrivial →
    IsDecomposableContinuum K

/-- A continuum `X` is *unicoherent* if whenever `X = A ∪ B` with `A, B` subcontinua, `A ∩ B`
is connected. -/
def IsUnicoherent (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ A B : Set X,
    IsCompact A ∧ IsConnected A → IsCompact B ∧ IsConnected B →
    A ∪ B = univ → IsConnected (A ∩ B)

/-- A continuum `X` is *hereditarily unicoherent* if the intersection of any two subcontinua is
connected (or empty, i.e. preconnected). -/
def IsHereditarilyUnicoherent (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ A B : Set X,
    IsCompact A ∧ IsConnected A → IsCompact B ∧ IsConnected B →
    IsPreconnected (A ∩ B)

/-- A *dendroid* is an arcwise connected, hereditarily unicoherent metric continuum. -/
def IsDendroid (X : Type u) [TopologicalSpace X] : Prop :=
  IsMetricContinuum X ∧ ArcConnectedSpace X ∧ IsHereditarilyUnicoherent X

/-- A topological space `X` has the *fixed-point property (FPP)* if every continuous self-map
`f : X → X` has a fixed point. -/
def HasFixedPointProperty (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ f : X → X, Continuous f → ∃ x : X, f x = x

/-- A metric continuum `(X, d)` is *chainable* (arc-like) if for every `ε > 0` there is a
continuous surjection `f : X → Set.Icc (0 : ℝ) 1` whose fibers all have diameter `< ε`. -/
def IsChainableContinuum (X : Type u) [PseudoMetricSpace X] : Prop :=
  IsMetricContinuum X ∧ ∀ ε : ℝ, 0 < ε →
    ∃ f : X → Set.Icc (0 : ℝ) 1, Continuous f ∧ Surjective f ∧
      ∀ y : Set.Icc (0 : ℝ) 1, ∀ x₁ x₂ : X, f x₁ = y → f x₂ = y → dist x₁ x₂ < ε

/-- A continuum `X` is *hereditarily equivalent* if every nondegenerate subcontinuum is
homeomorphic to `X`. -/
def IsHereditarilyEquivalent (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ K : Set X, IsCompact K → IsConnected K → K.Nontrivial →
    Nonempty (K ≃ₜ X)

/-- A *nonseparating plane continuum* is a compact connected nonempty subset `K ⊆ ℝ × ℝ` whose
complement `(ℝ × ℝ) \ K` is connected. -/
def IsNonseparatingPlaneContinuum (K : Set (ℝ × ℝ)) : Prop :=
  IsCompact K ∧ IsConnected K ∧ IsConnected Kᶜ

/-- The *Vietoris hyperspace* `2^X` of nonempty closed subsets of `X`. -/
def VietorisHyperspace (X : Type u) [TopologicalSpace X] : Type u :=
  {F : Set X // IsClosed F ∧ F.Nonempty}

/-- The Vietoris topology on `VietorisHyperspace X`, generated by `{F | F ⊆ U}` and
`{F | (F ∩ U).Nonempty}` for open `U ⊆ X`. -/
instance instTopologicalSpaceVietoris (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (VietorisHyperspace X) :=
  TopologicalSpace.generateFrom
    ({S | ∃ U : Set X, IsOpen U ∧ S = {F : VietorisHyperspace X | F.val ⊆ U}} ∪
     {S | ∃ U : Set X, IsOpen U ∧ S = {F : VietorisHyperspace X | (F.val ∩ U).Nonempty}})

/-- The hyperspace `C(X)` of nonempty subcontinua of `X`, as a subspace of `2^X`. -/
abbrev SubcontinuaHyperspace (X : Type u) [TopologicalSpace X] : Type u :=
  {F : VietorisHyperspace X // IsCompact F.val ∧ IsConnected F.val}

/-! ### 9. Classical Dimension Theory -/

/-- Small inductive dimension `ind(X) ≤ n` (for `n : ℕ`), defined inductively via frontiers of
basic neighborhoods. -/
def SmallInductiveDimLe : ℕ → ∀ (X : Type u) [TopologicalSpace X], Prop
  | 0, X, _ => ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ frontier V = ∅
  | n + 1, X, _ => ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ SmallInductiveDimLe n (frontier V)

/-- Large inductive dimension `Ind(X) ≤ n` (for `n : ℕ`), defined inductively via frontiers of
open neighborhoods of closed sets. -/
def LargeInductiveDimLe : ℕ → ∀ (X : Type u) [TopologicalSpace X], Prop
  | 0, X, _ => ∀ (F U : Set X), IsClosed F → IsOpen U → F ⊆ U →
      ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ V ⊆ U ∧ frontier V = ∅
  | n + 1, X, _ => ∀ (F U : Set X), IsClosed F → IsOpen U → F ⊆ U →
      ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ V ⊆ U ∧ LargeInductiveDimLe n (frontier V)

/-- Covering dimension `dim(X) ≤ n` (for `n : ℕ`): every finite open cover admits a finite open
refinement of order at most `n + 1` (no point belongs to `n + 2` distinct members). This is the
canonical Čech–Lebesgue covering dimension on normal spaces. -/
def CoveringDimLe (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∃ (m : ℕ) (V : Fin m → Set X),
      (∀ j, IsOpen (V j) ∧ ∃ i, V j ⊆ U i) ∧ (⋃ j, V j = univ) ∧
      ∀ x : X, {j : Fin m | x ∈ V j}.ncard ≤ n + 1

/-- Cozero (Katětov–Smirnov) covering dimension `dim(X) ≤ n` for Tychonoff spaces, defined as
`CoveringDimLe n (StoneCech X)` (equivalently, every finite functionally open cover admits a
finite functionally open refinement of order at most `n + 1`). Coincides with `CoveringDimLe` on
normal spaces and is the canonical `dim(X)` in `C_p`-theory and topological groups. -/
def CozeroCoveringDimLe (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  CoveringDimLe n (StoneCech X)

/-- A Tychonoff space `X` is *strongly zero-dimensional* if every finite cover by cozero sets
admits a finite clopen refinement. -/
def StronglyZeroDimensional (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (k : ℕ) (f : Fin k → C(X, ℝ)), (⋃ i, {x | f i x ≠ 0} = univ) →
    ∃ (m : ℕ) (V : Fin m → Set X),
      (∀ j, IsClopen (V j) ∧ ∃ i, V j ⊆ {x | f i x ≠ 0}) ∧ (⋃ j, V j = univ)

end TopologyByExample.OpenProblems
