/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.OpenProblems.Definitions

/-!
# Extended Pure-Topology Definitions for Exhaustive Open-Problem Formalizations

This module extends `TopologyByExample.OpenProblems.Definitions` without modifying it (preserving
compiled oleans of the existing ten modules) with additional standard pure-topology predicates
needed across *Open Problems in Topology I & II*, *Problems from Topology Proceedings* (Pearl),
the *Houston Problem Book* (Cook–Ingram–Kuperberg–Lelek–Minc), Tkachuk's *$C_p$-Theory Problem
Book*, Arhangel'skii–Tkachenko's *Topological Groups and Related Structures*, Porter–Woods's
*Extensions and Absolutes*, *Recent Progress in General Topology II & III*, *QAGT* Part Q, and
*SPM Bulletin*.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

universe u v

open Set Filter Function Topology TopologicalSpace
open TopologyByExample TopologyByExample.SelectionPrinciples TopologyByExample.OpenProblems
open scoped Cardinal

namespace TopologyByExample.OpenProblems

/-! ### 1. Monotone Covering, Networks, Diagonals, Extensions, and Duality -/

/-- A topological space `X` is *monotonically Lindelöf* if there is an operator `r` assigning to
each open cover `𝒰` a countable open refinement `r 𝒰` such that `𝒰` refining `𝒱` implies `r 𝒰`
refines `r 𝒱`. -/
def IsMonotonicallyLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ r : Set (Set X) → Set (Set X),
    (∀ 𝒰, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      (r 𝒰).Countable ∧ (∀ V ∈ r 𝒰, IsOpen V ∧ ∃ U ∈ 𝒰, V ⊆ U) ∧ ⋃₀ (r 𝒰) = univ) ∧
    ∀ 𝒰 𝒱, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ → (∀ W ∈ 𝒱, IsOpen W) → ⋃₀ 𝒱 = univ →
      (∀ U ∈ 𝒰, ∃ W ∈ 𝒱, U ⊆ W) → ∀ V ∈ r 𝒰, ∃ W ∈ r 𝒱, V ⊆ W

/-- A topological space `X` is *monotonically compact* if there is an operator `r` assigning to
each open cover `𝒰` a finite open refinement `r 𝒰` preserving refinement order. -/
def IsMonotonicallyCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ r : Set (Set X) → Set (Set X),
    (∀ 𝒰, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      (r 𝒰).Finite ∧ (∀ V ∈ r 𝒰, IsOpen V ∧ ∃ U ∈ 𝒰, V ⊆ U) ∧ ⋃₀ (r 𝒰) = univ) ∧
    ∀ 𝒰 𝒱, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ → (∀ W ∈ 𝒱, IsOpen W) → ⋃₀ 𝒱 = univ →
      (∀ U ∈ 𝒰, ∃ W ∈ 𝒱, U ⊆ W) → ∀ V ∈ r 𝒰, ∃ W ∈ r 𝒱, V ⊆ W

/-- A topological space `X` is *monotonically countably paracompact* if every decreasing sequence
of closed sets with empty intersection can be expanded monotonically to open neighborhoods whose
closures have empty intersection. -/
def IsMonotonicallyCountablyParacompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ U : (ℕ → Set X) → ℕ → Set X,
    (∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → Antitone F → (⋂ n, F n = ∅) →
      (∀ n, IsOpen (U F n) ∧ F n ⊆ U F n) ∧ ⋂ n, closure (U F n) = ∅) ∧
    ∀ F G : ℕ → Set X, (∀ n, IsClosed (F n)) → Antitone F → (⋂ n, F n = ∅) →
      (∀ n, IsClosed (G n)) → Antitone G → (⋂ n, G n = ∅) →
      (∀ n, F n ⊆ G n) → ∀ n, U F n ⊆ U G n

/-- A family `𝒫` of subsets of `X` is a *k-network* if for every compact `K ⊆ X` and open `U ⊇ K`
there is a finite subfamily `ℱ ⊆ 𝒫` with `K ⊆ ⋃₀ ℱ ⊆ U`. -/
def IsKNetworkFamily {X : Type u} [TopologicalSpace X] (P : Set (Set X)) : Prop :=
  ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U →
    ∃ F : Finset (Set X), (∀ A ∈ F, A ∈ P) ∧ K ⊆ ⋃ A ∈ F, A ∧ (⋃ A ∈ F, A) ⊆ U

/-- A topological space `X` is an *`ℵ₀`-space* (Michael) if it is regular `T₁` and admits a
countable k-network. -/
def IsAlephZeroSpace (X : Type u) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ T1Space X ∧ ∃ P : Set (Set X), P.Countable ∧ IsKNetworkFamily P

/-- A topological space `X` is an *`ℵ`-space* (O'Meara) if it is regular `T₁` and admits a
`σ`-locally-finite k-network. -/
def IsAlephSpace (X : Type u) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ T1Space X ∧ ∃ P : ℕ → Set (Set X),
    (∀ n, LocallyFinite (fun A : P n => A.val)) ∧ IsKNetworkFamily (⋃ n, P n)

/-- A family `𝒫` of subsets of `X` is a *cs-network* if for every sequence `xₙ → x` and open
`U ∋ x` there exist `m` and `P ∈ 𝒫` such that `{xₙ | m ≤ n} ⊆ P ⊆ U`. -/
def IsCsNetworkFamily {X : Type u} [TopologicalSpace X] (P : Set (Set X)) : Prop :=
  ∀ (s : ℕ → X) (x : X) (U : Set X), Tendsto s atTop (𝓝 x) → IsOpen U → x ∈ U →
    ∃ (m : ℕ) (A : Set X), A ∈ P ∧ (∀ n, m ≤ n → s n ∈ A) ∧ A ⊆ U

/-- A topological space `X` has a *`G_δ`-diagonal* if the diagonal `Δ ⊆ X × X` is a `G_δ` set. -/
def HasGDeltaDiagonal (X : Type u) [TopologicalSpace X] : Prop :=
  IsGδ {p : X × X | p.1 = p.2}

/-- A topological space `X` has a *regular `G_δ`-diagonal* if the diagonal is a countable
intersection of closures of open neighborhoods of the diagonal. -/
def HasRegularGDeltaDiagonal (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ U : ℕ → Set (X × X),
    (∀ n, IsOpen (U n) ∧ {p : X × X | p.1 = p.2} ⊆ U n) ∧
    (⋂ n, closure (U n)) = {p : X × X | p.1 = p.2}

/-- A subset `Z ⊆ X` is a *zero set* if `Z = f⁻¹({0})` for some continuous `f : X → ℝ`. -/
def IsZeroSet {X : Type u} [TopologicalSpace X] (Z : Set X) : Prop :=
  ∃ f : C(X, ℝ), Z = {x : X | f x = 0}

/-- A subset `U ⊆ X` is a *cozero set* (functionally open) if `U = f⁻¹(ℝ \ {0})` for some
continuous `f : X → ℝ`. -/
def IsCozeroSet {X : Type u} [TopologicalSpace X] (U : Set X) : Prop :=
  ∃ f : C(X, ℝ), U = {x : X | f x ≠ 0}

/-- A subspace `Y ⊆ X` is *`z`-embedded* in `X` if every zero set of `Y` is the trace of a zero
set of `X`. -/
def IsZEmbedded {X : Type u} [TopologicalSpace X] (Y : Set X) : Prop :=
  ∀ Z : Set Y, IsZeroSet Z → ∃ Z' : Set X, IsZeroSet Z' ∧ Subtype.val ⁻¹' Z' = Z

/-- A Tychonoff space `X` is *realcompact* (Hewitt) if it embeds as a closed subspace of some
product `ℝ^κ` of copies of `ℝ`. -/
def IsRealcompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T35Space X ∧ ∃ (ι : Type u) (e : X → (ι → ℝ)), IsClosedEmbedding e

/-- A Hausdorff space `X` is *H-closed* if it is closed in every Hausdorff space containing it
as a subspace (equivalently, every open cover has a finite subfamily whose union is dense). -/
def IsHClosedSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ F : Finset (Set X), (∀ U ∈ F, U ∈ 𝒰) ∧ Dense (⋃ U ∈ F, U)

/-- A continuous surjection `f : X → Y` is *perfect* if it is closed and has compact fibers. -/
def IsPerfectMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ IsClosedMap f ∧ Surjective f ∧ ∀ y : Y, IsCompact (f ⁻¹' {y})

/-- A continuous surjection `f : X → Y` is *irreducible* if no proper closed subset of `X` maps
onto `Y`. -/
def IsIrreducibleMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Surjective f ∧ ∀ F : Set X, IsClosed F → f '' F = univ → F = univ

/-- A space `E` is an *(Iliadis) absolute* of `X` if `E` is extremally disconnected, regular
`T₁`, and admits a perfect irreducible map onto `X`. -/
def IsAbsoluteOf (E : Type u) [TopologicalSpace E] (X : Type v) [TopologicalSpace X] : Prop :=
  ExtremallyDisconnected E ∧ RegularSpace E ∧ T1Space E ∧
    ∃ f : E → X, IsPerfectMap f ∧ IsIrreducibleMap f

/-- A continuous surjection `f : X → Y` is *compact-covering* if every compact subset of `Y` is
the image of some compact subset of `X`. -/
def IsCompactCoveringMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Surjective f ∧
    ∀ K : Set Y, IsCompact K → ∃ L : Set X, IsCompact L ∧ f '' L = K

/-- A continuous surjection `f : X → Y` is *inductively perfect* if there exists a subspace
`X' ⊆ X` such that `f|_{X'} : X' → Y` is a perfect map. -/
def IsInductivelyPerfectMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ ∃ S : Set X, IsPerfectMap (fun x : S => f x.val)

/-- A continuous surjection `f : X → Y` is a *quotient s-map* if it is a quotient map with
separable fibers. -/
def IsQuotientSMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Topology.IsQuotientMap f ∧ ∀ y : Y, SeparableSpace (f ⁻¹' {y} : Set X)

/-- A topological space `X` is *weakly Lindelöf* if every open cover has a countable subfamily
whose union is dense in `X`. -/
def IsWeaklyLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ Dense (⋃₀ 𝒱)

/-- A topological space `X` is *strongly Fréchet* (countably bisequential) if whenever
`A₀ ⊇ A₁ ⊇ ...` with `x ∈ closure (A n)` for all `n`, there exist `xₙ ∈ Aₙ` converging to `x`. -/
def IsStronglyFrechetSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (A : ℕ → Set X), Antitone A → (∀ n, x ∈ closure (A n)) →
    ∃ s : ℕ → X, (∀ n, s n ∈ A n) ∧ Tendsto s atTop (𝓝 x)

/-- A topological space `X` is *bisequential* (Michael) if every ultrafilter converging to `x`
contains a decreasing sequence of sets converging to `x` (i.e., every neighborhood contains one). -/
def IsBisequentialSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Ultrafilter X), (U : Filter X) ≤ 𝓝 x →
    ∃ A : ℕ → Set X, (∀ n, A n ∈ U) ∧ Antitone A ∧
      ∀ V ∈ 𝓝 x, ∃ n, A n ⊆ V

/-- A topological space `X` has *caliber `κ`* (for an index type `κ`) if every family of `κ`
nonempty open sets has a subfamily of size `#κ` with nonempty intersection. -/
def HasCaliber (X : Type u) [TopologicalSpace X] (κ : Type v) : Prop :=
  ∀ U : κ → Set X, (∀ i, IsOpen (U i) ∧ (U i).Nonempty) →
    ∃ S : Set κ, #S = #κ ∧ (⋂ i ∈ S, U i).Nonempty

/-- A topological space `X` has *precaliber `κ`* if every family of `κ` nonempty open sets has a
centered subfamily of size `#κ`. -/
def HasPrecaliber (X : Type u) [TopologicalSpace X] (κ : Type v) : Prop :=
  ∀ U : κ → Set X, (∀ i, IsOpen (U i) ∧ (U i).Nonempty) →
    ∃ S : Set κ, #S = #κ ∧ ∀ F : Finset κ, (∀ i ∈ F, i ∈ S) → (⋂ i ∈ F, U i).Nonempty

/-- A topological space `X` is *dually discrete* if for every neighborhood assignment `N`
there exists a discrete subspace `D ⊆ X` with `⋃ x ∈ D, N x = univ`. -/
def IsDuallyDiscrete (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
    ∃ D : Set X, IsDiscrete D ∧ ⋃ x ∈ D, N x = univ

/-- A topological space `X` is *dually Lindelöf* if for every neighborhood assignment `N` there
exists a Lindelöf subspace `L ⊆ X` with `⋃ x ∈ L, N x = univ`. -/
def IsDuallyLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
    ∃ L : Set X, LindelofSpace L ∧ ⋃ x ∈ L, N x = univ

/-- A topological space `X` is *dually separable* if for every neighborhood assignment `N` there
exists a separable subspace `S ⊆ X` with `⋃ x ∈ S, N x = univ`. -/
def IsDuallySeparable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
    ∃ S : Set X, SeparableSpace S ∧ ⋃ x ∈ S, N x = univ

/-- A topological space `X` is *selectively separable* (`SS`, Scheepers) if for every sequence of
dense subsets `Dₙ ⊆ X` there exist finite subsets `Fₙ ⊆ Dₙ` whose union is dense. -/
def IsSelectivelySeparable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
    ∃ F : ℕ → Finset X, (∀ n, (F n : Set X) ⊆ D n) ∧ Dense (⋃ n, (F n : Set X))

/-- A topological space `X` is *R-separable* (`S₁(𝒟, 𝒟)`) if for every sequence of dense subsets
`Dₙ ⊆ X` there exist points `dₙ ∈ Dₙ` whose range is dense. -/
def IsRSelectivelySeparable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
    ∃ d : ℕ → X, (∀ n, d n ∈ D n) ∧ Dense (range d)

/-- A topological space `X` is *weakly infinite-dimensional* (Alexandroff) if for every sequence
of disjoint closed pairs `(Aₙ, Bₙ)` there exist partitions `Lₙ` between `Aₙ` and `Bₙ` with
`⋂ n, L n = ∅`. -/
def IsWeaklyInfiniteDimensional (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A B : ℕ → Set X, (∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n)) →
    ∃ U V : ℕ → Set X,
      (∀ n, IsOpen (U n) ∧ IsOpen (V n) ∧ Disjoint (U n) (V n) ∧ A n ⊆ U n ∧ B n ⊆ V n) ∧
      (⋂ n, (U n ∪ V n)ᶜ) = ∅

/-- A topological space `X` is *countable-dimensional* if it is a countable union of
zero-dimensional subspaces (with `SmallInductiveDimLe 0`). -/
def IsCountableDimensional (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ S : ℕ → Set X, (⋃ n, S n = univ) ∧ ∀ n, SmallInductiveDimLe 0 (S n)

/-- A topological space `X` is a *P-space* if every countable intersection of open sets is open. -/
def IsPSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → IsOpen (⋂ n, U n)

/-- A topological space `X` is a *Moscow space* (Arhangel'skii) if the closure of every open set
is a union of `G_δ` subsets of `X`. -/
def IsMoscowSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ closure U, ∃ G : Set X, IsGδ G ∧ x ∈ G ∧ G ⊆ closure U

/-- A topological space `X` has a *countable network* if there exists a countable family `𝒩` of
subsets such that every open set is a union of members of `𝒩`. -/
def HasCountableNetwork (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ N : Set (Set X), N.Countable ∧ ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ A ∈ N, x ∈ A ∧ A ⊆ U

/-- A topological space `X` is a *`σ`-space* (Okuyama) if it is regular `T₁` and has a
`σ`-locally-finite network. -/
def IsSigmaSpace (X : Type u) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ T1Space X ∧ ∃ N : ℕ → Set (Set X),
    (∀ n, LocallyFinite (fun A : N n => A.val)) ∧
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ n, ∃ A ∈ N n, x ∈ A ∧ A ⊆ U

/-! ### 2. Topological Groups, Paratopological & Semitopological Groups -/

/-- A *paratopological group* is a group with a topology making multiplication jointly
continuous. -/
def IsParatopologicalGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  Continuous (fun p : G × G => p.1 * p.2)

/-- A *semitopological group* is a group with a topology making multiplication separately
continuous. -/
def IsSemitopologicalGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  (∀ g : G, Continuous (fun x : G => g * x)) ∧ (∀ g : G, Continuous (fun x : G => x * g))

/-- A *quasitopological group* is a semitopological group with continuous inversion. -/
def IsQuasitopologicalGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsSemitopologicalGroup G ∧ Continuous (fun x : G => x⁻¹)

/-- A topological group `G` is *`κ`-narrow* (`κ`-bounded) if every nonempty open `U` translates
by a set of cardinality `≤ κ` to cover `G`. -/
def IsKappaNarrowGroup (G : Type u) [Group G] [TopologicalSpace G] (κ : Cardinal.{u}) : Prop :=
  ∀ U : Set G, IsOpen U → U.Nonempty →
    ∃ C : Set G, #C ≤ κ ∧ ⋃ g ∈ C, (fun x => g * x) '' U = univ

/-- A topological group `G` is *`ℝ`-factorizable* (Tkachenko) if every continuous `f : G → ℝ`
factors as `g ∘ π` for a continuous homomorphism `π : G → H` onto a second-countable Hausdorff
topological group `H` and continuous `g : H → ℝ`. -/
def IsRFactorizableGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ f : G → ℝ, Continuous f →
    ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (π : G →* H) (g : H → ℝ),
      IsTopologicalGroup H ∧ T2Space H ∧ SecondCountableTopology H ∧
      Continuous π ∧ Surjective π ∧ Continuous g ∧ ∀ x : G, f x = g (π x)

/-- A topological group `G` is *balanced* (SIN, small invariant neighborhoods) if every
neighborhood of `1` contains a conjugation-invariant open neighborhood of `1`. -/
def IsBalancedGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V ⊆ U ∧ ∀ g x : G, x ∈ V → g * x * g⁻¹ ∈ V

/-- A Hausdorff topological group `G` is *totally minimal* if every continuous surjective
homomorphism `G → H` onto a Hausdorff topological group is an open map. -/
def IsTotallyMinimalGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
    ∀ (H : Type u) [Group H] [TopologicalSpace H] (φ : G →* H),
      IsTopologicalGroup H → T2Space H → Continuous φ → Surjective φ → IsOpenMap φ

/-- A Hausdorff topological group `G` is *locally minimal* if there is a neighborhood `V` of `1`
such that no strictly coarser Hausdorff group topology keeps `V` a neighborhood of `1`. -/
def IsLocallyMinimalGroup (G : Type u) [Group G] [t : TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
    ∃ V : Set G, V ∈ 𝓝 (1 : G) ∧
      ∀ t' : TopologicalSpace G,
        @IsTopologicalGroup G t' _ → @T2Space G t' →
        t ≤ t' → V ∈ @nhds G t' 1 → t' = t

/-- A Hausdorff topological group `G` is *Raikov-complete* if it is closed in every Hausdorff
topological group containing it as a topological subgroup. -/
def IsRaikovCompleteGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
    ∀ (H : Type u) [Group H] [TopologicalSpace H] (φ : G →* H),
      IsTopologicalGroup H → T2Space H → IsEmbedding (φ : G → H) → IsClosed (range φ)

/-- A topological space `X` is a *Mal'tsev space* if it admits a continuous ternary operation
`m : X × X × X → X` with `m(x, y, y) = x` and `m(x, x, y) = y`. -/
def IsMaltsevSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ m : X → X → X → X,
    (∀ x y, m x y y = x) ∧ (∀ x y, m x x y = y) ∧
    Continuous (fun p : X × X × X => m p.1 p.2.1 p.2.2)

/-- A topological space `X` is *rectifiable* if there exist `e : X` and a homeomorphism
`h : X × X ≃ₜ X × X` with `h(x, y).1 = x` and `h(x, x) = (x, e)`. -/
def IsRectifiableSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (e : X) (h : X × X ≃ₜ X × X), (∀ x y, (h (x, y)).1 = x) ∧ ∀ x, h (x, x) = (x, e)

/-! ### 3. Continua, Hyperspaces, and Continuum Mappings -/

/-- A continuum `X` is *unicoherent* if whenever `X = A ∪ B` for subcontinua `A, B`, the
intersection `A ∩ B` is connected. -/
def IsUnicoherentContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ A B : Set X,
    IsCompact A → IsConnected A → IsCompact B → IsConnected B → A ∪ B = univ →
    IsConnected (A ∩ B)

/-- A *triod* is a continuum `T` containing a subcontinuum `C` such that `T \ C` has at least
three pairwise disjoint nonempty open components (whose union is `T \ C`). -/
def IsTriod (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∃ (C : Set X) (U₁ U₂ U₃ : Set X),
    IsCompact C ∧ IsConnected C ∧ C.Nonempty ∧
    IsOpen U₁ ∧ IsOpen U₂ ∧ IsOpen U₃ ∧
    U₁.Nonempty ∧ U₂.Nonempty ∧ U₃.Nonempty ∧
    Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃ ∧
    U₁ ∪ U₂ ∪ U₃ = Cᶜ

/-- A continuum `X` is *atriodic* if no subcontinuum of `X` is a triod. -/
def IsAtriodicContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ K : Set X, IsCompact K → IsConnected K → ¬ IsTriod K

/-- A continuum `X` is *aposyndetic* if for every distinct `x, y : X` there exists a subcontinuum
`K ⊆ X \ {y}` containing `x` in its interior. -/
def IsAposyndeticContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ x y : X, x ≠ y →
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ y ∉ K ∧ x ∈ interior K

/-- A *Peano continuum* is a locally connected metric continuum. -/
def IsPeanoContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  IsMetricContinuum X ∧ LocallyConnectedSpace X

/-- A continuum `X` is *`1/2`-homogeneous* if its homeomorphism group has exactly two orbits. -/
def IsHalfHomogeneous (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ x y : X, (∀ h : X ≃ₜ X, h x ≠ y) ∧
    ∀ z : X, (∃ h : X ≃ₜ X, h x = z) ∨ (∃ h : X ≃ₜ X, h y = z)

/-- A continuous surjection `f : X → Y` between compacta is *monotone* if every fiber is
connected. -/
def IsMonotoneMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Surjective f ∧ ∀ y : Y, IsConnected (f ⁻¹' {y})

/-- A continuous surjection `f : X → Y` is *confluent* if for every subcontinuum `Q ⊆ Y` every
connected component of `f⁻¹(Q)` maps onto `Q`. -/
def IsConfluentMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Surjective f ∧ ∀ Q : Set Y, IsCompact Q → IsConnected Q → Q.Nonempty →
    ∀ x ∈ f ⁻¹' Q, ∃ C : Set X, C ⊆ f ⁻¹' Q ∧ x ∈ C ∧ IsConnected C ∧ f '' C = Q

/-- A continuous surjection `f : X → Y` is *weakly confluent* if every subcontinuum of `Y` is
the image of some subcontinuum of `X`. -/
def IsWeaklyConfluentMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Surjective f ∧ ∀ Q : Set Y, IsCompact Q → IsConnected Q → Q.Nonempty →
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ K.Nonempty ∧ f '' K = Q

/-- A continuous map `f : X → Y` is *light* if every fiber is totally disconnected. -/
def IsLightMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ ∀ y : Y, TotallyDisconnectedSpace (f ⁻¹' {y} : Set X)

/-- A space `X` is *planar* if it embeds topologically into the Euclidean plane `ℝ × ℝ`. -/
def IsPlanarSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ e : X → ℝ × ℝ, IsEmbedding e

/-- A metric continuum `X` is *weakly chainable* if it is a continuous image of a chainable
(arc-like) metric continuum (equivalently, of the pseudo-arc). -/
def IsWeaklyChainableContinuum (X : Type u) [TopologicalSpace X] : Prop :=
  IsMetricContinuum X ∧ ∃ (Y : Type) (_ : MetricSpace Y) (f : Y → X),
    IsChainableContinuum Y ∧ Continuous f ∧ Surjective f

/-- The *subcontinuum hyperspace* `C(X)` of nonempty subcontinua of `X` with the Vietoris
topology. -/
def SubcontinuumHyperspace (X : Type u) [TopologicalSpace X] : Type u :=
  {K : VietorisHyperspace X // IsConnected K.val}

instance (X : Type u) [TopologicalSpace X] : TopologicalSpace (SubcontinuumHyperspace X) :=
  instTopologicalSpaceSubtype

/-- The `n`-th *symmetric product* `F_n(X)` of nonempty finite subsets of `X` of cardinality at
most `n`, with the Vietoris subspace topology. -/
def SymmetricProductSpace (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  {K : VietorisHyperspace X // K.val.Finite ∧ K.val.ncard ≤ n}

instance (X : Type u) [TopologicalSpace X] (n : ℕ) :
    TopologicalSpace (SymmetricProductSpace X n) :=
  instTopologicalSpaceSubtype

/-- A continuum `X` has the *property of Kelley* if for every `x ∈ X`, subcontinuum `K ∋ x`, and
open Vietoris neighborhood `𝒰` of `K` in `C(X)`, there is an open `V ∋ x` such that every `y ∈ V`
lies in some subcontinuum `L ∈ 𝒰`. -/
def HasPropertyOfKelley (X : Type u) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧ ∀ (x : X) (K : SubcontinuumHyperspace X), x ∈ K.val.val →
    ∀ 𝒰 : Set (SubcontinuumHyperspace X), IsOpen 𝒰 → K ∈ 𝒰 →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∃ L ∈ 𝒰, y ∈ L.val.val

/-- A space `X` has the *fixed-point property for homeomorphisms* if every autohomeomorphism has
a fixed point. -/
def HasFixedPointPropertyForHomeos (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ h : X ≃ₜ X, ∃ x : X, h x = x

/-! ### 4. Function Spaces, Compacta Classes, and Non-Hausdorff Topology -/

/-- A Tychonoff space `X` is a *Lindelöf `Σ`-space* (Nagami) if it is a continuous image of a
closed subspace of `K × M` for some compact Hausdorff `K` and separable metrizable `M`. -/
def IsLindelofSigmaSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T35Space X ∧ ∃ (K M : Type u) (_ : TopologicalSpace K) (_ : TopologicalSpace M)
    (F : Set (K × M)) (f : F → X),
    CompactSpace K ∧ T2Space K ∧ SeparableSpace M ∧ MetrizableSpace M ∧
    IsClosed F ∧ Continuous f ∧ Surjective f

/-- A compact Hausdorff space `K` is *Rosenthal compact* if it embeds into the space `B₁(P)` of
Baire-1 real-valued functions on some Polish space `P` with the pointwise topology. -/
def IsRosenthalCompact (K : Type u) [TopologicalSpace K] : Prop :=
  CompactSpace K ∧ T2Space K ∧
    ∃ (P : Type) (_ : TopologicalSpace P) (e : K → (P → ℝ)),
      PolishSpace P ∧ IsEmbedding e ∧
      ∀ k : K, ∃ f : ℕ → C(P, ℝ), ∀ p : P, Tendsto (fun n => f n p) atTop (𝓝 (e k p))

/-- A compact Hausdorff space `K` is *Gul'ko compact* if `C_p(K)` is a Lindelöf `Σ`-space. -/
def IsGulkoCompact (K : Type u) [TopologicalSpace K] : Prop :=
  CompactSpace K ∧ T2Space K ∧ IsLindelofSigmaSpace (CpSpace K)

/-- A compact Hausdorff space `K` is *Valdivia compact* if it embeds into `[0, 1]^κ` with a
dense intersection with the `Σ`-product `{x | {i | x i ≠ 0}.Countable}`. -/
def IsValdiviaCompact (K : Type u) [TopologicalSpace K] : Prop :=
  CompactSpace K ∧ T2Space K ∧
    ∃ (ι : Type u) (e : K → (ι → Set.Icc (0 : ℝ) 1)),
      IsEmbedding e ∧
      Dense {k : K | {i : ι | (e k i).val ≠ 0}.Countable}

/-- A compact Hausdorff space `K` is a *Grothendieck compactum* if every weak-* null sequence
in the continuous dual `C(K, ℝ)*` is weakly null. -/
def IsGrothendieckCompact (K : Type u) [TopologicalSpace K] : Prop :=
  CompactSpace K ∧ T2Space K ∧
    ∀ μ : ℕ → (C(K, ℝ) →L[ℝ] ℝ),
      (∀ f : C(K, ℝ), Tendsto (fun n => μ n f) atTop (𝓝 0)) →
      ∀ Φ : (C(K, ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => Φ (μ n)) atTop (𝓝 0)

/-- A topological space `X` is *core-compact* if for every `x ∈ U` with `U` open there is an open
`V ∋ x` way-below `U` (every open cover of `U` has a finite subcover of `V`). -/
def IsCoreCompactSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ 𝒰 : Set (Set X), (∀ W ∈ 𝒰, IsOpen W) → U ⊆ ⋃₀ 𝒰 →
        ∃ F : Finset (Set X), (∀ W ∈ F, W ∈ 𝒰) ∧ V ⊆ ⋃ W ∈ F, W

/-- A topological space `X` is *spectral* (Hochster) if it is sober, compact, admits a basis of
compact open sets, and the intersection of any two compact open sets is compact. -/
def IsSpectralSpace (X : Type u) [TopologicalSpace X] : Prop :=
  IsSoberSpace X ∧ CompactSpace X ∧
    (∃ B : Set (Set X), IsTopologicalBasis B ∧ ∀ U ∈ B, IsCompact U ∧ IsOpen U) ∧
    ∀ U V : Set X, IsCompact U → IsOpen U → IsCompact V → IsOpen V → IsCompact (U ∩ V)

/-- A topological space `X` is *`d`-space* (monotone convergence space, Wyler) if it is `T₀` and
every directed subset under the specialization preorder has a supremum to which it converges. -/
def IsMonotoneConvergenceSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T0Space X ∧ ∀ D : Set X, D.Nonempty →
    (∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ D, x ∈ closure {z} ∧ y ∈ closure {z}) →
    ∃ s : X, (∀ x ∈ D, x ∈ closure {s}) ∧
      (∀ u : X, (∀ x ∈ D, x ∈ closure {u}) → s ∈ closure {u}) ∧
      ∀ U : Set X, IsOpen U → s ∈ U → (D ∩ U).Nonempty

end TopologyByExample.OpenProblems
