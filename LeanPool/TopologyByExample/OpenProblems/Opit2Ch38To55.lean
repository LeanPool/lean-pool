/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.OpenProblems.DefinitionsExt
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# Open Problems in Topology II (Chapters 38--44, 52--53, and 55)

This module exhaustively formalizes the remaining genuinely open pure-topology problems from
*Open Problems in Topology II* (E. Pearl, ed., 2007) across Chapters 38--44, 52--53, and 55
that are not already present in the core open-problem modules:

* **Chapter 38** (Bouziad--Troallic): uniform structures of topological groups (`SFSIN`, `FSIN`,
  bounded and injective groups, uniform discreteness, and precompactness), excluding the
  resolved Itzkowitz `FSIN = SIN` problem.
* **Chapter 39** (Clementino--Hofmann): triquotient maps, effective descent maps, `U`-3-surjective
  maps, discrete fibrations, and exponentiable approach spaces.
* **Chapter 40** (Comfort): dense subgroups of compact groups, `ω`-bounded versus countably
  compact groups, determined abelian groups, and essential versus total density.
* **Chapter 41** (Dikranjan--Shakhmatov): dimension of `σ`-compact and `k_ω`-groups, universal
  finite-dimensional groups, algebraic structure of countably compact and pseudocompact abelian
  groups, sequential completeness, categorical compactness, Markov--Zariski closures, Bohr
  homeomorphisms, and transversal topologies, excluding solved problems (van Douwen, Markov,
  Protasov--Comfort, Klyachko--Olshanskii--Osin, Shakhmatov--Yañez).
* **Chapter 42** (Galindo--Hernández--Wu): Chu duality, Bohr compactifications, Bohr-convergent
  sequences, Sidon sets, Eberlein compactifications, `I₀`-sets, and `ε`-Kronecker sets.
* **Chapter 43** (Megrelishvili): equivariant compactifications, `V`-groups, equinormality,
  universal `G`-spaces, free topological `G`-groups, reflexive and Asplund representations, and
  dynamical Eberlein / Radon--Nikodým compacta.
* **Chapter 44** (Pestov): large topological groups, extreme amenability, syndetic difference sets,
  `k_ω`-groups, isometry groups of Urysohn spaces, amenability of loop groups, universal minimal
  flows, distortion, Kazhdan's property `(T)`, hyperlinear groups, and Kirchberg's property.
* **Chapter 52** (Koszmider): compact spaces and their Banach spaces `C(K)`, Boolean `C(K)`
  subquotients, universality of `C(ω*)`, Grothendieck / Nikodým / Vitali--Hahn--Saks properties,
  subsequential completeness, indecomposable `C(K)` spaces, and primariness of `C(ω*)`, excluding
  the resolved complemented-subspace problem (Plebanek--Salguero-Alarcón 2023).
* **Chapter 53** (Okunev): tightness under `M`-, `l`-, and `t`-equivalence for normal,
  `σ`-compact, Lindelöf, and paracompact spaces.
* **Chapter 55** (Tkachuk): remaining general-space variants on metacompactness of `C_p(X)`.

Every open problem is stated purely definitionally as a Lean 4 `Prop` with explicit standing
assumptions, no unfinished proofs, and no custom axioms.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open TopologyByExample TopologyByExample.SelectionPrinciples TopologyByExample.OpenProblems
open TopologyByExample.CardinalCharacteristics TopologyByExample.SetTheory
open scoped Cardinal

namespace TopologyByExample.OpenProblems.Opit2Ch38To55

universe u v

/-! ### Local Pure-Topology Predicates (Abbreviations) -/

/-- A real-valued function `f : G → ℝ` on a topological group is *left uniformly continuous*. -/
abbrev IsLeftUnifCont {G : Type u} [Group G] [TopologicalSpace G] (f : G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
    ∀ x y : G, x⁻¹ * y ∈ U → |f x - f y| < ε

/-- A real-valued function `f : G → ℝ` on a topological group is *right uniformly continuous*. -/
abbrev IsRightUnifCont {G : Type u} [Group G] [TopologicalSpace G] (f : G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
    ∀ x y : G, x * y⁻¹ ∈ U → |f x - f y| < ε

/-- A topological group `G` is *strongly functionally balanced* (`SFSIN`) if every (possibly
unbounded) right uniformly continuous real-valued function is left uniformly continuous. -/
abbrev IsStronglyFSINGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ ∀ f : G → ℝ, IsRightUnifCont f → IsLeftUnifCont f

/-- A topological group `G` is *bounded* (as a uniform space) if every left uniformly continuous
real-valued function on `G` is bounded. -/
abbrev IsBoundedGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ ∀ f : G → ℝ, IsLeftUnifCont f → ∃ M : ℝ, ∀ x : G, |f x| ≤ M

/-- A topological group `G` is *injective* if every uniformly continuous map from a subspace of a
uniform space into `(G, L_G)` extends to a uniformly continuous map on the whole space. -/
abbrev IsInjectiveGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧
    ∀ (X : Type) [UniformSpace X] (A : Set X) (f : A → G),
      (∀ U : Set G, IsOpen U → (1 : G) ∈ U →
        ∃ E ∈ uniformity X, ∀ a b : A, (a.val, b.val) ∈ E → (f a)⁻¹ * f b ∈ U) →
      ∃ g : X → G, (∀ a : A, g a.val = f a) ∧
        ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
          ∃ E ∈ uniformity X, ∀ x y : X, (x, y) ∈ E → (g x)⁻¹ * g y ∈ U

/-- A subset `A ⊆ G` is *left uniformly discrete* if some identity neighborhood `V` makes the
left translates `aV` (`a ∈ A`) pairwise disjoint. -/
abbrev IsLeftUnifDiscrete {G : Type u} [Group G] [TopologicalSpace G] (A : Set G) : Prop :=
  ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint ((fun x => a * x) '' V) ((fun x => b * x) '' V)

/-- A subset `A ⊆ G` is *right uniformly discrete* if some identity neighborhood `V` makes the
right translates `Va` (`a ∈ A`) pairwise disjoint. -/
abbrev IsRightUnifDiscrete {G : Type u} [Group G] [TopologicalSpace G] (A : Set G) : Prop :=
  ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint ((fun x => x * a) '' V) ((fun x => x * b) '' V)

/-- A subset `A ⊆ G` is *left precompact* if finitely many left translates of every identity
neighborhood cover `A`. -/
abbrev IsLeftPrecompact {G : Type u} [Group G] [TopologicalSpace G] (A : Set G) : Prop :=
  ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
    ∃ F : Finset G, A ⊆ ⋃ g ∈ F, (fun x => g * x) '' V

/-- A subset `A ⊆ G` is *right precompact* if finitely many right translates of every identity
neighborhood cover `A`. -/
abbrev IsRightPrecompact {G : Type u} [Group G] [TopologicalSpace G] (A : Set G) : Prop :=
  ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
    ∃ F : Finset G, A ⊆ ⋃ g ∈ F, (fun x => x * g) '' V

/-- A continuous map `f : X → Y` is *triquotient* (Michael) via an open-set operator `sharp`. -/
abbrev IsTriquotientMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ ∃ sharp : Set X → Set Y,
    (∀ U : Set X, IsOpen U → IsOpen (sharp U)) ∧
    (∀ U : Set X, IsOpen U → sharp U ⊆ f '' U) ∧
    sharp univ = univ ∧
    (∀ U V : Set X, IsOpen U → IsOpen V → U ⊆ V → sharp U ⊆ sharp V) ∧
    ∀ U : Set X, IsOpen U → ∀ y ∈ sharp U, ∀ ℱ : Set (Set X), ℱ.Nonempty →
      (∀ S ∈ ℱ, IsOpen S) →
      (∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, ∃ S₃ ∈ ℱ, S₁ ∪ S₂ ⊆ S₃) →
      f ⁻¹' {y} ∩ U ⊆ ⋃₀ ℱ → ∃ S ∈ ℱ, y ∈ sharp S

/-- The convergence space `Conv(X)` of pairs `(u, x)` where ultrafilter `u` converges to `x`. -/
abbrev ConvSpace (X : Type u) [TopologicalSpace X] : Type u :=
  {p : Ultrafilter X × X // (p.1 : Filter X) ≤ 𝓝 p.2}

/-- A continuous map `f : X → Y` is an *effective descent map* (`3`-surjective under `Conv`). -/
abbrev IsEffectiveDescentMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Surjective f ∧
  (∀ (v : Ultrafilter Y) (y : Y), (v : Filter Y) ≤ 𝓝 y →
    ∃ (u : Ultrafilter X) (x : X), (u : Filter X) ≤ 𝓝 x ∧ f x = y ∧ u.map f = v) ∧
  ∀ (V : Ultrafilter (ConvSpace Y)) (v : Ultrafilter Y) (y : Y),
    (v : Filter Y) ≤ 𝓝 y → V.map (fun p => p.val.2) = v →
    ∃ (U : Ultrafilter (ConvSpace X)) (u : Ultrafilter X) (x : X),
      (u : Filter X) ≤ 𝓝 x ∧ f x = y ∧ u.map f = v ∧
      U.map (fun p => p.val.2) = u ∧
      U.map (fun p => (p.val.1.map f, f p.val.2)) = V.map Subtype.val

/-- A continuous map `f : X → Y` is *`U`-3-surjective* under Barr's ultrafilter extension. -/
abbrev IsUThreeSurjective {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Surjective f ∧
  ∀ (Ψ : Ultrafilter (Ultrafilter Y)) (v : Ultrafilter Y) (y : Y),
    (v : Filter Y) ≤ 𝓝 y →
    (∃ W : Ultrafilter (ConvSpace Y),
      W.map (fun p => p.val.1) = Ψ ∧ W.map (fun p => p.val.2) = v) →
    ∃ (Φ : Ultrafilter (Ultrafilter X)) (u : Ultrafilter X) (x : X),
      (u : Filter X) ≤ 𝓝 x ∧
      (∃ W : Ultrafilter (ConvSpace X),
        W.map (fun p => p.val.1) = Φ ∧ W.map (fun p => p.val.2) = u) ∧
      f x = y ∧ u.map f = v ∧ Φ.map (Ultrafilter.map f) = Ψ

/-- A continuous map `f : X → Y` is a *discrete fibration* (unique lifting of ultrafilter
convergence to `f x₀`). -/
abbrev IsDiscreteFibration {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ ∀ (x₀ : X) (v : Ultrafilter Y), (v : Filter Y) ≤ 𝓝 (f x₀) →
    ∃! u : Ultrafilter X, (u : Filter X) ≤ 𝓝 x₀ ∧ u.map f = v

/-- `Conv(f)` is a discrete fibration of ultrarelational spaces. -/
abbrev IsConvDiscreteFibration {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∀ (p₀ : ConvSpace X) (V : Ultrafilter (ConvSpace Y)),
    V.map (fun q => q.val.2) = p₀.val.1.map f →
    ∃! U : Ultrafilter (ConvSpace X),
      U.map (fun q => q.val.2) = p₀.val.1 ∧
      U.map (fun q => (q.val.1.map f, f q.val.2)) = V.map Subtype.val

/-- A continuous map `f : X → Y` is a *local homeomorphism* (étale map). -/
abbrev IsLocalHomeoMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ IsOpenMap f ∧ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U

/-- A topological space `X` is *`ω`-bounded* if every countable subset has compact closure. -/
abbrev IsOmegaBoundedSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, C.Countable → IsCompact (closure C)

/-- The Pontryagin character dual of an abelian topological group with compact-open topology. -/
abbrev CharDual (G : Type u) [CommGroup G] [TopologicalSpace G] : Type u :=
  {χ : C(G, Circle) // ∀ x y : G, χ (x * y) = χ x * χ y}

/-- A Hausdorff abelian topological group `G` is *determined* if restriction `G^ → D^` is a
homeomorphism for every dense subgroup `D ≤ G`. -/
abbrev IsDeterminedAbelianGroup (G : Type) [CommGroup G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
  ∀ D : Subgroup G, Dense (D : Set G) →
    let res : CharDual G → CharDual D := fun χ =>
      ⟨⟨fun d => χ.val d.val, χ.val.continuous.comp continuous_subtype_val⟩,
        fun x y => χ.property x.val y.val⟩
    Bijective res ∧ Continuous res ∧ IsOpenMap res

/-- A subset `N ⊆ ℝ` has *Lebesgue measure zero* (outer measure zero). -/
abbrev IsLebesgueNullReal (N : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧ N ⊆ ⋃ n, Ioo (a n) (b n) ∧
    ∀ k : ℕ, (Finset.range k).sum (fun n => b n - a n) < ε

/-- The uniformity of the Lebesgue null ideal `non(𝒩)`. -/
noncomputable abbrev nonNullCardinal : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ A : Set ℝ, ¬ IsLebesgueNullReal A ∧ #A = κ}

/-- A topological space `X` is a *`k_ω`-space* if it is determined by a countable compact cover. -/
abbrev IsKOmegaSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (⋃ n, K n = univ) ∧
    ∀ F : Set X, (∀ n, IsClosed ((Subtype.val : K n → X) ⁻¹' F)) → IsClosed F

/-- A topological space `X` *has small transfinite inductive dimension* (`trind(X)` exists). -/
abbrev HasSmallTransfiniteInd (X : Type) [TopologicalSpace X] : Prop :=
  ∀ P : (∀ (Y : Type) [TopologicalSpace Y], Prop),
    (∀ (Y : Type) [TopologicalSpace Y], IsEmpty Y → P Y) →
    (∀ (Y : Type) [TopologicalSpace Y],
      (∀ (y : Y) (U : Set Y), IsOpen U → y ∈ U →
        ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ P (frontier V)) → P Y) →
    P X

/-- An abelian group `G` has torsion-free rank at least `𝔠`. -/
abbrev HasFreeRankGeContinuum (G : Type) [CommGroup G] : Prop :=
  ∃ (ι : Type) (a : ι → G), #ι = 𝔠 ∧
    ∀ (F : Finset ι) (c : ι → ℤ), F.prod (fun i => a i ^ c i) = 1 → ∀ i ∈ F, c i = 0

/-- Dikranjan--Shakhmatov algebraic condition `PS` on an abelian group `G`. -/
abbrev SatisfiesPS (G : Type) [CommGroup G] : Prop :=
  HasFreeRankGeContinuum G ∨ ∃ n : ℕ, 0 < n ∧ ∀ g : G, g ^ n = 1

/-- Dikranjan--Shakhmatov algebraic condition `CC` on an abelian group `G`. -/
abbrev SatisfiesCC (G : Type) [CommGroup G] : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    let S : Set G := {h : G | (∃ g : G, g ^ m = h) ∧ h ^ n = 1}
    S.Finite ∨ 𝔠 ≤ #S

/-- `D` is the maximal divisible subgroup of an abelian group `G`. -/
abbrev IsMaxDivisibleSubgroup {G : Type} [CommGroup G] (D : Subgroup G) : Prop :=
  (∀ x ∈ D, ∀ n : ℕ, 0 < n → ∃ y ∈ D, y ^ n = x) ∧
  ∀ H : Subgroup G, (∀ x ∈ H, ∀ n : ℕ, 0 < n → ∃ y ∈ H, y ^ n = x) → H ≤ D

/-- A Hausdorff topological group `G` is *sequentially complete* if it is sequentially closed in
every Hausdorff topological group containing it as a topological subgroup. -/
abbrev IsSeqCompleteGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
  ∀ (H : Type) [Group H] [TopologicalSpace H] (φ : G →* H),
    IsTopologicalGroup H → T2Space H → IsEmbedding (φ : G → H) →
    ∀ (s : ℕ → G) (y : H), Tendsto (fun n => φ (s n)) atTop (𝓝 y) → y ∈ range φ

/-- An abelian topological group belongs to class `𝒮` (closed subgroup of a product of countably
compact Hausdorff abelian groups). -/
abbrev IsInClassSAbelian (G : Type) [CommGroup G] [TopologicalSpace G] : Prop :=
  ∃ (ι : Type) (H : ι → Type) (_ : ∀ i, CommGroup (H i)) (_ : ∀ i, TopologicalSpace (H i)),
    (∀ i, IsTopologicalGroup (H i) ∧ T2Space (H i) ∧ CountablyCompactSpace (H i)) ∧
    ∃ φ : G →* (∀ i, H i), IsClosedEmbedding (φ : G → ∀ i, H i)

/-- A Hausdorff topological group `G` is *categorically compact* (`c`-compact). -/
abbrev IsCCompactGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
  ∀ (H : Type) [Group H] [TopologicalSpace H],
    IsTopologicalGroup H → T2Space H →
    ∀ F : Subgroup (G × H), IsClosed (F : Set (G × H)) →
      IsClosed (Prod.snd '' (F : Set (G × H)))

/-- A Hausdorff topological group `G` is *`h`-complete* if every Hausdorff continuous homomorphic
image of `G` is Raikov-complete. -/
abbrev IsHCompleteGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧
  ∀ (H : Type) [Group H] [TopologicalSpace H] (φ : G →* H),
    IsTopologicalGroup H → T2Space H → Continuous φ → Surjective φ → IsRaikovCompleteGroup H

/-- A group `G` is *solvable* (admits a finite subnormal series with abelian quotients). -/
abbrev IsSolvableGroup (G : Type) [Group G] : Prop :=
  ∃ (k : ℕ) (H : ℕ → Subgroup G),
    (∀ g : G, g ∈ H 0) ∧ (∀ g : G, g ∈ H k → g = 1) ∧
    ∀ i : ℕ, H (i + 1) ≤ H i ∧
      ∀ x ∈ H i, ∀ y ∈ H i, x * y * x⁻¹ * y⁻¹ ∈ H (i + 1)

/-- A subset `F ⊆ G` is *algebraic* (closed in Markov's Zariski topology `Z_G`). -/
abbrev IsAlgebraicSet {G : Type} [Group G] (F : Set G) : Prop :=
  ∃ ℱ : Set (Finset (List (G ⊕ Bool))),
    F = ⋂ S ∈ ℱ, ⋃ w ∈ S,
      {x : G | w.foldl (fun (acc : G) t =>
        acc * match t with
          | Sum.inl c => c
          | Sum.inr true => x
          | Sum.inr false => x⁻¹) 1 = 1}

/-- A subset `F ⊆ G` is *unconditionally closed* (closed in every Hausdorff group topology). -/
abbrev IsUnconditionallyClosed {G : Type} [Group G] (F : Set G) : Prop :=
  ∀ t : TopologicalSpace G, @IsTopologicalGroup G t _ → @T2Space G t → @IsClosed G t F

/-- The *Bohr topology* `G#` on a multiplicative abelian group `G`. -/
noncomputable abbrev bohrTopology (G : Type u) [CommGroup G] : TopologicalSpace G :=
  ⨅ χ : G →* Circle, TopologicalSpace.induced (χ : G → Circle) inferInstance

/-- The *Bohr topology* `G#` on an additive abelian group `G`. -/
noncomputable abbrev addBohrTopology (G : Type u) [AddCommGroup G] : TopologicalSpace G :=
  ⨅ χ : {f : G → Circle // ∀ x y : G, f (x + y) = f x * f y},
    TopologicalSpace.induced (χ.val : G → Circle) inferInstance

/-- `G` is algebraically isomorphic to the direct sum `V_{|ι|}^m = ⊕_{ι} ℤ/mℤ`. -/
abbrev IsCyclicDirectSum (ι : Type) (m : ℕ) (G : Type) [CommGroup G] : Prop :=
  ∃ φ : G →* (ι → Circle), Injective φ ∧
    range φ = {f : ι → Circle | (∀ i, f i ^ m = 1) ∧ {i : ι | f i ≠ 1}.Finite}

/-- `G` is algebraically isomorphic to `ℚ/ℤ` (the torsion subgroup of `Circle`). -/
abbrev IsRatModIntGroup (G : Type) [CommGroup G] : Prop :=
  ∃ φ : G →* Circle, Injective φ ∧ range φ = {z : Circle | ∃ n : ℕ, 0 < n ∧ z ^ n = 1}

/-- `G` is a free group on two generators (characterized by its universal property). -/
abbrev IsFreeGroupTwo (G : Type) [Group G] : Prop :=
  ∃ a b : G, ∀ (H : Type) [Group H] (x y : H), ∃! φ : G →* H, φ a = x ∧ φ b = y

/-- An `n × n` unitary complex matrix `A : Fin n → Fin n → ℂ`. -/
abbrev UnitaryMatrix (n : ℕ) : Type :=
  {A : Fin n → Fin n → ℂ // ∀ i j : Fin n,
    Finset.univ.sum (fun k : Fin n => A i k * star (A j k)) = if i = j then 1 else 0}

/-- Matrix product of two `n × n` complex matrices. -/
abbrev matMul {n : ℕ} (A B : Fin n → Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i j => Finset.univ.sum (fun k : Fin n => A i k * B k j)

/-- Identity `n × n` complex matrix. -/
abbrev matId (n : ℕ) : Fin n → Fin n → ℂ :=
  fun i j => if i = j then 1 else 0

/-- Continuous `n`-dimensional unitary representation of a topological group `G`, with the
compact-open topology inherited from `C(G, UnitaryMatrix n)`. -/
abbrev FinUnitaryRep (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) : Type :=
  {π : C(G, UnitaryMatrix n) //
    (π 1).val = matId n ∧ ∀ g h : G, (π (g * h)).val = matMul (π g).val (π h).val}

/-- A topological group `G` is *maximally almost periodic* (MAP) if continuous finite-dimensional
unitary representations separate points of `G`. -/
abbrev IsMAPGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (n : ℕ) (π : FinUnitaryRep G n), (π.val g).val ≠ matId n

/-- The *Chu quasi-dual* `G^{xx}` of a topological group `G`: continuous families `p_n` preserving
direct sums, tensor products, and unitary equivalence, with compact-open product topology. -/
abbrev ChuQuasiDual (G : Type) [Group G] [TopologicalSpace G] : Type :=
  {p : ∀ n : ℕ, C(FinUnitaryRep G n, UnitaryMatrix n) //
    (∀ (n : ℕ) (U : UnitaryMatrix n) (π₁ π₂ : FinUnitaryRep G n),
      (∀ g : G, matMul (π₂.val g).val U.val = matMul U.val (π₁.val g).val) →
      matMul (p n π₂).val U.val = matMul U.val (p n π₁).val) ∧
    (∀ (m n : ℕ) (e : Fin m ⊕ Fin n ≃ Fin (m + n))
      (π₁ : FinUnitaryRep G m) (π₂ : FinUnitaryRep G n) (π : FinUnitaryRep G (m + n)),
      (∀ g : G,
        (∀ i j : Fin m, (π.val g).val (e (Sum.inl i)) (e (Sum.inl j)) = (π₁.val g).val i j) ∧
        (∀ i j : Fin n, (π.val g).val (e (Sum.inr i)) (e (Sum.inr j)) = (π₂.val g).val i j) ∧
        (∀ (i : Fin m) (j : Fin n), (π.val g).val (e (Sum.inl i)) (e (Sum.inr j)) = 0) ∧
        (∀ (i : Fin n) (j : Fin m), (π.val g).val (e (Sum.inr i)) (e (Sum.inl j)) = 0)) →
      (∀ i j : Fin m, (p (m + n) π).val (e (Sum.inl i)) (e (Sum.inl j)) = (p m π₁).val i j) ∧
      (∀ i j : Fin n, (p (m + n) π).val (e (Sum.inr i)) (e (Sum.inr j)) = (p n π₂).val i j) ∧
      (∀ (i : Fin m) (j : Fin n), (p (m + n) π).val (e (Sum.inl i)) (e (Sum.inr j)) = 0) ∧
      (∀ (i : Fin n) (j : Fin m), (p (m + n) π).val (e (Sum.inr i)) (e (Sum.inl j)) = 0)) ∧
    (∀ (m n : ℕ) (e : Fin m × Fin n ≃ Fin (m * n))
      (π₁ : FinUnitaryRep G m) (π₂ : FinUnitaryRep G n) (π : FinUnitaryRep G (m * n)),
      (∀ (g : G) (a b : Fin m × Fin n),
        (π.val g).val (e a) (e b) = (π₁.val g).val a.1 b.1 * (π₂.val g).val a.2 b.2) →
      ∀ a b : Fin m × Fin n,
        (p (m * n) π).val (e a) (e b) = (p m π₁).val a.1 b.1 * (p n π₂).val a.2 b.2)}

/-- Surjective `ℝ`-linear isometries on a real normed space `V`, carrying the strong operator
topology as a subspace of `V → V`. -/
abbrev LinIsoOp (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type u :=
  {T : V → V // (∀ x y : V, T (x + y) = T x + T y) ∧
    (∀ (c : ℝ) (x : V), T (c • x) = c • T x) ∧ Bijective T ∧ ∀ x : V, ‖T x‖ = ‖x‖}

/-- Unitary operators on a complex inner product space `H`, carrying the strong operator
topology as a subspace of `H → H`. -/
abbrev UnitaryOp (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type u :=
  {T : H → H // (∀ x y : H, T (x + y) = T x + T y) ∧
    (∀ (c : ℂ) (x : H), T (c • x) = c • T x) ∧ Bijective T ∧ ∀ x : H, ‖T x‖ = ‖x‖}

/-- Weak-* topology on the continuous dual `V →L[ℝ] ℝ` of a real normed space `V`. -/
noncomputable abbrev weakStarTop (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    TopologicalSpace (V →L[ℝ] ℝ) :=
  ⨅ v : V, TopologicalSpace.induced (fun φ : V →L[ℝ] ℝ => φ v) inferInstance

/-- A real Banach space `V` is *reflexive* if evaluation `V → V**` is surjective. -/
abbrev IsReflexiveBanach (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  CompleteSpace V ∧ ∀ Φ : (V →L[ℝ] ℝ) →L[ℝ] ℝ, ∃ v : V, ∀ φ : V →L[ℝ] ℝ, Φ φ = φ v

/-- A real Banach space `V` is *Asplund* if every separable closed linear subspace has a
norm-separable continuous dual. -/
abbrev IsAsplundBanach (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  CompleteSpace V ∧
  ∀ W : Submodule ℝ V, IsClosed (W : Set V) → SeparableSpace W → SeparableSpace (W →L[ℝ] ℝ)

/-- Continuous isometric linear representation `h : G → LinIsoOp V`. -/
abbrev IsLinearIsoRep {G V : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (h : G → LinIsoOp V) : Prop :=
  Continuous h ∧ (∀ v : V, (h 1).val v = v) ∧
  ∀ g₁ g₂ : G, ∀ v : V, (h (g₁ * g₂)).val v = (h g₁).val ((h g₂).val v)

/-- Continuous unitary representation `h : G → UnitaryOp H`. -/
abbrev IsUnitaryRep {G H : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : G → UnitaryOp H) : Prop :=
  Continuous h ∧ (∀ v : H, (h 1).val v = v) ∧
  ∀ g₁ g₂ : G, ∀ v : H, (h (g₁ * g₂)).val v = (h g₁).val ((h g₂).val v)

/-- A Hausdorff topological group `G` is *reflexively representable* (`G ∈ Ref_r`). -/
abbrev IsReflexivelyRep (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (h : G → LinIsoOp V),
    IsReflexiveBanach V ∧ IsLinearIsoRep h ∧ IsEmbedding h

/-- A Hausdorff topological group `G` is *Asplund representable* (`G ∈ Asp_r`). -/
abbrev IsAsplundRep (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (h : G → LinIsoOp V),
    IsAsplundBanach V ∧ IsLinearIsoRep h ∧ IsEmbedding h

/-- A Hausdorff topological group `G` is *unitarily representable* (`G ∈ Hilb_r`). -/
abbrev IsUnitarilyRep (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (h : G → UnitaryOp H),
    CompleteSpace H ∧ IsUnitaryRep h ∧ IsEmbedding h

/-- A topological group `G` is *reflexively trivial* if every continuous linear isometric
representation on a reflexive Banach space is trivial. -/
abbrev IsReflexivelyTrivial (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (h : G → LinIsoOp V),
    IsReflexiveBanach V → IsLinearIsoRep h → ∀ g : G, ∀ v : V, (h g).val v = v

/-- A continuous left group action `act : G → X → X`. -/
abbrev IsGAction {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (act : G → X → X) : Prop :=
  Continuous (fun p : G × X => act p.1 p.2) ∧
  (∀ x : X, act 1 x = x) ∧
  (∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x))

/-- A `G`-space `(X, act)` is *`G`-Tychonoff* (`G`-compactifiable). -/
abbrev IsGTychonoff {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (act : G → X → X) : Prop :=
  IsGAction act ∧
  ∃ (Y : Type) (_ : TopologicalSpace Y) (actY : G → Y → Y) (e : X → Y),
    CompactSpace Y ∧ T2Space Y ∧ IsGAction actY ∧ IsEmbedding e ∧
    ∀ g x, e (act g x) = actY g (e x)

/-- A Hausdorff topological group `G` is a *`V`-group* (de Vries) if every Tychonoff `G`-space is
`G`-Tychonoff. -/
abbrev IsVGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (act : G → X → X),
    T35Space X → IsGAction act → IsGTychonoff act

/-- Bounded right-uniformly continuous real-valued function on a `G`-space (`f ∈ RUC_G(X)`). -/
abbrev IsRUCGFunc {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (act : G → X → X) (f : X → ℝ) : Prop :=
  Continuous f ∧ (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧
  ∀ ε : ℝ, 0 < ε → ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
    ∀ g ∈ U, ∀ x : X, |f (act g x) - f x| < ε

/-- Two subsets `A, B ⊆ X` are *`π`-disjoint* under an action `act : G → X → X`. -/
abbrev ArePiDisjoint {G X : Type} [Group G] [TopologicalSpace G]
    (act : G → X → X) (A B : Set X) : Prop :=
  ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
    Disjoint {y : X | ∃ g ∈ U, ∃ a ∈ A, act g a = y}
      {y : X | ∃ g ∈ U, ∃ b ∈ B, act g b = y}

/-- A `G`-space `(X, act)` is *`G`-normal* (equinormal) if `π`-disjoint closed sets are separated
by a function in `RUC_G(X)`. -/
abbrev IsGNormal {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (act : G → X → X) : Prop :=
  IsGAction act ∧ ∀ A B : Set X, IsClosed A → IsClosed B → ArePiDisjoint act A B →
    ∃ f : X → ℝ, IsRUCGFunc act f ∧ (∀ a ∈ A, f a = 0) ∧ (∀ b ∈ B, f b = 1)

/-- A `G`-space `(X, act)` is *weakly `G`-normal* if `π`-disjoint closed `G`-invariant subsets
are separated by a function in `RUC_G(X)`. -/
abbrev IsWeaklyGNormal {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (act : G → X → X) : Prop :=
  IsGAction act ∧ ∀ A B : Set X, IsClosed A → IsClosed B →
    (∀ g : G, ∀ a ∈ A, act g a ∈ A) → (∀ g : G, ∀ b ∈ B, act g b ∈ B) →
    ArePiDisjoint act A B →
    ∃ f : X → ℝ, IsRUCGFunc act f ∧ (∀ a ∈ A, f a = 0) ∧ (∀ b ∈ B, f b = 1)

/-- `(G, ι)` is the Markov free topological group `F(X)` of a Tychonoff space `X`. -/
abbrev IsMarkovFreeTopGroup (X : Type) [TopologicalSpace X]
    (G : Type) [Group G] [TopologicalSpace G] (ι : X → G) : Prop :=
  IsTopologicalGroup G ∧ T2Space G ∧ IsEmbedding ι ∧
  ∀ (H : Type) [Group H] [TopologicalSpace H],
    IsTopologicalGroup H → T2Space H → ∀ f : X → H, Continuous f →
      ∃! φ : G →* H, Continuous φ ∧ ∀ x : X, φ (ι x) = f x

/-- Two Tychonoff spaces `X` and `Y` are *`M`-equivalent* if their Markov free topological groups
are topologically isomorphic. -/
abbrev AreMEquivalent (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∀ (GX GY : Type) [Group GX] [Group GY] [TopologicalSpace GX] [TopologicalSpace GY]
    (ιX : X → GX) (ιY : Y → GY),
    IsMarkovFreeTopGroup X GX ιX → IsMarkovFreeTopGroup Y GY ιY →
    ∃ φ : GX ≃* GY, Continuous φ ∧ Continuous φ.symm

/-- A Hausdorff topological group `F` with a continuous `G`-action by automorphisms is the *free
topological `G`-group* `F_G(X)` on `(X, actX)` via `ι : X → F`. -/
abbrev IsFreeTopGGroup {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (actX : G → X → X) (F : Type) [Group F] [TopologicalSpace F]
    (actF : G → F → F) (ι : X → F) : Prop :=
  IsTopologicalGroup F ∧ T2Space F ∧ IsGAction actF ∧
  (∀ g a b, actF g (a * b) = actF g a * actF g b) ∧
  Continuous ι ∧ (∀ g x, ι (actX g x) = actF g (ι x)) ∧
  ∀ (H : Type) [Group H] [TopologicalSpace H] (actH : G → H → H) (f : X → H),
    IsTopologicalGroup H → T2Space H → IsGAction actH →
    (∀ g a b, actH g (a * b) = actH g a * actH g b) →
    Continuous f → (∀ g x, f (actX g x) = actH g (f x)) →
    ∃! φ : F →* H, Continuous φ ∧ (∀ g y, φ (actF g y) = actH g (φ y)) ∧
      ∀ x : X, φ (ι x) = f x

/-- A compact Hausdorff `G`-space `(X, act)` is *properly representable* on a real Banach space
`V`. -/
abbrev IsRepOnBanach {G X V : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (act : G → X → X) : Prop :=
  CompactSpace X ∧ T2Space X ∧ IsGAction act ∧
  ∃ (h : G → LinIsoOp V) (α : X → (V →L[ℝ] ℝ)),
    IsLinearIsoRep h ∧ @IsEmbedding X (V →L[ℝ] ℝ) _ (weakStarTop V) α ∧
    (∃ M : ℝ, ∀ x : X, ‖α x‖ ≤ M) ∧
    ∀ g x v, α (act g x) v = α x ((h g⁻¹).val v)

/-- A compact Hausdorff `G`-space `(X, act)` is an *Eberlein `G`-space* (reflexively
representable). -/
abbrev IsEberleinGSpace {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (act : G → X → X) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
    IsReflexiveBanach V ∧ IsRepOnBanach (V := V) act

/-- A compact Hausdorff `G`-space `(X, act)` is a *Radon--Nikodým `G`-space* (Asplund
representable). -/
abbrev IsRadonNikodymGSpace {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (act : G → X → X) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V),
    IsAsplundBanach V ∧ IsRepOnBanach (V := V) act

/-- A compact Hausdorff `G`-space `(X, act)` is *Hilbert representable*. -/
abbrev IsHilbertCompactGSpace {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (act : G → X → X) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
    CompleteSpace H ∧ IsRepOnBanach (V := H) act

/-- A topological group `G` is *amenable* if bounded right-uniformly continuous real functions
admit a left-invariant mean. -/
abbrev IsAmenableGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ μ : {f : G → ℝ // IsRightUnifCont f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M} → ℝ,
    (∀ f g h, (∀ x, h.val x = f.val x + g.val x) → μ h = μ f + μ g) ∧
    (∀ (c : ℝ) f h, (∀ x, h.val x = c * f.val x) → μ h = c * μ f) ∧
    (∀ f, (∀ x, 0 ≤ f.val x) → 0 ≤ μ f) ∧
    (∀ f, (∀ x, f.val x = 1) → μ f = 1) ∧
    ∀ (g : G) f h, (∀ x, h.val x = f.val (g⁻¹ * x)) → μ h = μ f

/-- A topological group `G` is *extremely amenable* (fixed point on compacta property). -/
abbrev IsExtremelyAmenable (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (act : G → X → X),
    CompactSpace X → T2Space X → Nonempty X → IsGAction act →
    ∃ x : X, ∀ g : G, act g x = x

/-- A metric space `U` is the *Urysohn universal metric space* (complete, separable, finitely
ultrahomogeneous, and universal for finite metric spaces). -/
abbrev IsUrysohnUniversal (U : Type) [MetricSpace U] : Prop :=
  CompleteSpace U ∧ SeparableSpace U ∧
  (∀ (F : Finset U) (f : F → U),
    (∀ a b : F, dist (f a) (f b) = dist a.val b.val) →
    ∃ φ : U → U, Bijective φ ∧ Isometry φ ∧ ∀ a : F, φ a.val = f a) ∧
  ∀ (M : Type) [MetricSpace M], Finite M → ∃ e : M → U, Isometry e

/-- A metric space `U` is the *Urysohn universal metric space of diameter `1`* (`U₁`). -/
abbrev IsUrysohnSphere (U : Type) [MetricSpace U] : Prop :=
  CompleteSpace U ∧ SeparableSpace U ∧ (∀ x y : U, dist x y ≤ 1) ∧
  (∀ (F : Finset U) (f : F → U),
    (∀ a b : F, dist (f a) (f b) = dist a.val b.val) →
    ∃ φ : U → U, Bijective φ ∧ Isometry φ ∧ ∀ a : F, φ a.val = f a) ∧
  ∀ (M : Type) [MetricSpace M], Finite M → (∀ x y : M, dist x y ≤ 1) → ∃ e : M → U, Isometry e

/-- A topological group `G` has *Kazhdan's property `(T)`* for strongly continuous unitary
representations. -/
abbrev HasKazhdanPropertyT (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G → UnitaryOp H),
    CompleteSpace H → IsUnitaryRep π →
    (∀ (K : Set G) (ε : ℝ), IsCompact K → 0 < ε →
      ∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ g ∈ K, ‖(π g).val ξ - ξ‖ < ε) →
    ∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ g : G, (π g).val ξ = ξ

/-- A topological group `G` has *Kirchberg's property* (Pestov): commuting finite subsets can be
approximated arbitrarily closely by commuting finite subsets generating relatively compact
subgroups. -/
abbrev HasKirchbergProperty (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (m n : ℕ) (a : Fin m → G) (b : Fin n → G),
    (∀ i j, a i * b j = b j * a i) →
    ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∃ (a' : Fin m → G) (b' : Fin n → G),
        (∀ i, (a i)⁻¹ * a' i ∈ U) ∧ (∀ j, (b j)⁻¹ * b' j ∈ U) ∧
        (∀ i j, a' i * b' j = b' j * a' i) ∧
        IsCompact (closure (Subgroup.closure (range a') : Set G)) ∧
        IsCompact (closure (Subgroup.closure (range b') : Set G))

/-- A subset `S` of a discrete group `G` is a *Sidon set* (`B(G)`-interpolation set): every
bounded `f : S → ℂ` is uniformly approximable on `S` by matrix coefficients of unitary
representations of `G`. -/
abbrev IsSidonSet {G : Type} [Group G] (S : Set G) : Prop :=
  ∀ f : S → ℂ, (∃ M : ℝ, ∀ s : S, ‖f s‖ ≤ M) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (π : G → UnitaryOp H) (ξ η : H),
        CompleteSpace H ∧
        (∀ v : H, (π 1).val v = v) ∧
        (∀ g h : G, ∀ v : H, (π (g * h)).val v = (π g).val ((π h).val v)) ∧
        ∀ s : S, ‖f s - inner ℂ ((π s.val).val ξ) η‖ < ε

/-- A subset `S` of an additive abelian group `G` is an *`I₀`-set* (interpolation set for almost
periodic functions / trigonometric polynomials on `G`). -/
abbrev IsI0Set {G : Type} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ f : S → ℂ, (∃ M : ℝ, ∀ s : S, ‖f s‖ ≤ M) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (k : ℕ) (c : Fin k → ℂ) (χ : Fin k → {φ : G → Circle // ∀ x y, φ (x + y) = φ x * φ y}),
        ∀ s : S, ‖f s - Finset.univ.sum (fun i : Fin k => c i * ((χ i).val s.val : ℂ))‖ < ε

/-- A subset `E ⊆ ℤ` is *`ε`-Kronecker* (with respect to the dual circle `Circle`). -/
abbrev IsEpsilonKronecker (ε : ℝ) (E : Set ℤ) : Prop :=
  ∀ φ : E → Circle, ∃ z : Circle, ∀ n : E, ‖((z ^ n.val : Circle) : ℂ) - (φ n : ℂ)‖ < ε

/-- A map `T : C(K, ℝ) → C(L, ℝ)` is a *bounded linear operator* for the supremum norm. -/
abbrev IsBoundedLinearCK {K : Type u} [TopologicalSpace K] {L : Type v} [TopologicalSpace L]
    (T : C(K, ℝ) → C(L, ℝ)) : Prop :=
  (∀ f g : C(K, ℝ), ∀ y : L,
    T ⟨fun x => f x + g x, f.continuous.add g.continuous⟩ y = T f y + T g y) ∧
  (∀ (c : ℝ) (f : C(K, ℝ)) (y : L),
    T ⟨fun x => c * f x, (continuous_const : Continuous fun _ : K => c).mul f.continuous⟩ y =
      c * T f y) ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : C(K, ℝ)) (r : ℝ), 0 ≤ r →
    (∀ x : K, |f x| ≤ r) → ∀ y : L, |T f y| ≤ M * r

/-- A map `T : C(K, ℝ) → C(L, ℝ)` is a *bounded linear isomorphic embedding*. -/
abbrev IsBoundedLinearEmbeddingCK {K : Type u} [TopologicalSpace K]
    {L : Type v} [TopologicalSpace L] (T : C(K, ℝ) → C(L, ℝ)) : Prop :=
  IsBoundedLinearCK T ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (f : C(K, ℝ)) (r : ℝ), 0 ≤ r →
      (∀ y : L, |T f y| ≤ r) → ∀ x : K, c * |f x| ≤ r

/-- Two compacta `K` and `L` have *Banach-isomorphic* continuous function spaces `C(K)` and
`C(L)`. -/
abbrev AreBanachIsomorphicCK (K : Type u) [TopologicalSpace K]
    (L : Type v) [TopologicalSpace L] : Prop :=
  ∃ (T : C(K, ℝ) → C(L, ℝ)) (S : C(L, ℝ) → C(K, ℝ)),
    IsBoundedLinearCK T ∧ IsBoundedLinearCK S ∧
    (∀ f : C(K, ℝ), S (T f) = f) ∧ (∀ g : C(L, ℝ), T (S g) = g)

/-- A compact Hausdorff space `K` has *Grothendieck `C(K)`* (`c₀` is not a Banach quotient of
`C(K)`). -/
abbrev IsGrothendieckCK (K : Type u) [TopologicalSpace K] : Prop :=
  ¬ ∃ T : C(K, ℝ) → C(OnePoint ℕ, ℝ), IsBoundedLinearCK T ∧ Surjective T

/-- A totally disconnected compact Hausdorff space `K` has the *Nikodým property* for `C(K)`. -/
abbrev IsNikodymCK (K : Type u) [TopologicalSpace K] : Prop :=
  ∀ μ : ℕ → (C(K, ℝ) →L[ℝ] ℝ),
    (∀ U : Set K, IsClopen U → ∀ f : C(K, ℝ),
      (∀ x : K, (x ∈ U → f x = 1) ∧ (x ∉ U → f x = 0)) →
      ∃ B : ℝ, ∀ n : ℕ, |μ n f| ≤ B) →
    ∃ M : ℝ, ∀ (n : ℕ) (f : C(K, ℝ)), (∀ x : K, |f x| ≤ 1) → |μ n f| ≤ M

/-- Minimum infinite weight of a compact Hausdorff space `K` whose `C(K)` is Grothendieck (`gr`). -/
noncomputable abbrev minGrothendieckWeight : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ (K : Type) (_ : TopologicalSpace K),
    CompactSpace K ∧ T2Space K ∧ Infinite K ∧ IsGrothendieckCK K ∧ topWeight K = κ}

/-- Minimum infinite weight of a totally disconnected compact Hausdorff space `K` with the
Nikodým property (`ni`). -/
noncomputable abbrev minNikodymWeight : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ (K : Type) (_ : TopologicalSpace K),
    CompactSpace K ∧ T2Space K ∧ TotallyDisconnectedSpace K ∧ Infinite K ∧
    IsNikodymCK K ∧ topWeight K = κ}

/-- Minimum infinite weight of a totally disconnected compact Hausdorff space `K` with the
Vitali--Hahn--Saks property (`vhs`, equivalently Grothendieck and Nikodým). -/
noncomputable abbrev minVhsWeight : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ (K : Type) (_ : TopologicalSpace K),
    CompactSpace K ∧ T2Space K ∧ TotallyDisconnectedSpace K ∧ Infinite K ∧
    IsGrothendieckCK K ∧ IsNikodymCK K ∧ topWeight K = κ}

/-! ### Chapter 38: Bouziad--Troallic, Uniform Structures of Topological Groups -/

/-- Bouziad--Troallic Question 6(a): injective topological groups are functionally balanced
[pearl-2007-open-problems-ii, Ch. 38, Question 6, p. 362; Type A (ZFC)].
Is every injective Hausdorff topological group functionally balanced (`FSIN`)? -/
def BouziadTroallicInjectiveGroupIsFsin : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    T2Space G → IsInjectiveGroup G → IsBoundedFSINGroup G

/-- Bouziad--Troallic Question 6(b): bounded topological groups are functionally balanced
[pearl-2007-open-problems-ii, Ch. 38, Question 6, p. 362; Type A (ZFC)].
Is every uniformly bounded Hausdorff topological group functionally balanced (`FSIN`)? -/
def BouziadTroallicBoundedGroupIsFsin : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    T2Space G → IsBoundedGroup G → IsBoundedFSINGroup G

/-! ### Chapter 39: Clementino--Hofmann, Special Classes of Continuous Maps -/

/-- Clementino--Hofmann Question 1: factorization of triquotient maps
[pearl-2007-open-problems-ii, Ch. 39, Question 1, p. 367; Type A (ZFC)].
Does every triquotient map between topological spaces belong to the smallest class of
continuous maps containing all open surjections, proper surjections, and retractions that is
closed under composition and transfinite inverse-limit composition? -/
def ClementinoHofmannTriquotientFactorization : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    IsTriquotientMap f →
    ∀ P : (∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B], (A → B) → Prop),
      (∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (g : A → B),
        Continuous g → IsOpenMap g → Surjective g → P A B g) →
      (∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (g : A → B),
        IsPerfectMap g → P A B g) →
      (∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B] (g : A → B),
        Continuous g → (∃ s : B → A, Continuous s ∧ ∀ b : B, g (s b) = b) → P A B g) →
      (∀ (A B C : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
        (g : A → B) (h : B → C), P A B g → P B C h → P A C (h ∘ g)) →
      (∀ (ι : Type) [LinearOrder ι] [WellFoundedLT ι]
        (Z : ι → Type) [∀ i, TopologicalSpace (Z i)]
        (π : ∀ i j, i ≤ j → Z j → Z i) (A : Type) [TopologicalSpace A] (p : ∀ i, A → Z i),
        (∀ i j (h : i ≤ j), Continuous (π i j h) ∧ P (Z j) (Z i) (π i j h)) →
        (∀ i, Continuous (p i)) →
        (∀ i j (h : i ≤ j) (a : A), π i j h (p j a) = p i a) →
        (∀ (W : Type) [TopologicalSpace W] (q : ∀ i, W → Z i),
          (∀ i, Continuous (q i)) → (∀ i j (h : i ≤ j) (w : W), π i j h (q j w) = q i w) →
          ∃! u : W → A, Continuous u ∧ ∀ i w, p i (u w) = q i w) →
        ∀ i₀ : ι, P A (Z i₀) (p i₀)) →
      P X Y f

/-- Clementino--Hofmann Question 7: `U`-3-surjective maps are effective descent maps
[pearl-2007-open-problems-ii, Ch. 39, Question 7, p. 372; Type A (ZFC)].
Is every `U`-3-surjective continuous map between topological spaces an effective descent map
(equivalently, `Conv`-3-surjective)? -/
def ClementinoHofmannUThreeSurjectiveIsEffectiveDescent : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    IsUThreeSurjective f → IsEffectiveDescentMap f

/-- Clementino--Hofmann Question 8: universally `U`-3-surjective maps are effective descent maps
[pearl-2007-open-problems-ii, Ch. 39, Question 8, p. 372; Type A (ZFC)].
If every topological pullback of a continuous map `f : X → Y` is `U`-3-surjective, must `f` be
an effective descent map? -/
def ClementinoHofmannUniversalUThreeSurjectiveIsEffectiveDescent : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    Continuous f →
    (∀ (Z : Type) [TopologicalSpace Z] (g : Z → Y), Continuous g →
      IsUThreeSurjective (fun p : {q : X × Z // f q.1 = g q.2} => p.val.2)) →
    IsEffectiveDescentMap f

/-- Clementino--Hofmann Question 9: `f` and `Conv(f)` discrete fibrations implies local
homeomorphism [pearl-2007-open-problems-ii, Ch. 39, Question 9, p. 372; Type A (ZFC)].
If `f : X → Y` is a continuous map such that both `f` and `Conv(f)` are discrete fibrations,
must `f` be a local homeomorphism? -/
def ClementinoHofmannConvDiscreteFibrationIsLocalHomeo : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    IsDiscreteFibration f → IsConvDiscreteFibration f → IsLocalHomeoMap f

/-- Clementino--Hofmann Question 12 (conjecture after Theorem 11): necessity of the
ultrafilter-splitting criterion for exponentiable approach spaces
[pearl-2007-open-problems-ii, Ch. 39, Question 12, p. 375; Type A (ZFC)].
Does every exponentiable approach space `(X, a)` satisfy the ultrafilter-splitting condition
of Theorem 11? -/
def ClementinoHofmannExponentiableApproachSpaceCriterion : Prop :=
  ∀ (X : Type) (a : Ultrafilter X → X → ENNReal),
    (∀ x : X, a (pure x) x = 0) →
    (∀ (Φ : Ultrafilter (Ultrafilter X)) (u m : Ultrafilter X) (x : X),
      (∀ s : Set X, s ∈ m ↔ {v : Ultrafilter X | s ∈ v} ∈ Φ) →
      (∀ (ε : ENNReal), 0 < ε →
        ∃ (c : ENNReal), (∀ s ∈ u, {v : Ultrafilter X | ∃ y ∈ s, a v y ≤ c} ∈ Φ) ∧
          a m x ≤ c + a u x + ε)) →
    (∀ (Y : Type) (b : Ultrafilter Y → Y → ENNReal),
      (∀ y : Y, b (pure y) y = 0) →
      ∀ (Z : Type) (c : Ultrafilter Z → Z → ENNReal),
        (∀ z : Z, c (pure z) z = 0) →
        ∀ (f : Y → Z), (∀ (v : Ultrafilter Y) (y : Y), c (v.map f) (f y) ≤ b v y) →
        (∀ (w : Ultrafilter Z) (z : Z),
          c w z = sInf {r : ENNReal | ∃ (v : Ultrafilter Y) (y : Y),
            v.map f = w ∧ f y = z ∧ b v y ≤ r}) →
        ∀ (w : Ultrafilter (X × Z)) (p : X × Z),
          max (a (w.map Prod.fst) p.1) (c (w.map Prod.snd) p.2) =
            sInf {r : ENNReal | ∃ (v : Ultrafilter (X × Y)) (q : X × Y),
              v.map (fun t => (t.1, f t.2)) = w ∧ q.1 = p.1 ∧ f q.2 = p.2 ∧
              max (a (v.map Prod.fst) q.1) (b (v.map Prod.snd) q.2) ≤ r}) →
    ∀ (Φ : Ultrafilter (Ultrafilter X)) (m : Ultrafilter X) (x : X) (γ₀ γ₁ : ENNReal),
      (∀ s : Set X, s ∈ m ↔ {v : Ultrafilter X | s ∈ v} ∈ Φ) →
      a m x < ⊤ → γ₁ + γ₀ = a m x →
      ∀ ε : ENNReal, 0 < ε →
        ∃ u : Ultrafilter X,
          (∀ s ∈ u, {v : Ultrafilter X | ∃ y ∈ s, a v y ≤ γ₁ + ε} ∈ Φ) ∧
          a u x ≤ γ₀ + ε

/-! ### Chapter 40: Comfort, Dense Subgroups of Compact Groups -/

/-- Comfort Question 2.4: countably compactable abelian group not `ω`-boundable in ZFC
[pearl-2007-open-problems-ii, Ch. 40, Question 2.4, p. 379; Type A (ZFC)].
Does there exist in ZFC an abelian group `G` admitting a countably compact Hausdorff group
topology that admits no `ω`-bounded Hausdorff group topology? -/
def ComfortCountablyCompactNotOmegaBoundedAbelianZFC : Prop :=
  ∃ (G : Type) (_ : CommGroup G),
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t) ∧
    ¬ ∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @IsOmegaBoundedSpace G t

/-- Comfort Question 4.1(b): strict pseudocompact refinement for non-abelian pseudocompact groups
[pearl-2007-open-problems-ii, Ch. 40, Question 4.1, p. 382; Type A (ZFC)].
Does every (not necessarily abelian) pseudocompact Hausdorff topological group of uncountable
weight admit a strictly finer pseudocompact Hausdorff group topology? -/
def ComfortNonAbelianPseudocompactStrictRefinement : Prop :=
  ∀ (G : Type) [Group G] [t : TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → PseudocompactSpace G → ℵ₀ < topWeight G →
    ∃ t' : TopologicalSpace G,
      t' < t ∧ @IsTopologicalGroup G t' _ ∧ @T2Space G t' ∧ @PseudocompactSpace G t'

/-- Comfort Question 5.3(a): binary product of two determined abelian groups
[pearl-2007-open-problems-ii, Ch. 40, Question 5.3, p. 383; Type A (ZFC)].
If `G` and `H` are determined Hausdorff abelian topological groups, must their direct product
`G × H` also be determined? -/
def ComfortProductOfTwoDeterminedGroupsDetermined : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H] [TopologicalSpace G] [TopologicalSpace H],
    IsDeterminedAbelianGroup G → IsDeterminedAbelianGroup H →
    IsDeterminedAbelianGroup (G × H)

/-- Comfort Question 5.5(a): cardinal weight threshold for determined compact abelian groups
[pearl-2007-open-problems-ii, Ch. 40, Question 5.5, p. 384; Type A (ZFC)].
Does there exist a cardinal `κ` such that a compact Hausdorff abelian topological group `G` is
determined if and only if `w(G) < κ`? -/
def ComfortDeterminedCompactAbelianWeightThreshold : Prop :=
  ∃ κ : Cardinal.{0}, ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → CompactSpace G →
    (IsDeterminedAbelianGroup G ↔ topWeight G < κ)

/-- Comfort Question 5.5(b): compact abelian group is determined iff `w(G) < non(𝒩)`
[pearl-2007-open-problems-ii, Ch. 40, Question 5.5, p. 384; Type A (ZFC)].
Is a compact Hausdorff abelian topological group `G` determined if and only if its weight is
strictly smaller than `non(𝒩)`? -/
def ComfortDeterminedCompactAbelianIffWeightLtNonNull : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → CompactSpace G →
    (IsDeterminedAbelianGroup G ↔ topWeight G < nonNullCardinal)

/-- Comfort Question 5.5(c): compact abelian group is determined iff metrizable (`w(G) < ℵ₁`)
[pearl-2007-open-problems-ii, Ch. 40, Question 5.5, p. 384; Type A (ZFC)].
Is every determined compact Hausdorff abelian topological group metrizable (equivalently, of
weight strictly below `ℵ₁`)? -/
def ComfortDeterminedCompactAbelianIffMetrizable : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → CompactSpace G →
    (IsDeterminedAbelianGroup G ↔ topWeight G < (ℵ₁ : Cardinal.{0}))

/-- Comfort Question 5.10(b): pseudocompact abelian group with `ed(G) < td(G)` in ZFC
[pearl-2007-open-problems-ii, Ch. 40, Question 5.10(b), p. 385; Type A (ZFC)].
Does there exist in ZFC a pseudocompact Hausdorff abelian topological group `G` whose essential
density `ed(G)` is strictly smaller than its total density `td(G)`? -/
def ComfortPseudocompactAbelianEdLtTdZFC : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ PseudocompactSpace G ∧
    ∃ H₀ : Subgroup G, Dense (H₀ : Set G) ∧
      (∀ N : Subgroup G, IsClosed (N : Set G) → Nontrivial N →
        ∃ x : G, x ∈ (H₀ : Set G) ∧ x ∈ (N : Set G) ∧ x ≠ 1) ∧
      ∀ H₁ : Subgroup G,
        (∀ N : Subgroup G, IsClosed (N : Set G) →
          (N : Set G) ⊆ closure ((H₁ : Set G) ∩ (N : Set G))) →
        #(H₀ : Set G) < #(H₁ : Set G)

/-! ### Chapter 41: Dikranjan--Shakhmatov, Structure Theory of Topological Groups -/

/-- Dikranjan--Shakhmatov Question 2: coincidence of `ind`, `Ind`, and `dim` for `σ`-compact
groups [pearl-2007-open-problems-ii, Ch. 41, Question 2, p. 389; Type A (ZFC)].
For every `σ`-compact Hausdorff topological group `G` and every `n : ℕ`, do `ind(G) ≤ n`,
`Ind(G) ≤ n`, and `dim(G) ≤ n` coincide? -/
def DikranjanShakhmatovSigmaCompactGroupIndEqDim : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] (n : ℕ),
    IsTopologicalGroup G → T2Space G → SigmaCompactSpace G →
    (SmallInductiveDimLe n G ↔ CozeroCoveringDimLe n G) ∧
    (LargeInductiveDimLe n G ↔ CozeroCoveringDimLe n G)

/-- Chasco / Dikranjan--Shakhmatov Question 3: coincidence of `ind`, `Ind`, and `dim` for
`k_ω`-groups [pearl-2007-open-problems-ii, Ch. 41, Question 3, p. 389; Type A (ZFC)].
If a Hausdorff topological group `G` is a `k_ω`-space, must `ind(G) = Ind(G) = dim(G)`? -/
def ChascoKOmegaGroupIndEqDim : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] (n : ℕ),
    IsTopologicalGroup G → T2Space G → IsKOmegaSpace G →
    (SmallInductiveDimLe n G ↔ CozeroCoveringDimLe n G) ∧
    (LargeInductiveDimLe n G ↔ CozeroCoveringDimLe n G)

/-- Arhangel'skii / Dikranjan--Shakhmatov Question 7 (`τ = ω`, non-abelian): universal
`n`-dimensional separable metrizable topological group
[pearl-2007-open-problems-ii, Ch. 41, Question 7, p. 390; Type A (ZFC)].
For every `n : ℕ`, does there exist a separable metrizable Hausdorff topological group `H` with
`dim(H) ≤ n` containing every separable metrizable Hausdorff topological group `G` with
`dim(G) ≤ n` as a topological subgroup? -/
def ArhangelskiiUniversalSeparableMetricGroupDimN : Prop :=
  ∀ n : ℕ, ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H),
    IsTopologicalGroup H ∧ T2Space H ∧ SeparableSpace H ∧ MetrizableSpace H ∧
    CoveringDimLe n H ∧
    ∀ (G : Type) [Group G] [TopologicalSpace G],
      IsTopologicalGroup G → T2Space G → SeparableSpace G → MetrizableSpace G →
      CoveringDimLe n G → ∃ φ : G →* H, IsEmbedding (φ : G → H)

/-- Dikranjan--Shakhmatov Question 7 (general weight `τ`): universal `n`-dimensional
topological group of weight `τ`
[pearl-2007-open-problems-ii, Ch. 41, Question 7, p. 390; Type A (ZFC)].
For every infinite cardinal `τ` and `n : ℕ`, does there exist a Hausdorff topological group `H`
with `dim(H) ≤ n` and `w(H) ≤ τ` containing every Hausdorff topological group `G` with
`dim(G) ≤ n` and `w(G) ≤ τ` as a topological subgroup? -/
def DikranjanShakhmatovUniversalGroupWeightTauDimN : Prop :=
  ∀ (τ : Cardinal.{0}) (n : ℕ), ℵ₀ ≤ τ →
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H),
      IsTopologicalGroup H ∧ T2Space H ∧ CozeroCoveringDimLe n H ∧ topWeight H ≤ τ ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G],
        IsTopologicalGroup G → T2Space G → CozeroCoveringDimLe n G → topWeight G ≤ τ →
        ∃ φ : G →* H, IsEmbedding (φ : G → H)

/-- Dikranjan--Shakhmatov Question 7 (abelian, general weight `τ`): universal `n`-dimensional
abelian topological group of weight `τ`
[pearl-2007-open-problems-ii, Ch. 41, Question 7, p. 390; Type A (ZFC)].
For every infinite cardinal `τ` and `n : ℕ`, does there exist a Hausdorff abelian topological
group `H` with `dim(H) ≤ n` and `w(H) ≤ τ` containing every Hausdorff abelian topological group
`G` with `dim(G) ≤ n` and `w(G) ≤ τ` as a topological subgroup? -/
def DikranjanShakhmatovUniversalAbelianGroupWeightTauDimN : Prop :=
  ∀ (τ : Cardinal.{0}) (n : ℕ), ℵ₀ ≤ τ →
    ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H),
      IsTopologicalGroup H ∧ T2Space H ∧ CozeroCoveringDimLe n H ∧ topWeight H ≤ τ ∧
      ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
        IsTopologicalGroup G → T2Space G → CozeroCoveringDimLe n G → topWeight G ≤ τ →
        ∃ φ : G →* H, IsEmbedding (φ : G → H)

/-- Dikranjan--Shakhmatov Problem 8: separable metrizable groups with small transfinite
inductive dimension `trind` [pearl-2007-open-problems-ii, Ch. 41, Problem 8, p. 390;
Type A (ZFC)]. Must every separable metrizable Hausdorff topological group having small
transfinite inductive dimension `trind(G)` be finite-dimensional? -/
def DikranjanShakhmatovSeparableMetricGroupTrindImpliesFiniteDim : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → SeparableSpace G → MetrizableSpace G →
    HasSmallTransfiniteInd G → ∃ n : ℕ, SmallInductiveDimLe n G

/-- Dikranjan--Shakhmatov Question 11: algebraic characterization of class `𝒞` via `PS` and `CC`
[pearl-2007-open-problems-ii, Ch. 41, Question 11, p. 391; Type A (ZFC)].
Does an abelian group `G` admit a countably compact Hausdorff group topology if and only if
`G` satisfies both `PS` and `CC`? -/
def DikranjanShakhmatovClassCIffPsAndCc : Prop :=
  ∀ (G : Type) [CommGroup G],
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t) ↔
    (SatisfiesPS G ∧ SatisfiesCC G)

/-- Dikranjan--Shakhmatov Question 12: algebraic characterization of class `𝒞` up to `2^𝔠` in
ZFC [pearl-2007-open-problems-ii, Ch. 41, Question 12, p. 391; Type A (ZFC)].
In ZFC, does an abelian group `G` of cardinality at most `2^𝔠` admit a countably compact
Hausdorff group topology if and only if `G` satisfies both `PS` and `CC`? -/
def DikranjanShakhmatovClassCSmallCardIffPsAndCcZFC : Prop :=
  ∀ (G : Type) [CommGroup G], #G ≤ (2 : Cardinal.{0}) ^ 𝔠 →
    ((∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t) ↔
    (SatisfiesPS G ∧ SatisfiesCC G))

/-- Dikranjan--Shakhmatov Question 14: closure of class `𝒞` under arbitrary products
[pearl-2007-open-problems-ii, Ch. 41, Question 14, p. 391; Type A (ZFC)].
If every abelian group `G i` in a family admits a countably compact Hausdorff group topology,
must their direct product `∀ i, G i` admit a countably compact Hausdorff group topology? -/
def DikranjanShakhmatovClassCClosedUnderArbitraryProducts : Prop :=
  ∀ (ι : Type) (G : ι → Type) [∀ i, CommGroup (G i)],
    (∀ i, ∃ t : TopologicalSpace (G i),
      @IsTopologicalGroup (G i) t _ ∧ @T2Space (G i) t ∧ @CountablyCompactSpace (G i) t) →
    ∃ t : TopologicalSpace (∀ i, G i),
      @IsTopologicalGroup (∀ i, G i) t _ ∧ @T2Space (∀ i, G i) t ∧
      @CountablyCompactSpace (∀ i, G i) t

/-- Dikranjan--Shakhmatov Question 15(i): product reflection cardinal for class `𝒞`
[pearl-2007-open-problems-ii, Ch. 41, Question 15(i), p. 391; Type A (ZFC)].
Does there exist a cardinal `τ` such that a product `∏_{i ∈ I} G_i` of abelian groups belongs
to `𝒞` whenever every subproduct over `J ⊆ I` of cardinality at most `τ` belongs to `𝒞`? -/
def DikranjanShakhmatovClassCProductReflectionCardinal : Prop :=
  ∃ τ : Cardinal.{0}, ∀ (ι : Type) (G : ι → Type) [∀ i, CommGroup (G i)],
    (∀ J : Set ι, #J ≤ τ →
      ∃ t : TopologicalSpace (∀ j : J, G j.val),
        @IsTopologicalGroup (∀ j : J, G j.val) t _ ∧ @T2Space (∀ j : J, G j.val) t ∧
        @CountablyCompactSpace (∀ j : J, G j.val) t) →
    ∃ t : TopologicalSpace (∀ i, G i),
      @IsTopologicalGroup (∀ i, G i) t _ ∧ @T2Space (∀ i, G i) t ∧
      @CountablyCompactSpace (∀ i, G i) t

/-- Dikranjan--Shakhmatov Question 15(ii): `2^𝔠`-subproduct reflection for class `𝒞`
[pearl-2007-open-problems-ii, Ch. 41, Question 15(ii), p. 391; Type A (ZFC)].
Does a product `∏_{i ∈ I} G_i` of abelian groups belong to `𝒞` whenever every subproduct of
at most `2^𝔠` factors belongs to `𝒞`? -/
def DikranjanShakhmatovClassCProductReflectionExpC : Prop :=
  ∀ (ι : Type) (G : ι → Type) [∀ i, CommGroup (G i)],
    (∀ J : Set ι, #J ≤ (2 : Cardinal.{0}) ^ 𝔠 →
      ∃ t : TopologicalSpace (∀ j : J, G j.val),
        @IsTopologicalGroup (∀ j : J, G j.val) t _ ∧ @T2Space (∀ j : J, G j.val) t ∧
        @CountablyCompactSpace (∀ j : J, G j.val) t) →
    ∃ t : TopologicalSpace (∀ i, G i),
      @IsTopologicalGroup (∀ i, G i) t _ ∧ @T2Space (∀ i, G i) t ∧
      @CountablyCompactSpace (∀ i, G i) t

/-- Dikranjan--Shakhmatov Problem 17(i): ZFC group in `𝒞` whose divisible part is not in `𝒞`
[pearl-2007-open-problems-ii, Ch. 41, Problem 17(i), p. 392; Type A (ZFC)].
Does there exist in ZFC an abelian group `G ∈ 𝒞` whose maximal divisible subgroup `D(G)` does
not admit a countably compact Hausdorff group topology? -/
def DikranjanShakhmatovDivisiblePartNotInClassCZFC : Prop :=
  ∃ (G : Type) (_ : CommGroup G),
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t) ∧
    ∃ D : Subgroup G, IsMaxDivisibleSubgroup D ∧
      ¬ ∃ t : TopologicalSpace D,
        @IsTopologicalGroup D t _ ∧ @T2Space D t ∧ @CountablyCompactSpace D t

/-- Dikranjan--Shakhmatov Problem 17(ii): ZFC group in `𝒞` whose reduced part is not in `𝒞`
[pearl-2007-open-problems-ii, Ch. 41, Problem 17(ii), p. 392; Type A (ZFC)].
Does there exist in ZFC an abelian group `H ∈ 𝒞` whose reduced part `R(H) ≃ H / D(H)` does
not admit a countably compact Hausdorff group topology? -/
def DikranjanShakhmatovReducedPartNotInClassCZFC : Prop :=
  ∃ (H : Type) (_ : CommGroup H),
    (∃ t : TopologicalSpace H,
      @IsTopologicalGroup H t _ ∧ @T2Space H t ∧ @CountablyCompactSpace H t) ∧
    ∃ (D : Subgroup H) (R : Type) (_ : CommGroup R) (φ : H →* R),
      IsMaxDivisibleSubgroup D ∧ Surjective φ ∧ (∀ h : H, φ h = 1 ↔ h ∈ D) ∧
      ¬ ∃ t : TopologicalSpace R,
        @IsTopologicalGroup R t _ ∧ @T2Space R t ∧ @CountablyCompactSpace R t

/-- Dikranjan--Shakhmatov Question 18(i): either `D(G)` or `R(G)` belongs to `𝒞`
[pearl-2007-open-problems-ii, Ch. 41, Question 18(i), p. 392; Type A (ZFC)].
For every abelian group `G ∈ 𝒞`, must either its divisible part `D(G)` or its reduced part
`R(G)` belong to `𝒞`? -/
def DikranjanShakhmatovDivisibleOrReducedInClassC : Prop :=
  ∀ (G : Type) [CommGroup G],
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t) →
    ∀ (D : Subgroup G) (R : Type) [CommGroup R] (φ : G →* R),
      IsMaxDivisibleSubgroup D → Surjective φ → (∀ g : G, φ g = 1 ↔ g ∈ D) →
      (∃ t : TopologicalSpace D,
        @IsTopologicalGroup D t _ ∧ @T2Space D t ∧ @CountablyCompactSpace D t) ∨
      (∃ t : TopologicalSpace R,
        @IsTopologicalGroup R t _ ∧ @T2Space R t ∧ @CountablyCompactSpace R t)

/-- Dikranjan--Shakhmatov Question 18(ii): either `D(G)` or `R(G)` belongs to class `P`
[pearl-2007-open-problems-ii, Ch. 41, Question 18(ii), p. 392; Type A (ZFC)].
For every abelian group `G ∈ 𝒞`, must either its divisible part `D(G)` or its reduced part
`R(G)` admit a pseudocompact Hausdorff group topology? -/
def DikranjanShakhmatovDivisibleOrReducedInClassP : Prop :=
  ∀ (G : Type) [CommGroup G],
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t) →
    ∀ (D : Subgroup G) (R : Type) [CommGroup R] (φ : G →* R),
      IsMaxDivisibleSubgroup D → Surjective φ → (∀ g : G, φ g = 1 ↔ g ∈ D) →
      (∃ t : TopologicalSpace D,
        @IsTopologicalGroup D t _ ∧ @T2Space D t ∧ @PseudocompactSpace D t) ∨
      (∃ t : TopologicalSpace R,
        @IsTopologicalGroup R t _ ∧ @T2Space R t ∧ @PseudocompactSpace R t)

/-- Dikranjan--Shakhmatov Problem 21(ii): algebraic characterization of separable countably
compact abelian groups in ZFC
[pearl-2007-open-problems-ii, Ch. 41, Problem 21(ii), p. 393; Type A (ZFC)].
In ZFC, does an abelian group `G` admit a separable countably compact Hausdorff group topology
if and only if `#G ≤ 2^𝔠` and `G` satisfies both `PS` and `CC`? -/
def DikranjanShakhmatovSeparableCCAbelianIffPsAndCcZFC : Prop :=
  ∀ (G : Type) [CommGroup G],
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @SeparableSpace G t ∧
      @CountablyCompactSpace G t) ↔
    (#G ≤ (2 : Cardinal.{0}) ^ 𝔠 ∧ SatisfiesPS G ∧ SatisfiesCC G)

/-- Dikranjan--Shakhmatov Question 24 (pseudocompact part): pseudocompact topology with a
nontrivial convergent sequence
[pearl-2007-open-problems-ii, Ch. 41, Question 24, p. 393; Type A (ZFC)].
If an infinite group `G` admits a pseudocompact Hausdorff group topology, must `G` also admit
a pseudocompact Hausdorff group topology containing a nontrivial convergent sequence? -/
def DikranjanShakhmatovPseudocompactGroupHasTopologyWithConvSeq : Prop :=
  ∀ (G : Type) [Group G], Infinite G →
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @PseudocompactSpace G t) →
    ∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @PseudocompactSpace G t ∧
      @HasNontrivialConvergentSequence G t

/-- Dikranjan--Shakhmatov Question 25(i): pseudocompact abelian groups admit a pseudocompact
topology without nontrivial convergent sequences
[pearl-2007-open-problems-ii, Ch. 41, Question 25(i), p. 393; Type A (ZFC)].
Does every abelian group admitting a pseudocompact Hausdorff group topology also admit a
pseudocompact Hausdorff group topology with no nontrivial convergent sequences? -/
def DikranjanShakhmatovPseudocompactAbelianHasTopologyNoConvSeq : Prop :=
  ∀ (G : Type) [CommGroup G],
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @PseudocompactSpace G t) →
    ∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @PseudocompactSpace G t ∧
      ¬ @HasNontrivialConvergentSequence G t

/-- Dikranjan--Shakhmatov Question 25(ii): countably compact abelian groups admit a countably
compact topology without nontrivial convergent sequences
[pearl-2007-open-problems-ii, Ch. 41, Question 25(ii), p. 394; Type A (ZFC)].
Does every abelian group admitting a countably compact Hausdorff group topology also admit a
countably compact Hausdorff group topology with no nontrivial convergent sequences? -/
def DikranjanShakhmatovCCAbelianHasTopologyNoConvSeq : Prop :=
  ∀ (G : Type) [CommGroup G],
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t) →
    ∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t ∧
      ¬ @HasNontrivialConvergentSequence G t

/-- Dikranjan--Shakhmatov Question 27(i): dense pseudocompact subgroups without convergent
sequences versus without infinite compact subsets
[pearl-2007-open-problems-ii, Ch. 41, Question 27(i), p. 394; Type A (ZFC)].
If a compact Hausdorff abelian group `K` has a proper dense pseudocompact subgroup without
nontrivial convergent sequences, must `K` have a proper dense pseudocompact subgroup all of
whose compact subsets are finite? -/
def DikranjanShakhmatovCompactAbelianDensePseudocompactNoConvSeqVsCompact : Prop :=
  ∀ (K : Type) [CommGroup K] [TopologicalSpace K],
    IsTopologicalGroup K → T2Space K → CompactSpace K →
    (∃ H : Subgroup K, (H : Set K) ≠ univ ∧ Dense (H : Set K) ∧
      PseudocompactSpace (H : Set K) ∧ ¬ HasNontrivialConvergentSequence (H : Set K)) →
    ∃ H : Subgroup K, (H : Set K) ≠ univ ∧ Dense (H : Set K) ∧
      PseudocompactSpace (H : Set K) ∧ ∀ C : Set (H : Set K), IsCompact C → C.Finite

/-- Dikranjan--Shakhmatov Question 29(i): precompact sequentially complete abelian groups in `𝒮`
[pearl-2007-open-problems-ii, Ch. 41, Question 29(i), p. 395; Type A (ZFC)].
Does every precompact sequentially complete Hausdorff abelian topological group belong to `𝒮`
(the class of closed subgroups of products of countably compact Hausdorff abelian groups)? -/
def DikranjanShakhmatovPrecompactSeqCompleteInClassS : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsPrecompactGroup G → T2Space G → IsSeqCompleteGroup G → IsInClassSAbelian G

/-- Dikranjan--Shakhmatov Question 29(ii): precompact sequentially complete abelian groups of
cardinality `≤ 𝔠` in `𝒮`
[pearl-2007-open-problems-ii, Ch. 41, Question 29(ii), p. 395; Type A (ZFC)].
Does every precompact sequentially complete Hausdorff abelian topological group of cardinality
at most `𝔠` belong to `𝒮`? -/
def DikranjanShakhmatovPrecompactSeqCompleteCardLeCInClassS : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsPrecompactGroup G → T2Space G → IsSeqCompleteGroup G → #G ≤ 𝔠 → IsInClassSAbelian G

/-- Dikranjan--Shakhmatov Question 30(i): precompact abelian groups as quotients of `𝒮`
[pearl-2007-open-problems-ii, Ch. 41, Question 30(i), p. 395; Type A (ZFC)].
Is every precompact Hausdorff abelian topological group a topological quotient (continuous
open homomorphic image) of some group in `𝒮`? -/
def DikranjanShakhmatovPrecompactAbelianQuotientOfClassS : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsPrecompactGroup G → T2Space G →
    ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (φ : H →* G),
      IsTopologicalGroup H ∧ T2Space H ∧ IsInClassSAbelian H ∧
      Continuous φ ∧ IsOpenMap φ ∧ Surjective φ

/-- Dikranjan--Shakhmatov Question 30(ii): precompact abelian groups as continuous homomorphic
images of `𝒮` [pearl-2007-open-problems-ii, Ch. 41, Question 30(ii), p. 395; Type A (ZFC)].
Is every precompact Hausdorff abelian topological group a continuous homomorphic image of some
group in `𝒮`? -/
def DikranjanShakhmatovPrecompactAbelianHomImageOfClassS : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsPrecompactGroup G → T2Space G →
    ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (φ : H →* G),
      IsTopologicalGroup H ∧ T2Space H ∧ IsInClassSAbelian H ∧ Continuous φ ∧ Surjective φ

/-- Dikranjan--Shakhmatov Question 30(iii): precompact abelian groups as continuous isomorphic
images of `𝒮` [pearl-2007-open-problems-ii, Ch. 41, Question 30(iii), p. 395; Type A (ZFC)].
Is every precompact Hausdorff abelian topological group a continuous bijective homomorphic
image of some group in `𝒮`? -/
def DikranjanShakhmatovPrecompactAbelianBijectiveImageOfClassS : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsPrecompactGroup G → T2Space G →
    ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (φ : H →* G),
      IsTopologicalGroup H ∧ T2Space H ∧ IsInClassSAbelian H ∧ Continuous φ ∧ Bijective φ

/-- Dikranjan--Shakhmatov Question 33: convergent sequences in nondiscrete `c`-compact groups
[pearl-2007-open-problems-ii, Ch. 41, Question 33, p. 395; Type A (ZFC)].
Must every nondiscrete categorically compact (`c`-compact) Hausdorff topological group contain
a nontrivial convergent sequence? -/
def DikranjanShakhmatovNondiscreteCCompactHasConvSeq : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsCCompactGroup G → ¬ DiscreteTopology G → HasNontrivialConvergentSequence G

/-- Dikranjan--Shakhmatov Question 36: solvable `h`-complete groups are `c`-compact
[pearl-2007-open-problems-ii, Ch. 41, Question 36, p. 396; Type A (ZFC)].
Is every solvable `h`-complete Hausdorff topological group categorically compact (`c`-compact)? -/
def DikranjanShakhmatovSolvableHCompleteIsCCompact : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsSolvableGroup G → IsHCompleteGroup G → IsCCompactGroup G

/-- Dikranjan--Shakhmatov Question 40(ii): closure of class `ℳ` (`Z_G = M_G`) under finite
direct products [pearl-2007-open-problems-ii, Ch. 41, Question 40(ii), p. 397; Type A (ZFC)].
If `G` and `H` both satisfy `Z_G = M_G` and `Z_H = M_H`, must `G × H` satisfy
`Z_{G × H} = M_{G × H}`? -/
def DikranjanShakhmatovClassMClosedUnderFiniteProducts : Prop :=
  ∀ (G H : Type) [Group G] [Group H],
    (∀ F : Set G, IsUnconditionallyClosed F → IsAlgebraicSet F) →
    (∀ F : Set H, IsUnconditionallyClosed F → IsAlgebraicSet F) →
    ∀ F : Set (G × H), IsUnconditionallyClosed F → IsAlgebraicSet F

/-- Dikranjan--Shakhmatov Question 41(ii): group of cardinality `𝔠` with `Z_G ≠ M_G` in ZFC
[pearl-2007-open-problems-ii, Ch. 41, Question 41(ii), p. 397; Type A (ZFC)].
Does there exist in ZFC a group `G` of cardinality `𝔠` having an unconditionally closed subset
that is not algebraic (`Z_G ≠ M_G`)? -/
def DikranjanShakhmatovMinCardZariskiNeqMarkovIsC : Prop :=
  ∃ (G : Type) (_ : Group G) (F : Set G),
    #G = 𝔠 ∧ IsUnconditionallyClosed F ∧ ¬ IsAlgebraicSet F

/-- Dikranjan--Shakhmatov Question 41(iii): group of cardinality `ℵ₁` with `Z_G ≠ M_G` in ZFC
[pearl-2007-open-problems-ii, Ch. 41, Question 41(iii), p. 397; Type A (ZFC)].
Does there exist in ZFC a group `G` of cardinality `ℵ₁` having an unconditionally closed subset
that is not algebraic (`Z_G ≠ M_G`)? -/
def DikranjanShakhmatovMinCardZariskiNeqMarkovIsAlephOne : Prop :=
  ∃ (G : Type) (_ : Group G) (F : Set G),
    #G = (ℵ₁ : Cardinal.{0}) ∧ IsUnconditionallyClosed F ∧ ¬ IsAlgebraicSet F

/-- Dikranjan--Shakhmatov Question 43: realizing precompact Markov closures of countable families
[pearl-2007-open-problems-ii, Ch. 41, Question 43, p. 398; Type A (ZFC)].
For every group `G` of cardinality at most `2^𝔠` admitting a precompact Hausdorff group
topology and every countable family `ℰ` of subsets of `G`, is there a precompact Hausdorff
group topology realizing the `P_G`-closure of every `E ∈ ℰ`? -/
def DikranjanShakhmatovRealisingPrecompactMarkovClosuresCountable : Prop :=
  ∀ (G : Type) [Group G], #G ≤ (2 : Cardinal.{0}) ^ 𝔠 →
    (∃ t₀ : TopologicalSpace G, @IsPrecompactGroup G _ t₀ ∧ @T2Space G t₀) →
    ∀ ℰ : Set (Set G), ℰ.Countable →
    ∃ t : TopologicalSpace G, @IsPrecompactGroup G _ t ∧ @T2Space G t ∧
      ∀ A ∈ ℰ, @closure G t A =
        ⋂₀ {F : Set G | A ⊆ F ∧
          ∀ t' : TopologicalSpace G, @IsPrecompactGroup G _ t' → @T2Space G t' →
            @IsClosed G t' F}

/-- Dikranjan--Shakhmatov Problem 44: realizing Markov--Zariski closures for families of size
`< 2^{|G|}` in abelian groups
[pearl-2007-open-problems-ii, Ch. 41, Problem 44, p. 398; Type A (ZFC)].
For an abelian group `G` with `#G ≤ 2^𝔠` and a family `ℰ` of subsets with `#ℰ < 2^{#G}`, does
there exist a precompact Hausdorff group topology realizing the `T_G`-closure of every
`E ∈ ℰ`? -/
def DikranjanShakhmatovRealisingAbelianZariskiClosuresLargeFamily : Prop :=
  ∀ (G : Type) [CommGroup G], #G ≤ (2 : Cardinal.{0}) ^ 𝔠 →
    ∀ ℰ : Set (Set G), #ℰ < (2 : Cardinal.{0}) ^ #G →
    ∃ t : TopologicalSpace G, @IsPrecompactGroup G _ t ∧ @T2Space G t ∧
      ∀ A ∈ ℰ, @closure G t A =
        ⋂₀ {F : Set G | A ⊆ F ∧ IsAlgebraicSet F}

/-- Dikranjan--Shakhmatov Question 45(i): potential density of Zariski-dense subsets in abelian
groups [pearl-2007-open-problems-ii, Ch. 41, Question 45(i), p. 399; Type A (ZFC)].
If `G` is an abelian group and `S ⊆ G` is an infinite Zariski-dense subset with
`#G ≤ 2^(2^#S)`, does `G` admit a Hausdorff group topology in which `S` is dense? -/
def DikranjanShakhmatovPotentialDensityAbelian : Prop :=
  ∀ (G : Type) [CommGroup G] (S : Set G), S.Infinite →
    #G ≤ (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ #S) →
    (∀ F : Set G, IsAlgebraicSet F → S ⊆ F → F = univ) →
    ∃ t : TopologicalSpace G, @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @Dense G t S

/-- Dikranjan--Shakhmatov Question 46: Bohr embedding of `(V_{ω₁}^4)#` into
`(V_{ω₁}^2 × V_ω^4)#` [pearl-2007-open-problems-ii, Ch. 41, Question 46, p. 400;
Type A (ZFC)]. Can `(V_{ω₁}^4)#` be homeomorphically embedded into `(V_{ω₁}^2 × V_ω^4)#`? -/
def DikranjanShakhmatovBohrEmbedVOmegaOneFour : Prop :=
  ∀ (I : Type), #I = (ℵ₁ : Cardinal.{0}) →
    ∀ (G H₁ H₂ : Type) [CommGroup G] [CommGroup H₁] [CommGroup H₂],
      IsCyclicDirectSum I 4 G → IsCyclicDirectSum I 2 H₁ → IsCyclicDirectSum ℕ 4 H₂ →
      ∃ e : G → H₁ × H₂, @IsEmbedding G (H₁ × H₂) (bohrTopology G) (bohrTopology (H₁ × H₂)) e

/-- Dikranjan--Shakhmatov Question 47: weak Bohr-homeomorphism of `V_κ^{p^s}` and
`V_κ^p × V_ω^{p^s}` [pearl-2007-open-problems-ii, Ch. 41, Question 47, p. 400; Type A (ZFC)].
For every infinite cardinal `κ`, prime `p`, and integer `s > 1`, are `V_κ^{p^s}` and
`V_κ^p × V_ω^{p^s}` weakly Bohr-homeomorphic (each embeds into the other's Bohr topology)? -/
def DikranjanShakhmatovWeaklyBohrHomeoPrimePowerDirectSums : Prop :=
  ∀ (I : Type) (p s : ℕ), Infinite I → Nat.Prime p → 1 < s →
    ∀ (G H₁ H₂ : Type) [CommGroup G] [CommGroup H₁] [CommGroup H₂],
      IsCyclicDirectSum I (p ^ s) G → IsCyclicDirectSum I p H₁ →
      IsCyclicDirectSum ℕ (p ^ s) H₂ →
      (∃ e : G → H₁ × H₂,
        @IsEmbedding G (H₁ × H₂) (bohrTopology G) (bohrTopology (H₁ × H₂)) e) ∧
      (∃ f : H₁ × H₂ → G,
        @IsEmbedding (H₁ × H₂) G (bohrTopology (H₁ × H₂)) (bohrTopology G) f)

/-- Dikranjan--Shakhmatov Question 48: cardinal obstruction to Bohr embeddings of prime-power
direct sums [pearl-2007-open-problems-ii, Ch. 41, Question 48, p. 401; Type A (ZFC)].
If `p` is prime, `k > 1`, `I` and `J` are infinite, and `(V_{|I|}^{p^k})#` embeds
homeomorphically into `(V_{|I|}^{p^{k-1}} × V_{|J|}^{p^k})#`, must `#I ≤ #J`? -/
def DikranjanShakhmatovBohrEmbedPrimePowerCardinalInequality : Prop :=
  ∀ (I J : Type) (p k : ℕ), Infinite I → Infinite J → Nat.Prime p → 1 < k →
    ∀ (G H₁ H₂ : Type) [CommGroup G] [CommGroup H₁] [CommGroup H₂],
      IsCyclicDirectSum I (p ^ k) G → IsCyclicDirectSum I (p ^ (k - 1)) H₁ →
      IsCyclicDirectSum J (p ^ k) H₂ →
      (∃ e : G → H₁ × H₂,
        @IsEmbedding G (H₁ × H₂) (bohrTopology G) (bohrTopology (H₁ × H₂)) e) →
      #I ≤ #J

/-- Dikranjan--Shakhmatov Question 49(i): Bohr homeomorphism of `V_ω^4` and `V_ω^2 × V_ω^4`
[pearl-2007-open-problems-ii, Ch. 41, Question 49(i), p. 401; Type A (ZFC)].
Are the countable bounded abelian groups `V_ω^4` and `V_ω^2 × V_ω^4` Bohr-homeomorphic? -/
def DikranjanShakhmatovBohrHomeoVOmegaFour : Prop :=
  ∀ (G H₁ H₂ : Type) [CommGroup G] [CommGroup H₁] [CommGroup H₂],
    IsCyclicDirectSum ℕ 4 G → IsCyclicDirectSum ℕ 2 H₁ → IsCyclicDirectSum ℕ 4 H₂ →
    Nonempty (@Homeomorph G (H₁ × H₂) (bohrTopology G) (bohrTopology (H₁ × H₂)))

/-- Dikranjan--Shakhmatov Question 49(ii): weakly Bohr-homeomorphic bounded abelian groups are
Bohr-homeomorphic [pearl-2007-open-problems-ii, Ch. 41, Question 49(ii), p. 401; Type A (ZFC)].
If `G` and `H` are bounded-exponent abelian groups whose Bohr topologies embed into each
other, must `G#` and `H#` be homeomorphic? -/
def DikranjanShakhmatovWeaklyBohrHomeoBoundedImpliesBohrHomeo : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H],
    (∃ m : ℕ, 0 < m ∧ ∀ g : G, g ^ m = 1) →
    (∃ n : ℕ, 0 < n ∧ ∀ h : H, h ^ n = 1) →
    (∃ e : G → H, @IsEmbedding G H (bohrTopology G) (bohrTopology H) e) →
    (∃ f : H → G, @IsEmbedding H G (bohrTopology H) (bohrTopology G) f) →
    Nonempty (@Homeomorph G H (bohrTopology G) (bohrTopology H))

/-- Dikranjan--Shakhmatov Question 50: Bohr embedding of bounded abelian groups yields a
finite-index algebraic embedding
[pearl-2007-open-problems-ii, Ch. 41, Question 50, p. 401; Type A (ZFC)].
If `G` and `H` are bounded-exponent abelian groups and `G#` embeds homeomorphically into `H#`,
must `G` have a finite-index subgroup that algebraically embeds into `H`? -/
def DikranjanShakhmatovBohrEmbedBoundedImpliesFiniteIndexAlgEmbed : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H],
    (∃ m : ℕ, 0 < m ∧ ∀ g : G, g ^ m = 1) →
    (∃ n : ℕ, 0 < n ∧ ∀ h : H, h ^ n = 1) →
    (∃ e : G → H, @IsEmbedding G H (bohrTopology G) (bohrTopology H) e) →
    ∃ K : Subgroup G, (∃ F : Finset G, ⋃ g ∈ F, (fun x => g * x) '' (K : Set G) = univ) ∧
      ∃ φ : K →* H, Injective φ

/-- Dikranjan--Shakhmatov Question 52(i): weak Bohr-homeomorphism of `ℤ` and `ℚ`
[pearl-2007-open-problems-ii, Ch. 41, Question 52(i), p. 401; Type A (ZFC)].
Are `ℤ` and `ℚ` weakly Bohr-homeomorphic (i.e., does `ℚ#` embed homeomorphically into `ℤ#`,
since `ℤ#` already embeds into `ℚ#`)? -/
def DikranjanShakhmatovIntAndRatWeaklyBohrHomeo : Prop :=
  (∃ e : ℤ → ℚ, @IsEmbedding ℤ ℚ (addBohrTopology ℤ) (addBohrTopology ℚ) e) ∧
  (∃ f : ℚ → ℤ, @IsEmbedding ℚ ℤ (addBohrTopology ℚ) (addBohrTopology ℤ) f)

/-- Dikranjan--Shakhmatov Question 52(ii) (weak): weak Bohr-homeomorphism of `ℤ` and `ℚ/ℤ`
[pearl-2007-open-problems-ii, Ch. 41, Question 52(ii), p. 401; Type A (ZFC)].
Are `ℤ` and `ℚ/ℤ` weakly Bohr-homeomorphic? -/
def DikranjanShakhmatovIntAndRatModIntWeaklyBohrHomeo : Prop :=
  ∀ (Q : Type) [CommGroup Q], IsRatModIntGroup Q →
    (∃ e : ℤ → Q, @IsEmbedding ℤ Q (addBohrTopology ℤ) (bohrTopology Q) e) ∧
    (∃ f : Q → ℤ, @IsEmbedding Q ℤ (bohrTopology Q) (addBohrTopology ℤ) f)

/-- Dikranjan--Shakhmatov Question 52(ii) (strong): Bohr homeomorphism of `ℤ` and `ℚ/ℤ`
[pearl-2007-open-problems-ii, Ch. 41, Question 52(ii), p. 401; Type A (ZFC)].
Are `ℤ#` and `(ℚ/ℤ)#` homeomorphic? -/
def DikranjanShakhmatovIntAndRatModIntBohrHomeo : Prop :=
  ∀ (Q : Type) [CommGroup Q], IsRatModIntGroup Q →
    Nonempty (@Homeomorph ℤ Q (addBohrTopology ℤ) (bohrTopology Q))

/-- Dikranjan--Shakhmatov Question 56: transversal group topology passes to compact-kernel
quotients [pearl-2007-open-problems-ii, Ch. 41, Question 56, p. 402; Type A (ZFC)].
If a Hausdorff topological group `(G, t)` admits a transversal nondiscrete Hausdorff group
topology and `K` is a compact normal subgroup of `G`, must `G / K` admit a transversal
nondiscrete Hausdorff group topology? -/
def DikranjanShakhmatovTransversalTopologyCompactQuotient : Prop :=
  ∀ (G Q : Type) [Group G] [Group Q] [tG : TopologicalSpace G] [tQ : TopologicalSpace Q]
    (π : G →* Q),
    IsTopologicalGroup G → T2Space G → IsTopologicalGroup Q → T2Space Q →
    Continuous π → IsOpenMap π → Surjective π →
    IsCompact {g : G | π g = 1} →
    (∃ t' : TopologicalSpace G,
      @IsTopologicalGroup G t' _ ∧ @T2Space G t' ∧ ¬ @DiscreteTopology G t' ∧ tG ⊓ t' = ⊥) →
    ∃ t'' : TopologicalSpace Q,
      @IsTopologicalGroup Q t'' _ ∧ @T2Space Q t'' ∧ ¬ @DiscreteTopology Q t'' ∧ tQ ⊓ t'' = ⊥

/-- Dikranjan--Shakhmatov Question 57(ii): transversal group topology on the unitary group of a
separable infinite-dimensional Hilbert space
[pearl-2007-open-problems-ii, Ch. 41, Question 57(ii), p. 402; Type A (ZFC)].
Does the unitary group `U(H)` of a separable infinite-dimensional complex Hilbert space (with
the strong operator topology) admit a transversal nondiscrete Hausdorff group topology? -/
def DikranjanShakhmatovUnitaryHilbertAdmitsTransversalTopology : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    CompleteSpace H → SeparableSpace H →
    (∃ b : ℕ → H, (∀ n, ‖b n‖ = 1) ∧ ∀ m n, m ≠ n → inner ℂ (b m) (b n) = 0) →
    ∀ (U : Type) [Group U] [t : TopologicalSpace U],
      IsTopologicalGroup U →
      (∃ e : U ≃ₜ UnitaryOp H,
        (∀ v : H, (e 1).val v = v) ∧
        ∀ a b : U, ∀ v : H, (e (a * b)).val v = (e a).val ((e b).val v)) →
      ∃ t' : TopologicalSpace U,
        @IsTopologicalGroup U t' _ ∧ @T2Space U t' ∧ ¬ @DiscreteTopology U t' ∧ t ⊓ t' = ⊥

/-- Dikranjan--Shakhmatov Question 59(ii): poset of precompact Hausdorff group topologies
determines an infinite abelian group
[pearl-2007-open-problems-ii, Ch. 41, Question 59(ii), p. 403; Type A (ZFC)].
If two infinite abelian groups `G` and `H` have order-isomorphic posets of precompact Hausdorff
group topologies, must `G` and `H` be algebraically isomorphic? -/
def DikranjanShakhmatovPosetPrecompactTopologiesDeterminesAbelian : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H], Infinite G → Infinite H →
    (∃ e : {t : TopologicalSpace G // @IsPrecompactGroup G _ t ∧ @T2Space G t} ≃
        {t : TopologicalSpace H // @IsPrecompactGroup H _ t ∧ @T2Space H t},
      ∀ t₁ t₂, t₁.val ≤ t₂.val ↔ (e t₁).val ≤ (e t₂).val) →
    Nonempty (G ≃* H)

/-! ### Chapter 42: Galindo--Hernández--Wu, Chu Duality and Bohr Compactifications -/

/-- Galindo--Hernández--Wu Question 1(a): are `ℤ#` and `(ℤ × ℤ)#` homeomorphic?
[pearl-2007-open-problems-ii, Ch. 42, Question 1, p. 410; Type A (ZFC)].
Are the additive groups `ℤ` and `ℤ × ℤ` homeomorphic when each is equipped with its Bohr
topology? -/
def GalindoHernandezWuBohrIntHomeoIntSquare : Prop :=
  Nonempty (@Homeomorph ℤ (ℤ × ℤ) (addBohrTopology ℤ) (addBohrTopology (ℤ × ℤ)))

/-- Galindo--Hernández--Wu Question 1(b): are `ℚ#` and `ℤ#` homeomorphic?
[pearl-2007-open-problems-ii, Ch. 42, Question 1, p. 410; Type A (ZFC)].
Are the additive groups `ℚ` and `ℤ` homeomorphic when each is equipped with its Bohr
topology? -/
def GalindoHernandezWuBohrRatHomeoInt : Prop :=
  Nonempty (@Homeomorph ℚ ℤ (addBohrTopology ℚ) (addBohrTopology ℤ))

/-- Poguntke / Galindo--Hernández--Wu Question 3: density of `ε(G)` in the Chu quasi-dual
`G^{xx}` [pearl-2007-open-problems-ii, Ch. 42, Question 3, p. 413; Type A (ZFC)].
For every locally compact Hausdorff maximally almost periodic (MAP) group `G`, is the image
of the evaluation map `ε : G → G^{xx}` dense in the Chu quasi-dual `G^{xx}`? -/
def PoguntkeEvaluationDenseInChuQuasiDual : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → LocallyCompactSpace G → IsMAPGroup G →
    Dense {p : ChuQuasiDual G | ∃ g : G, ∀ (n : ℕ) (π : FinUnitaryRep G n), p.val n π = π.val g}

/-- Wu / Galindo--Hernández--Wu Question 4: equality of Bohr compactifications `bG = b(G^{xx})`
[pearl-2007-open-problems-ii, Ch. 42, Question 4, p. 413; Type A (ZFC)].
For every locally compact Hausdorff MAP group `G`, does the evaluation map `ε : G → G^{xx}`
induce a topological isomorphism between the Bohr compactifications `bG` and `b(G^{xx})`? -/
def WuBohrCompactificationOfChuQuasiDual : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → LocallyCompactSpace G → IsMAPGroup G →
    ∀ (D : Type) [Group D] [TopologicalSpace D] (eD : D ≃ₜ ChuQuasiDual G),
      IsTopologicalGroup D →
      (∀ (n : ℕ) (π : FinUnitaryRep G n), ((eD 1).val n π).val = matId n) →
      (∀ (a b : D) (n : ℕ) (π : FinUnitaryRep G n),
        ((eD (a * b)).val n π).val = matMul ((eD a).val n π).val ((eD b).val n π).val) →
      ∀ (B₁ B₂ : Type) [Group B₁] [Group B₂] [TopologicalSpace B₁] [TopologicalSpace B₂]
        (j₁ : G →* B₁) (j₂ : D →* B₂) (ε : G →* D),
        IsTopologicalGroup B₁ → T2Space B₁ → CompactSpace B₁ →
        IsTopologicalGroup B₂ → T2Space B₂ → CompactSpace B₂ →
        Continuous j₁ → Dense (range j₁) → Continuous j₂ → Dense (range j₂) →
        (∀ (g : G) (n : ℕ) (π : FinUnitaryRep G n), (eD (ε g)).val n π = π.val g) →
        (∀ (K : Type) [Group K] [TopologicalSpace K] (f : G →* K),
          IsTopologicalGroup K → T2Space K → CompactSpace K → Continuous f →
          ∃! F : B₁ →* K, Continuous F ∧ ∀ g : G, F (j₁ g) = f g) →
        (∀ (K : Type) [Group K] [TopologicalSpace K] (f : D →* K),
          IsTopologicalGroup K → T2Space K → CompactSpace K → Continuous f →
          ∃! F : B₂ →* K, Continuous F ∧ ∀ d : D, F (j₂ d) = f d) →
        ∃ Φ : B₁ ≃* B₂, Continuous Φ ∧ Continuous Φ.symm ∧ ∀ g : G, Φ (j₁ g) = j₂ (ε g)

/-- Chu / Galindo--Hernández--Wu Question 5: Chu duality for the discrete free group `F₂`
[pearl-2007-open-problems-ii, Ch. 42, Question 5, p. 413; Type A (ZFC)].
Does the free group on two generators `F₂`, equipped with the discrete topology, satisfy Chu
duality (equivalently, is the evaluation map `F₂ → F₂^{xx}` surjective)? -/
def ChuFreeGroupTwoGeneratorsSatisfiesChuDuality : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    DiscreteTopology G → IsFreeGroupTwo G →
    ∀ p : ChuQuasiDual G, ∃ g : G, ∀ (n : ℕ) (π : FinUnitaryRep G n), p.val n π = π.val g

/-- Galindo--Hernández--Wu Question 9(a): discrete groups without Bohr-convergent sequences
are abelian-by-finite
[pearl-2007-open-problems-ii, Ch. 42, Question 9(a), p. 416; Type A (ZFC)].
If a discrete MAP group `G` contains no nontrivial Bohr-convergent sequence, must `G` have a
normal abelian subgroup of finite index? -/
def GalindoHernandezWuNoBohrConvSeqImpliesAbelianByFinite : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    DiscreteTopology G → IsMAPGroup G →
    (¬ ∃ (s : ℕ → G) (x : G), Injective s ∧
      ∀ (n : ℕ) (π : FinUnitaryRep G n), Tendsto (fun k => π.val (s k)) atTop (𝓝 (π.val x))) →
    ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ∃ F : Finset G, ⋃ g ∈ F, (fun x => g * x) '' (A : Set G) = univ

/-- Galindo--Hernández--Wu Question 10: Bohr-convergent sequences in `F₂`
[pearl-2007-open-problems-ii, Ch. 42, Question 10, p. 416; Type A (ZFC)].
Does the discrete free group on two generators `F₂` contain a nontrivial sequence converging
in the Bohr topology? -/
def GalindoHernandezWuFreeGroupTwoBohrConvSeq : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    DiscreteTopology G → IsFreeGroupTwo G →
    ∃ (s : ℕ → G) (x : G), Injective s ∧
      ∀ (n : ℕ) (π : FinUnitaryRep G n), Tendsto (fun k => π.val (s k)) atTop (𝓝 (π.val x))

/-- Galindo--Hernández--Wu Question 13: absence of nontrivial `eG`-Cauchy sequences in discrete
groups [pearl-2007-open-problems-ii, Ch. 42, Question 13, p. 417; Type A (ZFC)].
Does every infinite subset of every discrete group `G` contain an infinite Sidon subset
(equivalently, does no discrete group admit a nontrivial Eberlein-Cauchy sequence)? -/
def GalindoHernandezWuDiscreteGroupNoEberleinCauchySeq : Prop :=
  ∀ (G : Type) [Group G] (A : Set G), A.Infinite → ∃ S ⊆ A, S.Infinite ∧ IsSidonSet S

/-- Galindo--Hernández--Wu Question 14: infinite Sidon subsets in `F₂`
[pearl-2007-open-problems-ii, Ch. 42, Question 14, p. 418; Type A (ZFC)].
Does every infinite subset of the discrete free group on two generators `F₂` contain an
infinite Sidon subset? -/
def GalindoHernandezWuFreeGroupTwoInfiniteSidonSubset : Prop :=
  ∀ (G : Type) [Group G], IsFreeGroupTwo G →
    ∀ A : Set G, A.Infinite → ∃ S ⊆ A, S.Infinite ∧ IsSidonSet S

/-- Galindo--Hernández--Wu Question 15: infinite Sidon subsets in amenable discrete groups
[pearl-2007-open-problems-ii, Ch. 42, Question 15, p. 418; Type A (ZFC)].
Does every infinite subset of an amenable discrete group contain an infinite Sidon subset? -/
def GalindoHernandezWuAmenableDiscreteInfiniteSidonSubset : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    DiscreteTopology G → IsAmenableGroup G →
    ∀ A : Set G, A.Infinite → ∃ S ⊆ A, S.Infinite ∧ IsSidonSet S

/-- López--Ross / Galindo--Hernández--Wu Question 16: every infinite discrete group has an
infinite Sidon set [pearl-2007-open-problems-ii, Ch. 42, Question 16, p. 418; Type A (ZFC)].
Does every infinite discrete group contain at least one infinite Sidon subset? -/
def LopezRossEveryInfiniteDiscreteGroupHasSidonSet : Prop :=
  ∀ (G : Type) [Group G], Infinite G → ∃ S : Set G, S.Infinite ∧ IsSidonSet S

/-- Galindo--Hernández--Wu Question 17: non-metrizable Rosenthal-compact Eberlein
compactification [pearl-2007-open-problems-ii, Ch. 42, Question 17, p. 419; Type A (ZFC)].
Does there exist a locally compact Hausdorff topological group `G` whose Eberlein
compactification `eG` is Rosenthal compact yet non-metrizable? -/
def GalindoHernandezWuNonMetrizableEberleinCompactificationRosenthal : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
    (K : Type) (_ : TopologicalSpace K) (j : G → K),
    IsTopologicalGroup G ∧ T2Space G ∧ LocallyCompactSpace G ∧
    CompactSpace K ∧ T2Space K ∧ Continuous j ∧ Dense (range j) ∧
    (∀ f : G → ℂ,
      (∃ F : C(K, ℂ), ∀ g : G, F (j g) = f g) ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (π : G → UnitaryOp H) (ξ η : H),
          CompleteSpace H ∧ IsUnitaryRep π ∧
          ∀ g : G, ‖f g - inner ℂ ((π g).val ξ) η‖ < ε) ∧
    IsRosenthalCompact K ∧ ¬ MetrizableSpace K

/-- Katznelson / Galindo--Hernández--Wu Question 18: Bohr-dense Sidon subset of `ℤ`
[pearl-2007-open-problems-ii, Ch. 42, Question 18, p. 419; Type A (ZFC)].
Does there exist a Sidon subset of `ℤ` that is dense in the Bohr topology `ℤ#` (equivalently,
dense in the Bohr compactification `bℤ`, or clustering at a point of `ℤ#`)? -/
def KatznelsonSidonSubsetIntBohrDense : Prop :=
  ∃ (G : Type) (_ : Group G) (e : G ≃ ℤ) (S : Set G),
    (∀ a b : G, e (a * b) = e a + e b) ∧ IsSidonSet S ∧
    @Dense ℤ (addBohrTopology ℤ) (e '' S)

/-- Grow / Galindo--Hernández--Wu Question 20: every Sidon subset of `ℤ` is a finite union of
`I₀`-sets [pearl-2007-open-problems-ii, Ch. 42, Question 20, p. 420; Type A (ZFC)].
Is every Sidon subset of `ℤ` a finite union of `I₀`-sets? -/
def GrowEverySidonIntFiniteUnionI0 : Prop :=
  ∀ (G : Type) [Group G] (e : G ≃ ℤ) (S : Set G),
    (∀ a b : G, e (a * b) = e a + e b) → IsSidonSet S →
    ∃ (k : ℕ) (T : Fin k → Set ℤ), e '' S = ⋃ i, T i ∧ ∀ i, IsI0Set (T i)

/-- Graham--Hare--Körner / Galindo--Hernández--Wu Question 21: `I₀`-sets as finite unions of
`ε`-Kronecker sets [pearl-2007-open-problems-ii, Ch. 42, Question 21, p. 420; Type A (ZFC)].
Is every `I₀`-set in `ℤ` a finite union of `ε`-Kronecker sets for some `0 < ε < √2`? -/
def GrahamHareKornerEveryI0FiniteUnionEpsilonKronecker : Prop :=
  ∀ E : Set ℤ, IsI0Set E →
    ∃ (ε : ℝ) (k : ℕ) (T : Fin k → Set ℤ),
      0 < ε ∧ ε < Real.sqrt 2 ∧ E = ⋃ i, T i ∧ ∀ i, IsEpsilonKronecker ε (T i)

/-- Graham--Hare--Körner / Galindo--Hernández--Wu Question 22: every `I₀`-set in `ℤ` is `I₀(U)`
for every nonempty open `U ⊆ Circle`
[pearl-2007-open-problems-ii, Ch. 42, Question 22, p. 420; Type A (ZFC)].
For every `I₀`-set `E ⊆ ℤ` and every nonempty open subset `U ⊆ Circle`, is every bounded
function `f : E → ℂ` the restriction of the Fourier--Stieltjes transform of a discrete measure
supported on `U`? -/
def GrahamHareKornerEveryI0SetIsI0OfOpen : Prop :=
  ∀ (E : Set ℤ) (U : Set Circle), IsI0Set E → IsOpen U → U.Nonempty →
    ∀ f : E → ℂ, (∃ M : ℝ, ∀ n : E, ‖f n‖ ≤ M) →
      ∃ (c : ℕ → ℂ) (x : ℕ → Circle),
        (∀ k : ℕ, x k ∈ U) ∧
        (∃ B : ℝ, ∀ m : ℕ, (Finset.range m).sum (fun k => ‖c k‖) ≤ B) ∧
        ∀ n : E, Tendsto
          (fun m => (Finset.range m).sum (fun k => c k * ((x k ^ n.val : Circle) : ℂ)))
          atTop (𝓝 (f n))

/-! ### Chapter 43: Megrelishvili, Topological Transformation Groups -/

/-- Smirnov / Megrelishvili Question 2.2: nontrivial Tychonoff `G`-space with only trivial
`G`-compactifications [pearl-2007-open-problems-ii, Ch. 43, Question 2.2, p. 424;
Type A (ZFC)]. Does there exist a Hausdorff topological group `G` and a nontrivial Tychonoff
`G`-space `(X, act)` such that every continuous `G`-equivariant map from `X` into a compact
Hausdorff `G`-space is constant? -/
def SmirnovNontrivialTychonoffTrivialGCompactifications : Prop :=
  ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : TopologicalSpace X)
    (act : G → X → X),
    IsTopologicalGroup G ∧ T2Space G ∧ T35Space X ∧ Nontrivial X ∧ IsGAction act ∧
    ∀ (Y : Type) [TopologicalSpace Y] (actY : G → Y → Y) (f : X → Y),
      CompactSpace Y → T2Space Y → IsGAction actY → Continuous f →
      (∀ g x, f (act g x) = actY g (f x)) → ∀ x₁ x₂ : X, f x₁ = f x₂

/-- Megrelishvili Question 2.3(1): locally precompact non-`V`-group
[pearl-2007-open-problems-ii, Ch. 43, Question 2.3(1), p. 424; Type A (ZFC)].
Does there exist a locally precompact Hausdorff topological group `G` that is not a `V`-group
(i.e., admits a Tychonoff `G`-space that is not `G`-Tychonoff)? -/
def MegrelishviliLocallyPrecompactNotVGroup : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧
    (∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ IsLeftPrecompact U) ∧
    ¬ IsVGroup G

/-- Megrelishvili Question 2.3(2a): is the rational group `ℚ` a `V`-group?
[pearl-2007-open-problems-ii, Ch. 43, Question 2.3(2), p. 424; Type A (ZFC)].
Is the additive group `ℚ` with its usual Euclidean topology a `V`-group? -/
def MegrelishviliRationalsIsVGroup : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G →
    (∃ e : G ≃ₜ ℚ, ∀ a b : G, e (a * b) = e a + e b) →
    IsVGroup G

/-- Megrelishvili Question 2.3(2b): is `(ℤ, τ_p)` with the `p`-adic topology a `V`-group?
[pearl-2007-open-problems-ii, Ch. 43, Question 2.3(2), p. 424; Type A (ZFC)].
For a prime `p`, is the cyclic group `ℤ` equipped with the `p`-adic topology a `V`-group? -/
def MegrelishviliPAdicIntegersCyclicIsVGroup : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ∀ (G : Type) [Group G] [TopologicalSpace G],
      IsTopologicalGroup G →
      (∃ e : G ≃ ℤ, (∀ a b : G, e (a * b) = e a + e b) ∧
        ∀ U : Set G, IsOpen U ↔ ∀ x ∈ U, ∃ k : ℕ, ∀ y : G, ((p : ℤ) ^ k ∣ e y - e x) → y ∈ U) →
      IsVGroup G

/-- Antonyan--Sanchis / Megrelishvili Question 2.4: locally pseudocompact groups are `V`-groups
[pearl-2007-open-problems-ii, Ch. 43, Question 2.4, p. 424; Type A (ZFC)].
Is every locally pseudocompact Hausdorff topological group a `V`-group? -/
def AntonyanSanchisLocallyPseudocompactIsVGroup : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G →
    (∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ PseudocompactSpace (closure U)) →
    IsVGroup G

/-- Megrelishvili Question 2.5: maximal `Is(V)`-compactification of the unit sphere of a
separable reflexive Banach space
[pearl-2007-open-problems-ii, Ch. 43, Question 2.5, p. 424; Type A (ZFC)].
For every separable reflexive real Banach space `V`, does every bounded right-uniformly
continuous function on the unit sphere `S_V` (for the action of `Is(V)` with the strong
operator topology) extend continuously to the closed unit ball `B_V` in the weak topology? -/
def MegrelishviliReflexiveSphereMaximalCompactificationWeakBall : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
    IsReflexiveBanach V → SeparableSpace V →
    ∀ (G : Type) [Group G] [TopologicalSpace G] (e : G ≃ₜ LinIsoOp V),
      IsTopologicalGroup G →
      (∀ v : V, (e 1).val v = v) →
      (∀ a b : G, ∀ v : V, (e (a * b)).val v = (e a).val ((e b).val v)) →
      let S : Set V := {v : V | ‖v‖ = 1}
      let B : Set V := {v : V | ‖v‖ ≤ 1}
      let actS : G → S → S := fun g x =>
        ⟨(e g).val x.val, ((e g).property.right.right.right x.val).trans x.property⟩
      ∀ f : S → ℝ, IsRUCGFunc actS f →
        ∃ F : B → ℝ,
          @Continuous B ℝ (TopologicalSpace.induced (Subtype.val : B → V)
            (⨅ φ : V →L[ℝ] ℝ, TopologicalSpace.induced (φ : V → ℝ) inferInstance)) _ F ∧
          ∀ x : S, F ⟨x.val, le_of_eq x.property⟩ = f x

/-- Furstenberg--Scarr / Megrelishvili Question 2.6: transitive Tychonoff `G`-spaces are
`G`-Tychonoff [pearl-2007-open-problems-ii, Ch. 43, Question 2.6, p. 424; Type A (ZFC)].
Is every Tychonoff `G`-space with a transitive continuous action `G`-Tychonoff? -/
def FurstenbergScarrTransitiveTychonoffIsGTychonoff : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] (act : G → X → X),
    IsTopologicalGroup G → T2Space G → T35Space X → IsGAction act →
    (∀ x y : X, ∃ g : G, act g x = y) → IsGTychonoff act

/-- Megrelishvili Question 2.7: maximal `G`-compactification preserves covering dimension for
compact Lie groups [pearl-2007-open-problems-ii, Ch. 43, Question 2.7, p. 425; Type A (ZFC)].
If `G` is a compact Lie group (closed subgroup of `U(m)`) and `X` is a Tychonoff `G`-space
with `dim(X) ≤ n`, must its maximal `G`-compactification `β_G X` satisfy `dim(β_G X) ≤ n`? -/
def MegrelishviliCompactLieMaximalCompactificationPreservesDim : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] (act : G → X → X)
    (n : ℕ),
    IsTopologicalGroup G → T2Space G → CompactSpace G →
    (∃ (m : ℕ) (φ : G → UnitaryMatrix m),
      IsClosedEmbedding φ ∧ (φ 1).val = matId m ∧
      ∀ a b : G, (φ (a * b)).val = matMul (φ a).val (φ b).val) →
    T35Space X → IsGAction act → CozeroCoveringDimLe n X →
    ∀ (Y : Type) [TopologicalSpace Y] (actY : G → Y → Y) (i : X → Y),
      CompactSpace Y → T2Space Y → IsGAction actY → IsEmbedding i → Dense (range i) →
      (∀ g x, i (act g x) = actY g (i x)) →
      (∀ (Z : Type) [TopologicalSpace Z] (actZ : G → Z → Z) (f : X → Z),
        CompactSpace Z → T2Space Z → IsGAction actZ → Continuous f →
        (∀ g x, f (act g x) = actZ g (f x)) →
        ∃! F : Y → Z, Continuous F ∧ (∀ g y, F (actY g y) = actZ g (F y)) ∧
          ∀ x : X, F (i x) = f x) →
      CoveringDimLe n Y

/-- Zambakhidze / Megrelishvili Question 2.9: lifting a compactification of the orbit space
`X / G` [pearl-2007-open-problems-ii, Ch. 43, Question 2.9, p. 425; Type A (ZFC)].
For a compact Hausdorff group `G`, a Tychonoff `G`-space `X`, and a compact Hausdorff
compactification `B` of the orbit space `X / G`, does there exist a `G`-compactification `Y`
of `X` whose orbit space `Y / G` is equivalent to `B` over `X / G`? -/
def ZambakhidzeCompactGroupLiftOrbitCompactification : Prop :=
  ∀ (G X Q B : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace Q] [TopologicalSpace B] (act : G → X → X) (q : X → Q) (j : Q → B),
    IsTopologicalGroup G → T2Space G → CompactSpace G → T35Space X → IsGAction act →
    Topology.IsQuotientMap q → (∀ x₁ x₂ : X, q x₁ = q x₂ ↔ ∃ g : G, act g x₁ = x₂) →
    CompactSpace B → T2Space B → IsEmbedding j → Dense (range j) →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (actY : G → Y → Y) (i : X → Y) (p : Y → B),
      CompactSpace Y ∧ T2Space Y ∧ IsGAction actY ∧ IsEmbedding i ∧ Dense (range i) ∧
      (∀ g x, i (act g x) = actY g (i x)) ∧
      Topology.IsQuotientMap p ∧ (∀ y₁ y₂ : Y, p y₁ = p y₂ ↔ ∃ g : G, actY g y₁ = y₂) ∧
      ∀ x : X, p (i x) = j (q x)

/-- Megrelishvili Question 2.10: dimension-preserving Polish `G`-completion
[pearl-2007-open-problems-ii, Ch. 43, Question 2.10, p. 425; Type A (ZFC)].
Let `G` be a Polish topological group and `X` a second-countable `G`-Tychonoff `G`-space with
`dim(X) ≤ n`. Does `X` embed densely and equivariantly into a completely metrizable
second-countable `G`-space `Y` with `dim(Y) ≤ n`? -/
def MegrelishviliPolishGroupMetricGCompletionSameDim : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] (act : G → X → X)
    (n : ℕ),
    IsTopologicalGroup G → PolishSpace G → SecondCountableTopology X → T35Space X →
    IsGTychonoff act → CoveringDimLe n X →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (actY : G → Y → Y) (e : X → Y),
      PolishSpace Y ∧ IsGAction actY ∧ IsEmbedding e ∧ Dense (range e) ∧
      (∀ g x, e (act g x) = actY g (e x)) ∧ CoveringDimLe n Y

/-- Megrelishvili Question 3.3: weak `ℚ`-normality of second-countable `ℚ`-spaces
[pearl-2007-open-problems-ii, Ch. 43, Question 3.3, p. 426; Type A (ZFC)].
Is every second-countable Tychonoff `ℚ`-space weakly `ℚ`-normal? -/
def MegrelishviliSecondCountableRatSpaceWeaklyQNormal : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → (∃ e : G ≃ₜ ℚ, ∀ a b : G, e (a * b) = e a + e b) →
    ∀ (X : Type) [TopologicalSpace X] (act : G → X → X),
      T35Space X → SecondCountableTopology X → IsGAction act → IsWeaklyGNormal act

/-- Megrelishvili Question 3.5(a): equinormality of `(U(ℓ²), ℓ²)`
[pearl-2007-open-problems-ii, Ch. 43, Question 3.5, p. 426; Type A (ZFC)].
Is the canonical action of the unitary group `U(H)` (strong operator topology) of a separable
infinite-dimensional complex Hilbert space `H` on `H` equinormal (`G`-normal)? -/
def MegrelishviliUnitaryHilbertActionEquinormal : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    CompleteSpace H → SeparableSpace H →
    (∃ b : ℕ → H, (∀ n, ‖b n‖ = 1) ∧ ∀ m n, m ≠ n → inner ℂ (b m) (b n) = 0) →
    ∀ (U : Type) [Group U] [TopologicalSpace U] (e : U ≃ₜ UnitaryOp H),
      IsTopologicalGroup U →
      (∀ v : H, (e 1).val v = v) →
      (∀ a b : U, ∀ v : H, (e (a * b)).val v = (e a).val ((e b).val v)) →
      IsGNormal (fun g v => (e g).val v)

/-- Megrelishvili Question 3.5(b): equinormality of `(Is(ℓ^p), S_{ℓ^p})` for `1 < p < ∞, p ≠ 2`
[pearl-2007-open-problems-ii, Ch. 43, Question 3.5, p. 426; Type A (ZFC)].
For `1 < p < ∞` with `p ≠ 2`, is the natural action of the linear isometry group `Is(ℓ^p)`
(strong operator topology) on the unit sphere `S_{ℓ^p}` equinormal (`G`-normal)? -/
def MegrelishviliIsometryLpSphereEquinormal : Prop :=
  ∀ (p : ENNReal) [Fact (1 ≤ p)], 1 < p → p < ⊤ → p ≠ 2 →
    let E := lp (fun _ : ℕ => ℝ) p
    ∀ (G : Type) [Group G] [TopologicalSpace G] (e : G ≃ₜ LinIsoOp E),
      IsTopologicalGroup G →
      (∀ v : E, (e 1).val v = v) →
      (∀ a b : G, ∀ v : E, (e (a * b)).val v = (e a).val ((e b).val v)) →
      let S : Set E := {v : E | ‖v‖ = 1}
      IsGNormal (fun (g : G) (x : S) =>
        (⟨(e g).val x.val, ((e g).property.right.right.right x.val).trans x.property⟩ : S))

/-- Megrelishvili Question 4.2: universal `n`-dimensional Polish `G`-space for a Polish group
[pearl-2007-open-problems-ii, Ch. 43, Question 4.2, p. 427; Type A (ZFC)].
For every Polish topological group `G` and every `n : ℕ`, does there exist a `G`-universal
Polish `G`-space of covering dimension at most `n`? -/
def MegrelishviliPolishGroupUniversalPolishGSpaceDimN : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] (n : ℕ),
    IsTopologicalGroup G → PolishSpace G →
    ∃ (X : Type) (_ : TopologicalSpace X) (actX : G → X → X),
      PolishSpace X ∧ CoveringDimLe n X ∧ IsGAction actX ∧
      ∀ (Y : Type) [TopologicalSpace Y] (actY : G → Y → Y),
        PolishSpace Y → CoveringDimLe n Y → IsGAction actY →
        ∃ e : Y → X, IsEmbedding e ∧ ∀ g y, e (actY g y) = actX g (e y)

/-- Antonyan / Megrelishvili Question 4.5: universal compact `G`-space for an `ω`-narrow group
[pearl-2007-open-problems-ii, Ch. 43, Question 4.5, p. 427; Type A (ZFC)].
For every `ω`-narrow Hausdorff topological group `G` of weight at most `τ` (infinite `τ`),
does there exist a `G`-universal compact Hausdorff `G`-space of weight at most `τ`? -/
def AntonyanOmegaNarrowUniversalCompactGSpace : Prop :=
  ∀ (τ : Cardinal.{0}) (G : Type) [Group G] [TopologicalSpace G],
    ℵ₀ ≤ τ → IsOmegaNarrowGroup G → T2Space G → topWeight G ≤ τ →
    ∃ (X : Type) (_ : TopologicalSpace X) (actX : G → X → X),
      CompactSpace X ∧ T2Space X ∧ topWeight X ≤ τ ∧ IsGAction actX ∧
      ∀ (Y : Type) [TopologicalSpace Y] (actY : G → Y → Y),
        CompactSpace Y → T2Space Y → topWeight Y ≤ τ → IsGAction actY →
        ∃ e : Y → X, IsEmbedding e ∧ ∀ g y, e (actY g y) = actX g (e y)

/-- Megrelishvili Question 4.6(1): equivariantly universal transformation group of uncountable
weight `τ` [pearl-2007-open-problems-ii, Ch. 43, Question 4.6(1), p. 427; Type A (ZFC)].
For every uncountable cardinal `τ`, does there exist an equivariantly universal pair
`(G_u, X_u)` for all `G`-Tychonoff transformation groups `(G, X)` with `max(w(G), w(X)) ≤ τ`? -/
def MegrelishviliEquivariantlyUniversalTransformationGroup : Prop :=
  ∀ τ : Cardinal.{0}, ℵ₀ < τ →
    ∃ (Gu Xu : Type) (_ : Group Gu) (_ : TopologicalSpace Gu) (_ : TopologicalSpace Xu)
      (actu : Gu → Xu → Xu),
      IsTopologicalGroup Gu ∧ T2Space Gu ∧ T35Space Xu ∧
      topWeight Gu ≤ τ ∧ topWeight Xu ≤ τ ∧ IsGTychonoff actu ∧
      ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] (act : G → X → X),
        IsTopologicalGroup G → T2Space G → T35Space X →
        topWeight G ≤ τ → topWeight X ≤ τ → IsGTychonoff act →
        ∃ (h : G →* Gu) (e : X → Xu),
          IsEmbedding (h : G → Gu) ∧ IsEmbedding e ∧ ∀ g x, e (act g x) = actu (h g) (e x)

/-- Megrelishvili Question 4.6(2): equivariantly universal abelian transformation group of
uncountable weight `τ`
[pearl-2007-open-problems-ii, Ch. 43, Question 4.6(2), p. 427; Type A (ZFC)].
For every uncountable cardinal `τ`, does there exist an equivariantly universal abelian pair
`(G_u, X_u)` for all abelian `G`-Tychonoff transformation groups `(G, X)` of weight `≤ τ`? -/
def MegrelishviliEquivariantlyUniversalAbelianTransformationGroup : Prop :=
  ∀ τ : Cardinal.{0}, ℵ₀ < τ →
    ∃ (Gu Xu : Type) (_ : CommGroup Gu) (_ : TopologicalSpace Gu) (_ : TopologicalSpace Xu)
      (actu : Gu → Xu → Xu),
      IsTopologicalGroup Gu ∧ T2Space Gu ∧ T35Space Xu ∧
      topWeight Gu ≤ τ ∧ topWeight Xu ≤ τ ∧ IsGTychonoff actu ∧
      ∀ (G X : Type) [CommGroup G] [TopologicalSpace G] [TopologicalSpace X] (act : G → X → X),
        IsTopologicalGroup G → T2Space G → T35Space X →
        topWeight G ≤ τ → topWeight X ≤ τ → IsGTychonoff act →
        ∃ (h : G →* Gu) (e : X → Xu),
          IsEmbedding (h : G → Gu) ∧ IsEmbedding e ∧ ∀ g x, e (act g x) = actu (h g) (e x)

/-- Megrelishvili Question 4.9: every compact Hausdorff `G`-space is `G`-homogenizable
[pearl-2007-open-problems-ii, Ch. 43, Question 4.9, p. 428; Type A (ZFC)].
Does every compact Hausdorff `G`-space `(X, act)` equivariantly embed into a coset space
`P / H` for some Hausdorff topological group `P` containing `G` as a topological subgroup and
some closed subgroup `H ≤ P`? -/
def MegrelishviliEveryCompactGSpaceHomogenizable : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] (act : G → X → X),
    IsTopologicalGroup G → T2Space G → CompactSpace X → T2Space X → IsGAction act →
    ∃ (P Q : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : TopologicalSpace Q)
      (h : G →* P) (H : Subgroup P) (q : P → Q) (e : X → Q),
      IsTopologicalGroup P ∧ T2Space P ∧ IsEmbedding (h : G → P) ∧ IsClosed (H : Set P) ∧
      Topology.IsQuotientMap q ∧ (∀ p₁ p₂ : P, q p₁ = q p₂ ↔ p₁⁻¹ * p₂ ∈ H) ∧
      IsEmbedding e ∧ ∀ (g : G) (x : X) (p : P), e x = q p → e (act g x) = q (h g * p)

/-- Megrelishvili Question 5.2: `F(X) ≃ₜ F_G(X)` for `G`-automorphic `G`-spaces
[pearl-2007-open-problems-ii, Ch. 43, Question 5.2, p. 428; Type A (ZFC)].
If `(X, act)` is a `G`-automorphic Tychonoff `G`-space (so `X` embeds into the free
topological `G`-group `F_G(X)`), must the canonical homomorphism `F(X) → F_G(X)` from the
Markov free topological group `F(X)` be a homeomorphism? -/
def MegrelishviliGAutomorphicFreeGroupHomeoFreeGGroup : Prop :=
  ∀ (G X FX FG : Type) [Group G] [Group FX] [Group FG]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace FX] [TopologicalSpace FG]
    (actX : G → X → X) (actF : G → FG → FG) (ιX : X → FX) (ιG : X → FG) (φ : FX →* FG),
    IsTopologicalGroup G → T2Space G → T35Space X → IsGAction actX →
    IsMarkovFreeTopGroup X FX ιX → IsFreeTopGGroup actX FG actF ιG → IsEmbedding ιG →
    Continuous φ → (∀ x : X, φ (ιX x) = ιG x) →
    Bijective φ ∧ IsOpenMap φ

/-- Megrelishvili Question 5.3: `F_G(X)` is algebraically free over `X` for `G`-automorphic `X`
[pearl-2007-open-problems-ii, Ch. 43, Question 5.3, p. 428; Type A (ZFC)].
If `(X, act)` is a `G`-automorphic Tychonoff `G`-space, must its free topological `G`-group
`F_G(X)` be algebraically free over `X`? -/
def MegrelishviliGAutomorphicFreeGGroupAlgebraicallyFree : Prop :=
  ∀ (G X FG : Type) [Group G] [Group FG]
    [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace FG]
    (actX : G → X → X) (actF : G → FG → FG) (ιG : X → FG),
    IsTopologicalGroup G → T2Space G → T35Space X → IsGAction actX →
    IsFreeTopGGroup actX FG actF ιG → IsEmbedding ιG →
    ∀ (H : Type) [Group H] (f : X → H), ∃! φ : FG →* H, ∀ x : X, φ (ιG x) = f x

/-- Glasner--Megrelishvili / Megrelishvili Question 6.3: non-reflexively-representable
abelian topological group
[pearl-2007-open-problems-ii, Ch. 43, Question 6.3, p. 430; Type A (ZFC)].
Does there exist a Hausdorff abelian topological group that is not reflexively representable
(equivalently, whose weakly almost periodic functions fail to separate `1` from closed sets)? -/
def GlasnerMegrelishviliAbelianGroupNotReflexivelyRepresentable : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ ¬ IsReflexivelyRep G

/-- Megrelishvili Question 6.4: every Banach space is reflexively representable as a group
[pearl-2007-open-problems-ii, Ch. 43, Question 6.4, p. 430; Type A (ZFC)].
Is the additive topological group of every real Banach space reflexively representable? -/
def MegrelishviliEveryBanachSpaceReflexivelyRepresentable : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], CompleteSpace X →
    ∀ (G : Type) [Group G] [TopologicalSpace G],
      IsTopologicalGroup G → (∃ e : G ≃ₜ X, ∀ a b : G, e (a * b) = e a + e b) →
      IsReflexivelyRep G

/-- Megrelishvili Question 6.5: uniformly universal separable reflexive Banach space
[pearl-2007-open-problems-ii, Ch. 43, Question 6.5, p. 430; Type A (ZFC)].
Does there exist a separable reflexive real Banach space `U` into which every separable real
Banach space embeds uniformly (via a uniformly continuous bijection onto its image with
uniformly continuous inverse)? -/
def MegrelishviliUniformlyUniversalSeparableReflexiveBanach : Prop :=
  ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U),
    IsReflexiveBanach U ∧ SeparableSpace U ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      CompleteSpace X → SeparableSpace X →
      ∃ f : X → U, UniformContinuous f ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist (f x) (f y) < δ → dist x y < ε

/-- Megrelishvili Question 6.7(a): reflexive representability of `c₀`
[pearl-2007-open-problems-ii, Ch. 43, Question 6.7, p. 430; Type A (ZFC)].
Is the additive Banach space `c₀` (real continuous functions on `OnePoint ℕ` vanishing at
infinity, with the supremum topology) reflexively representable as a topological group? -/
def MegrelishviliCZeroReflexivelyRepresentable : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G →
    (∃ e : G ≃ₜ {f : C(OnePoint ℕ, ℝ) // f OnePoint.infty = 0},
      ∀ a b : G, (e (a * b)).val = (e a).val + (e b).val) →
    IsReflexivelyRep G

/-- Megrelishvili Question 6.7(b): reflexive representability of `C([0, 1])`
[pearl-2007-open-problems-ii, Ch. 43, Question 6.7, p. 430; Type A (ZFC)].
Is the additive Banach space `C([0, 1])` (with the supremum topology) reflexively
representable as a topological group? -/
def MegrelishviliCUnitIntervalReflexivelyRepresentable : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G →
    (∃ e : G ≃ₜ C(Set.Icc (0 : ℝ) 1, ℝ), ∀ a b : G, e (a * b) = e a + e b) →
    IsReflexivelyRep G

/-- Megrelishvili Question 6.9(a): metrizable group uniformly in a reflexive Banach space is
reflexively representable
[pearl-2007-open-problems-ii, Ch. 43, Question 6.9, p. 431; Type A (ZFC)].
If a metrizable Hausdorff topological group `G`, with its left uniformity, embeds uniformly
into a reflexive real Banach space, must `G` be reflexively representable? -/
def MegrelishviliMetricGroupUnifInReflexiveIsReflexivelyRep : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → MetrizableSpace G →
    (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (f : G → V),
      IsReflexiveBanach V ∧
      (∀ ε : ℝ, 0 < ε → ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
        ∀ x y : G, x⁻¹ * y ∈ U → dist (f x) (f y) < ε) ∧
      (∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : G, dist (f x) (f y) < δ → x⁻¹ * y ∈ U)) →
    IsReflexivelyRep G

/-- Megrelishvili Question 6.9(b): metrizable group uniformly in a Hilbert space is unitarily
representable [pearl-2007-open-problems-ii, Ch. 43, Question 6.9, p. 431; Type A (ZFC)].
If a metrizable Hausdorff topological group `G`, with its left uniformity, embeds uniformly
into a real Hilbert space, must `G` be unitarily representable? -/
def MegrelishviliMetricGroupUnifInHilbertIsUnitarilyRep : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → MetrizableSpace G →
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (f : G → H),
      CompleteSpace H ∧
      (∀ ε : ℝ, 0 < ε → ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
        ∀ x y : G, x⁻¹ * y ∈ U → dist (f x) (f y) < ε) ∧
      (∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : G, dist (f x) (f y) < δ → x⁻¹ * y ∈ U)) →
    IsUnitarilyRep G

/-- Megrelishvili Question 6.10(1): reflexive representability of Markov free topological groups
[pearl-2007-open-problems-ii, Ch. 43, Question 6.10(1), p. 431; Type A (ZFC)].
For every Tychonoff space `X`, is the Markov free topological group `F(X)` reflexively
representable? -/
def MegrelishviliFreeTopGroupReflexivelyRepresentable : Prop :=
  ∀ (X G : Type) [TopologicalSpace X] [Group G] [TopologicalSpace G] (ι : X → G),
    T35Space X → IsMarkovFreeTopGroup X G ι → IsReflexivelyRep G

/-- Megrelishvili Question 6.10(2) / Pestov Question 36: unitary representability of Markov
free topological groups
[pearl-2007-open-problems-ii, Ch. 43, Question 6.10(2), p. 431; Ch. 44, Question 36, p. 447;
Type A (ZFC)]. For every Tychonoff space `X`, is the Markov free topological group `F(X)`
unitarily representable? -/
def MegrelishviliFreeTopGroupUnitarilyRepresentable : Prop :=
  ∀ (X G : Type) [TopologicalSpace X] [Group G] [TopologicalSpace G] (ι : X → G),
    T35Space X → IsMarkovFreeTopGroup X G ι → IsUnitarilyRep G

/-- Pestov Question 35 / Megrelishvili Question 6.10(2) (compact metrizable case): unitary
representability of `F(X)` for compact metrizable `X`
[pearl-2007-open-problems-ii, Ch. 44, Question 35, p. 447; Ch. 43, Question 6.10(2), p. 431;
Type A (ZFC)]. For every compact metrizable space `X`, is the Markov free topological group
`F(X)` topologically isomorphic to a subgroup of `U(H)` for some Hilbert space `H`? -/
def PestovFreeTopGroupCompactMetricUnitarilyRepresentable : Prop :=
  ∀ (X G : Type) [TopologicalSpace X] [Group G] [TopologicalSpace G] (ι : X → G),
    CompactSpace X → MetrizableSpace X → IsMarkovFreeTopGroup X G ι → IsUnitarilyRep G

/-- Megrelishvili Question 6.11: universal reflexively representable Polish group
[pearl-2007-open-problems-ii, Ch. 43, Question 6.11, p. 431; Type A (ZFC)].
Does there exist a reflexively representable Polish topological group containing every
reflexively representable Polish topological group as a topological subgroup? -/
def MegrelishviliUniversalReflexivelyRepresentablePolishGroup : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ PolishSpace G ∧ IsReflexivelyRep G ∧
    ∀ (H : Type) [Group H] [TopologicalSpace H],
      IsTopologicalGroup H → PolishSpace H → IsReflexivelyRep H →
      ∃ φ : H →* G, IsEmbedding (φ : H → G)

/-- Megrelishvili Question 6.12: closure of reflexively representable groups under quotients
[pearl-2007-open-problems-ii, Ch. 43, Question 6.12, p. 431; Type A (ZFC)].
If a Hausdorff topological group `G` is reflexively representable and `Q` is a Hausdorff
topological quotient group of `G`, must `Q` be reflexively representable? -/
def MegrelishviliReflexivelyRepresentableClosedUnderQuotients : Prop :=
  ∀ (G Q : Type) [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q] (π : G →* Q),
    IsTopologicalGroup G → T2Space G → IsReflexivelyRep G →
    IsTopologicalGroup Q → T2Space Q → Continuous π → IsOpenMap π → Surjective π →
    IsReflexivelyRep Q

/-- Kechris / Megrelishvili Question 6.13 / Pestov Question 34: every Polish group as a
quotient of a subgroup of `U(ℓ²)`
[pearl-2007-open-problems-ii, Ch. 43, Question 6.13, p. 431; Ch. 44, Question 34, p. 446;
Type A (ZFC)]. Is every Polish topological group topologically isomorphic to a quotient group
of a topological subgroup of the unitary group `U(ℓ²)` (with the strong operator topology)? -/
def KechrisEveryPolishGroupQuotientOfUnitarySubgroup : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    CompleteSpace H → SeparableSpace H →
    (∃ b : ℕ → H, (∀ n, ‖b n‖ = 1) ∧ ∀ m n, m ≠ n → inner ℂ (b m) (b n) = 0) →
    ∀ (U : Type) [Group U] [TopologicalSpace U] (e : U ≃ₜ UnitaryOp H),
      IsTopologicalGroup U →
      (∀ v : H, (e 1).val v = v) →
      (∀ a b : U, ∀ v : H, (e (a * b)).val v = (e a).val ((e b).val v)) →
      ∀ (G : Type) [Group G] [TopologicalSpace G],
        IsTopologicalGroup G → PolishSpace G →
        ∃ (S : Subgroup U) (π : S →* G), Continuous π ∧ IsOpenMap π ∧ Surjective π

/-- Glasner--Megrelishvili / Megrelishvili Question 6.14: reflexively trivial Polish group
not containing `Homeo_+([0, 1])`
[pearl-2007-open-problems-ii, Ch. 43, Question 6.14, p. 431; Type A (ZFC)].
Does there exist a nontrivial reflexively trivial Polish topological group that contains no
topological subgroup isomorphic to `Homeo_+([0, 1])`? -/
def GlasnerMegrelishviliReflexivelyTrivialPolishWithoutHomeoInterval : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ PolishSpace G ∧ Nontrivial G ∧ IsReflexivelyTrivial G ∧
    ∀ (K : Type) [Group K] [TopologicalSpace K]
      (e : K ≃ₜ {h : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) //
        Bijective h ∧ ∀ x y, x ≤ y → h x ≤ h y}),
      IsTopologicalGroup K →
      (∀ x, (e 1).val x = x) →
      (∀ a b x, (e (a * b)).val x = (e a).val ((e b).val x)) →
      ¬ ∃ φ : K →* G, IsEmbedding (φ : K → G)

/-- Glasner--Megrelishvili / Megrelishvili Question 6.15: reflexively trivial Polish group
with a nontrivial discrete separable reflexive representation
[pearl-2007-open-problems-ii, Ch. 43, Question 6.15, p. 432; Type A (ZFC)].
Does there exist a reflexively trivial Polish topological group `G` whose underlying discrete
group admits a nontrivial isometric linear representation on a separable reflexive Banach
space? -/
def GlasnerMegrelishviliReflexivelyTrivialPolishNontrivialDiscreteRep : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ PolishSpace G ∧ IsReflexivelyTrivial G ∧
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (h : G → LinIsoOp V),
      IsReflexiveBanach V ∧ SeparableSpace V ∧
      (∀ v : V, (h 1).val v = v) ∧
      (∀ a b : G, ∀ v : V, (h (a * b)).val v = (h a).val ((h b).val v)) ∧
      ∃ (g : G) (v : V), (h g).val v ≠ v

/-- Megrelishvili Question 6.16: reflexive triviality of `Homeo([0, 1]^ℕ)`
[pearl-2007-open-problems-ii, Ch. 43, Question 6.16, p. 432; Type A (ZFC)].
Is the homeomorphism group of the Hilbert cube `[0, 1]^ℕ` (with the compact-open topology)
reflexively trivial? -/
def MegrelishviliHomeoHilbertCubeReflexivelyTrivial : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G]
    (e : G ≃ₜ {h : C(ℕ → Set.Icc (0 : ℝ) 1, ℕ → Set.Icc (0 : ℝ) 1) // Bijective h}),
    IsTopologicalGroup G →
    (∀ x, (e 1).val x = x) →
    (∀ a b x, (e (a * b)).val x = (e a).val ((e b).val x)) →
    IsReflexivelyTrivial G

/-- Glasner--Megrelishvili / Megrelishvili Question 6.17: Asplund-representable group that is
not reflexively representable
[pearl-2007-open-problems-ii, Ch. 43, Question 6.17, p. 432; Type A (ZFC)].
Does there exist a Hausdorff topological group that is Asplund representable (`Asp_r`) yet
not reflexively representable (`Ref_r`)? -/
def GlasnerMegrelishviliAsplundNotReflexivelyRepresentable : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ IsAsplundRep G ∧ ¬ IsReflexivelyRep G

/-- Megrelishvili Question 7.4: Eberlein compact `G`-spaces closed under equivariant factors
[pearl-2007-open-problems-ii, Ch. 43, Question 7.4, p. 432; Type A (ZFC)].
Is the class of Eberlein (reflexively representable) compact Hausdorff `G`-spaces closed
under `G`-equivariant continuous surjections? -/
def MegrelishviliEberleinCompactGSpacesClosedUnderFactors : Prop :=
  ∀ (G X Y : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    (actX : G → X → X) (actY : G → Y → Y) (f : X → Y),
    IsTopologicalGroup G → T2Space G → CompactSpace Y → T2Space Y →
    IsEberleinGSpace actX → IsGAction actY → Continuous f → Surjective f →
    (∀ g x, f (actX g x) = actY g (f x)) → IsEberleinGSpace actY

/-- Megrelishvili Question 7.6: Hilbert-representable compact metric `G`-spaces closed under
factors [pearl-2007-open-problems-ii, Ch. 43, Question 7.6, p. 433; Type A (ZFC)].
Is the class of Hilbert-representable compact metrizable `G`-spaces closed under
`G`-equivariant continuous surjections? -/
def MegrelishviliHilbertRepCompactMetricGSpacesClosedUnderFactors : Prop :=
  ∀ (G X Y : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    (actX : G → X → X) (actY : G → Y → Y) (f : X → Y),
    IsTopologicalGroup G → T2Space G → MetrizableSpace X → MetrizableSpace Y →
    CompactSpace Y → T2Space Y → IsHilbertCompactGSpace actX → IsGAction actY →
    Continuous f → Surjective f → (∀ g x, f (actX g x) = actY g (f x)) →
    IsHilbertCompactGSpace actY

/-- Megrelishvili Question 7.8: `RUC(G) = Asp(G)` implies `G` is precompact
[pearl-2007-open-problems-ii, Ch. 43, Question 7.8, p. 433; Type A (ZFC)].
If every bounded right-uniformly continuous real-valued function on a Hausdorff topological
group `G` is a matrix coefficient of an Asplund representation, must `G` be precompact? -/
def MegrelishviliRucEqAsplundImpliesPrecompact : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G →
    (∀ f : G → ℝ, IsRightUnifCont f → (∃ M : ℝ, ∀ x : G, |f x| ≤ M) →
      ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
        (h : G → LinIsoOp V) (v : V) (ψ : V →L[ℝ] ℝ),
        IsAsplundBanach V ∧ IsLinearIsoRep h ∧ ∀ g : G, f g = ψ ((h g⁻¹).val v)) →
    IsPrecompactGroup G

/-! ### Chapter 44: Pestov, Large Topological Groups -/

/-- Glasner / Pestov Question 1: monothetic minimally almost periodic non-extremely-amenable
group [pearl-2007-open-problems-ii, Ch. 44, Question 1, p. 439; Type A (ZFC)].
Does there exist a monothetic Hausdorff topological group (containing a dense cyclic
subgroup) that is minimally almost periodic yet not extremely amenable? -/
def GlasnerMonotheticMapNotExtremelyAmenable : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (a : G),
    IsTopologicalGroup G ∧ T2Space G ∧
    Dense {g : G | ∃ k : ℤ, g = a ^ k} ∧
    (∀ χ : G →* Circle, Continuous χ → ∀ g : G, χ g = 1) ∧
    ¬ IsExtremelyAmenable G

/-- Bogoliuboff--Følner--Veech--Glasner / Pestov Question 2: difference set of a syndetic set
in `ℤ` is a Bohr neighborhood of `0`
[pearl-2007-open-problems-ii, Ch. 44, Question 2, p. 440; Type A (ZFC)].
For every relatively dense (syndetic) subset `S ⊆ ℤ`, is `S - S` a neighborhood of `0` in the
Bohr topology `ℤ#`? -/
def PestovSyndeticDifferenceSetBohrNeighborhood : Prop :=
  ∀ S : Set ℤ, (∃ F : Finset ℤ, ∀ n : ℤ, ∃ f ∈ F, n - f ∈ S) →
    {d : ℤ | ∃ a ∈ S, ∃ b ∈ S, d = a - b} ∈ @nhds ℤ (addBohrTopology ℤ) 0

/-- Pestov Question 4: every `k_ω`-group admits a free compact action
[pearl-2007-open-problems-ii, Ch. 44, Question 4, p. 440; Type A (ZFC)].
Does every Hausdorff topological group that is a `k_ω`-space admit a free continuous action
on some nonempty compact Hausdorff space? -/
def PestovKOmegaGroupFreeCompactAction : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → IsKOmegaSpace G →
    ∃ (X : Type) (_ : TopologicalSpace X) (act : G → X → X),
      CompactSpace X ∧ T2Space X ∧ Nonempty X ∧ IsGAction act ∧
      ∀ (g : G) (x : X), act g x = x → g = 1

/-- Pestov Question 5: every abelian `k_ω`-group admits a free compact action
[pearl-2007-open-problems-ii, Ch. 44, Question 5, p. 440; Type A (ZFC)].
Does every abelian Hausdorff topological group that is a `k_ω`-space admit a free continuous
action on some nonempty compact Hausdorff space? -/
def PestovAbelianKOmegaGroupFreeCompactAction : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → IsKOmegaSpace G →
    ∃ (X : Type) (_ : TopologicalSpace X) (act : G → X → X),
      CompactSpace X ∧ T2Space X ∧ Nonempty X ∧ IsGAction act ∧
      ∀ (g : G) (x : X), act g x = x → g = 1

/-- Glasner--Pestov / Pestov Question 7: generic monothetic subgroup of `Iso(U)` is minimally
almost periodic [pearl-2007-open-problems-ii, Ch. 44, Question 7, p. 441; Type A (ZFC)].
In the isometry group `Iso(U)` of the Urysohn universal metric space `U`, is the set of
elements `f` whose closed cyclic subgroup `closure ⟨f⟩` is minimally almost periodic comeagre? -/
def GlasnerPestovGenericMonotheticUrysohnMap : Prop :=
  ∀ (U : Type) [MetricSpace U], IsUrysohnUniversal U →
    ∀ (G : Type) [Group G] [TopologicalSpace G]
      (e : G ≃ₜ {φ : U → U // Bijective φ ∧ Isometry φ}),
      IsTopologicalGroup G →
      (∀ x, (e 1).val x = x) →
      (∀ a b x, (e (a * b)).val x = (e a).val ((e b).val x)) →
      IsMeagre {f : G | ∃ H : Subgroup G,
        (H : Set G) = closure {g : G | ∃ k : ℤ, g = f ^ k} ∧
        ∃ χ : H →* Circle, Continuous χ ∧ ∃ h : H, χ h ≠ 1}

/-- Glasner--Pestov / Pestov Question 8: generic monothetic subgroup of `Iso(U)` is extremely
amenable [pearl-2007-open-problems-ii, Ch. 44, Question 8, p. 441; Type A (ZFC)].
In the isometry group `Iso(U)` of the Urysohn universal metric space `U`, is the set of
elements `f` whose closed cyclic subgroup `closure ⟨f⟩` is extremely amenable comeagre? -/
def GlasnerPestovGenericMonotheticUrysohnExtremelyAmenable : Prop :=
  ∀ (U : Type) [MetricSpace U], IsUrysohnUniversal U →
    ∀ (G : Type) [Group G] [TopologicalSpace G]
      (e : G ≃ₜ {φ : U → U // Bijective φ ∧ Isometry φ}),
      IsTopologicalGroup G →
      (∀ x, (e 1).val x = x) →
      (∀ a b x, (e (a * b)).val x = (e a).val ((e b).val x)) →
      IsMeagre {f : G | ∃ H : Subgroup G,
        (H : Set G) = closure {g : G | ∃ k : ℤ, g = f ^ k} ∧ ¬ IsExtremelyAmenable H}

/-- Pestov Question 10: uniform neighborhood of identity in `Iso(U₁)` covered by
one-parameter subgroups
[pearl-2007-open-problems-ii, Ch. 44, Question 10, p. 441; Type A (ZFC)].
Does `Iso(U₁)` with the uniform topology have a neighborhood of the identity covered by
continuous one-parameter subgroups (continuous homomorphisms `ℝ → Iso(U₁)`)? -/
def PestovUrysohnSphereIsometryOneParameterCover : Prop :=
  ∀ (U : Type) [MetricSpace U], IsUrysohnSphere U →
    ∀ (G : Type) [Group G] [TopologicalSpace G]
      (e : G ≃ {φ : U → U // Bijective φ ∧ Isometry φ}),
      IsTopologicalGroup G →
      (∀ x, (e 1).val x = x) →
      (∀ a b x, (e (a * b)).val x = (e a).val ((e b).val x)) →
      (∀ S : Set G, IsOpen S ↔ ∀ g ∈ S, ∃ ε : ℝ, 0 < ε ∧
        ∀ h : G, (∀ x : U, dist ((e g).val x) ((e h).val x) < ε) → h ∈ S) →
      ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
        ∀ g ∈ V, ∃ (γ : ℝ → G), Continuous γ ∧
          (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧ γ 1 = g

/-- Pestov Question 11: no small subgroups in `Iso(U₁)` with the uniform topology
[pearl-2007-open-problems-ii, Ch. 44, Question 11, p. 441; Type A (ZFC)].
Does `Iso(U₁)` equipped with the uniform topology possess a neighborhood of the identity
containing no nontrivial subgroup? -/
def PestovUrysohnSphereIsometryNoSmallSubgroups : Prop :=
  ∀ (U : Type) [MetricSpace U], IsUrysohnSphere U →
    ∀ (G : Type) [Group G] [TopologicalSpace G]
      (e : G ≃ {φ : U → U // Bijective φ ∧ Isometry φ}),
      IsTopologicalGroup G →
      (∀ x, (e 1).val x = x) →
      (∀ a b x, (e (a * b)).val x = (e a).val ((e b).val x)) →
      (∀ S : Set G, IsOpen S ↔ ∀ g ∈ S, ∃ ε : ℝ, 0 < ε ∧
        ∀ h : G, (∀ x : U, dist ((e g).val x) ((e h).val x) < ε) → h ∈ S) →
      ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
        ∀ H : Subgroup G, (H : Set G) ⊆ V → ∀ h : H, h.val = 1

/-- Pestov Question 13: discrete `U(ℓ²)` has the fixed-point-on-metric-compacta property
[pearl-2007-open-problems-ii, Ch. 44, Question 13, p. 442; Type A (ZFC)].
Does every action of the unitary group `U(ℓ²)` (viewed as a discrete group) by
homeomorphisms on a nonempty compact metrizable space have a common fixed point? -/
def PestovDiscreteUnitaryHilbertFixedPointMetricCompacta : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    CompleteSpace H → SeparableSpace H →
    (∃ b : ℕ → H, (∀ n, ‖b n‖ = 1) ∧ ∀ m n, m ≠ n → inner ℂ (b m) (b n) = 0) →
    ∀ (U : Type) [Group U] (e : U ≃ UnitaryOp H),
      (∀ v : H, (e 1).val v = v) →
      (∀ a b : U, ∀ v : H, (e (a * b)).val v = (e a).val ((e b).val v)) →
      ∀ (X : Type) [TopologicalSpace X] (act : U → X → X),
        CompactSpace X → MetrizableSpace X → Nonempty X →
        (∀ u : U, Continuous (act u)) →
        (∀ x : X, act 1 x = x) →
        (∀ u v : U, ∀ x : X, act (u * v) x = act u (act v x)) →
        ∃ x : X, ∀ u : U, act u x = x

/-- Pestov Question 14: discrete `Iso(U₁)` has the fixed-point-on-metric-compacta property
[pearl-2007-open-problems-ii, Ch. 44, Question 14, p. 442; Type A (ZFC)].
Does every action of `Iso(U₁)` (viewed as a discrete group) by homeomorphisms on a nonempty
compact metrizable space have a common fixed point? -/
def PestovDiscreteUrysohnSphereIsometryFixedPointMetricCompacta : Prop :=
  ∀ (U : Type) [MetricSpace U], IsUrysohnSphere U →
    ∀ (G : Type) [Group G] (e : G ≃ {φ : U → U // Bijective φ ∧ Isometry φ}),
      (∀ x, (e 1).val x = x) →
      (∀ a b x, (e (a * b)).val x = (e a).val ((e b).val x)) →
      ∀ (X : Type) [TopologicalSpace X] (act : G → X → X),
        CompactSpace X → MetrizableSpace X → Nonempty X →
        (∀ g : G, Continuous (act g)) →
        (∀ x : X, act 1 x = x) →
        (∀ g h : G, ∀ x : X, act (g * h) x = act g (act h x)) →
        ∃ x : X, ∀ g : G, act g x = x

/-- Pestov Question 16: amenability of the continuous loop/path group `C([0, 1], SO(3))`
[pearl-2007-open-problems-ii, Ch. 44, Question 16, p. 442; Type A (ZFC)].
Is the topological group `C([0, 1], SO(3))` with the topology of uniform convergence amenable? -/
def PestovContinuousLoopsSOThreeAmenable : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K]
    (eK : K ≃ₜ LinIsoOp (EuclideanSpace ℝ (Fin 3))),
    IsTopologicalGroup K →
    (∀ v, (eK 1).val v = v) →
    (∀ a b v, (eK (a * b)).val v = (eK a).val ((eK b).val v)) →
    ∀ (G : Type) [Group G] [TopologicalSpace G]
      (eG : G ≃ₜ C(Set.Icc (0 : ℝ) 1, connectedComponent (1 : K))),
      IsTopologicalGroup G →
      (∀ t, (eG 1 t).val = 1) →
      (∀ a b t, (eG (a * b) t).val = (eG a t).val * (eG b t).val) →
      IsAmenableGroup G

/-- Pestov Question 19: extreme amenability of the inductive limit `SU(∞)`
[pearl-2007-open-problems-ii, Ch. 44, Question 19, p. 443; Type A (ZFC)].
Is the inductive limit `SU(∞) = ⋃_n SU(n)`, endowed with the inductive limit topology,
extremely amenable? -/
def PestovInductiveLimitSUInfinityExtremelyAmenable : Prop :=
  ∀ (K : ℕ → Type) [∀ n, Group (K n)] [∀ n, TopologicalSpace (K n)]
    (eK : ∀ n, K n ≃ₜ UnitaryMatrix (n + 1))
    (G : Type) [Group G] [TopologicalSpace G]
    (ι : ∀ n, Subgroup.closure
      {x : K n | ∃ a b : K n, x = a * b * a⁻¹ * b⁻¹} →* G),
    (∀ n, IsTopologicalGroup (K n) ∧ ((eK n 1).val = matId (n + 1)) ∧
      ∀ a b : K n, (eK n (a * b)).val = matMul (eK n a).val (eK n b).val) →
    IsTopologicalGroup G →
    (∀ n, Injective (ι n)) →
    (∀ (n : ℕ) (x : Subgroup.closure {x : K n | ∃ a b : K n, x = a * b * a⁻¹ * b⁻¹})
      (y : Subgroup.closure {x : K (n + 1) | ∃ a b : K (n + 1), x = a * b * a⁻¹ * b⁻¹}),
      (∀ i j : Fin (n + 1),
        (eK (n + 1) y.val).val i.castSucc j.castSucc = (eK n x.val).val i j) →
      (∀ i : Fin (n + 1), (eK (n + 1) y.val).val i.castSucc (Fin.last (n + 1)) = 0 ∧
        (eK (n + 1) y.val).val (Fin.last (n + 1)) i.castSucc = 0) →
      (eK (n + 1) y.val).val (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 →
      ι (n + 1) y = ι n x) →
    (⋃ n, range (ι n) = univ) →
    (∀ U : Set G, IsOpen U ↔ ∀ n, IsOpen (ι n ⁻¹' U)) →
    IsExtremelyAmenable G

/-- Uspenskij / Pestov Question 24: the pseudo-arc as the universal minimal flow of its
homeomorphism group [pearl-2007-open-problems-ii, Ch. 44, Question 24, p. 444; Type A (ZFC)].
Is the pseudo-arc `P` (the unique hereditarily indecomposable chainable metric continuum) the
universal minimal flow for its own homeomorphism group `Homeo(P)` (with the compact-open
topology)? -/
def UspenskijPseudoArcUniversalMinimalFlow : Prop :=
  ∀ (P : Type) [MetricSpace P],
    IsHereditarilyIndecomposable P → IsChainableContinuum P →
    ∀ (G : Type) [Group G] [TopologicalSpace G] (e : G ≃ₜ {h : C(P, P) // Bijective h}),
      IsTopologicalGroup G →
      (∀ x, (e 1).val x = x) →
      (∀ a b x, (e (a * b)).val x = (e a).val ((e b).val x)) →
      ∀ (X : Type) [TopologicalSpace X] (act : G → X → X),
        CompactSpace X → T2Space X → Nonempty X → IsGAction act →
        (∀ x : X, Dense (range (fun g : G => act g x))) →
        ∃ π : P → X, Continuous π ∧ Surjective π ∧ ∀ g p, π ((e g).val p) = act g (π p)

/-- Hjorth / Pestov Question 26: distortion of the unit sphere of every separable Banach space
under its isometry group
[pearl-2007-open-problems-ii, Ch. 44, Question 26, p. 445; Type A (ZFC)].
For every infinite-dimensional separable real Banach space `E`, does the unit sphere `S_E`
viewed as an `Iso(E)`-space (strong operator topology) have distortion (fail to be oscillation
stable)? -/
def HjorthBanachUnitSphereIsometryDistortion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    CompleteSpace E → SeparableSpace E →
    (¬ ∃ (n : ℕ) (v : Fin n → E), ∀ x : E, ∃ c : Fin n → ℝ,
      x = Finset.univ.sum (fun i => c i • v i)) →
    let S : Set E := {v : E | ‖v‖ = 1}
    ∃ (f : S → ℝ) (ε : ℝ) (F : Finset S),
      0 < ε ∧ (∃ M : ℝ, ∀ x : S, |f x| ≤ M) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : S, dist x.val y.val < δ → |f x - f y| < η) ∧
      ∀ T : LinIsoOp E, ∃ u ∈ F, ∃ v ∈ F,
        ε ≤ |f ⟨T.val u.val, (T.property.right.right.right u.val).trans u.property⟩ -
          f ⟨T.val v.val, (T.property.right.right.right v.val).trans v.property⟩|

/-- Bekka / Pestov Question 38: Kazhdan's property `(T)` for `U(ℓ²)` with the uniform topology
[pearl-2007-open-problems-ii, Ch. 44, Question 38, p. 447; Type A (ZFC)].
Does the unitary group `U(ℓ²)` of a separable infinite-dimensional complex Hilbert space,
equipped with the uniform (operator-norm) topology, have Kazhdan's property `(T)`? -/
def BekkaUnitaryHilbertUniformTopologyPropertyT : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    CompleteSpace H → SeparableSpace H →
    (∃ b : ℕ → H, (∀ n, ‖b n‖ = 1) ∧ ∀ m n, m ≠ n → inner ℂ (b m) (b n) = 0) →
    ∀ (U : Type) [Group U] [TopologicalSpace U] (e : U ≃ UnitaryOp H),
      IsTopologicalGroup U →
      (∀ v : H, (e 1).val v = v) →
      (∀ a b : U, ∀ v : H, (e (a * b)).val v = (e a).val ((e b).val v)) →
      (∀ S : Set U, IsOpen S ↔ ∀ u ∈ S, ∃ ε : ℝ, 0 < ε ∧
        ∀ w : U, (∀ v : H, ‖v‖ ≤ 1 → ‖(e u).val v - (e w).val v‖ < ε) → w ∈ S) →
      HasKazhdanPropertyT U

/-- Bekka / Pestov Question 39: Kazhdan's property `(T)` for `U(ℓ²(Γ))` with uncountable `Γ`
[pearl-2007-open-problems-ii, Ch. 44, Question 39, p. 447; Type A (ZFC)].
Does the unitary group `U(H)` of a nonseparable complex Hilbert space `H`, equipped with the
strong operator topology, have Kazhdan's property `(T)`? -/
def BekkaNonseparableUnitaryHilbertStrongTopologyPropertyT : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    CompleteSpace H → ¬ SeparableSpace H →
    ∀ (U : Type) [Group U] [TopologicalSpace U] (e : U ≃ₜ UnitaryOp H),
      IsTopologicalGroup U →
      (∀ v : H, (e 1).val v = v) →
      (∀ a b : U, ∀ v : H, (e (a * b)).val v = (e a).val ((e b).val v)) →
      HasKazhdanPropertyT U

/-- Connes' Embedding Conjecture for Groups / Pestov Question 40: every countable group is
hyperlinear [pearl-2007-open-problems-ii, Ch. 44, Question 40, p. 447; Type A (ZFC)].
For a free ultrafilter `ξ` on `ℕ`, is every countable group `G` isomorphic to a subgroup of
the metric ultraproduct `U(ξ)_2` of finite-dimensional unitary groups `U(n + 1)` with the
normalized Hilbert--Schmidt metric? -/
def ConnesEmbeddingConjectureForGroupsHyperlinear : Prop :=
  ∀ (ξ : BetaNatRemainder) (G : Type) [Group G], Countable G →
    ∃ φ : ∀ n : ℕ, G → UnitaryMatrix (n + 1),
      (∀ g h : G, Tendsto
        (fun n : ℕ => Real.sqrt
          ((Finset.univ.sum (fun i : Fin (n + 1) =>
            Finset.univ.sum (fun j : Fin (n + 1) =>
              ‖matMul (φ n g).val (φ n h).val i j - (φ n (g * h)).val i j‖ ^ 2))) /
            ((n + 1 : ℕ) : ℝ)))
        (ξ.val : Filter ℕ) (𝓝 0)) ∧
      ∀ g : G, g ≠ 1 → ¬ Tendsto
        (fun n : ℕ => Real.sqrt
          ((Finset.univ.sum (fun i : Fin (n + 1) =>
            Finset.univ.sum (fun j : Fin (n + 1) =>
              ‖(φ n g).val i j - matId (n + 1) i j‖ ^ 2))) /
            ((n + 1 : ℕ) : ℝ)))
        (ξ.val : Filter ℕ) (𝓝 0)

/-- Pestov Question 42(a): Kirchberg's property for the infinite symmetric group `S_∞`
[pearl-2007-open-problems-ii, Ch. 44, Question 42(a), p. 448; Type A (ZFC)].
Does the infinite symmetric group `S_∞ = Equiv.Perm ℕ`, equipped with the Polish topology of
pointwise convergence on `ℕ`, have Kirchberg's property? -/
def PestovInfiniteSymmetricGroupKirchbergProperty : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] (e : G ≃ Equiv.Perm ℕ),
    IsTopologicalGroup G →
    (∀ a b : G, e (a * b) = e a * e b) →
    (∀ S : Set G, IsOpen S ↔ ∀ g ∈ S, ∃ F : Finset ℕ,
      ∀ h : G, (∀ n ∈ F, e h n = e g n) → h ∈ S) →
    HasKirchbergProperty G

/-! ### Chapter 52: Koszmider, Compact Spaces and Banach Spaces `C(K)` -/

/-- Koszmider Question 2(b): under `MA + ¬CH`, is `C(K)` Boolean for compacta of weight `< 𝔠`?
[pearl-2007-open-problems-ii, Ch. 52, Question 2(b), p. 570; Type B (Conditional)].
Assuming Martin's Axiom and the negation of the Continuum Hypothesis, if `K` is a compact
Hausdorff space of weight strictly less than `𝔠`, must `C(K)` be Banach-isomorphic to `C(L)`
for some totally disconnected compact Hausdorff space `L`? -/
def KoszmiderMaNotChSmallWeightCkBoolean : Prop :=
  (MartinsAxiom ∧ Cardinal.continuum.{0} ≠ ℵ₁) →
  ∀ (K : Type) [TopologicalSpace K],
    CompactSpace K → T2Space K → topWeight K < 𝔠 →
    ∃ (L : Type) (_ : TopologicalSpace L),
      CompactSpace L ∧ T2Space L ∧ TotallyDisconnectedSpace L ∧ AreBanachIsomorphicCK K L

/-- Koszmider Question 3: nonseparable Boolean `C(L)` as a subquotient of every nonseparable
`C(K)` [pearl-2007-open-problems-ii, Ch. 52, Question 3, p. 570; Type A (ZFC)].
Does every nonseparable `C(K)` (with `K` nonmetrizable compact Hausdorff) have a closed linear
subspace admitting a bounded linear surjection onto a nonseparable Boolean `C(L)`? -/
def KoszmiderNonseparableCkSubquotientBoolean : Prop :=
  ∀ (K : Type) [TopologicalSpace K],
    CompactSpace K → T2Space K → ¬ MetrizableSpace K →
    ∃ (L : Type) (_ : TopologicalSpace L) (Y : Submodule ℝ C(K, ℝ)) (T : Y → C(L, ℝ)),
      CompactSpace L ∧ T2Space L ∧ TotallyDisconnectedSpace L ∧ ¬ MetrizableSpace L ∧
      IsClosed (Y : Set C(K, ℝ)) ∧ Surjective T ∧
      (∀ f g : Y, ∀ y : L, T (f + g) y = T f y + T g y) ∧
      (∀ (c : ℝ) (f : Y) (y : L), T (c • f) y = c * T f y) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Y) (r : ℝ), 0 ≤ r →
        (∀ x : K, |f.val x| ≤ r) → ∀ y : L, |T f y| ≤ M * r

/-- Koszmider Question 5(a): consistency that `C(ω*)` is not universal for Banach spaces of
density `≤ 𝔠` [pearl-2007-open-problems-ii, Ch. 52, Question 5(a), p. 571;
Type C (Consistency)]. Is it consistent with ZFC that there is a compact Hausdorff space `K`
of weight at most `𝔠` such that `C(K)` does not embed Banach-isomorphically into `C(ω*)`? -/
def KoszmiderBetaNatRemainderNotUniversalDensityC : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K),
    CompactSpace K ∧ T2Space K ∧ topWeight K ≤ 𝔠 ∧
    ¬ ∃ T : C(K, ℝ) → C(BetaNatRemainder, ℝ), IsBoundedLinearEmbeddingCK T

/-- Koszmider Question 5(b): consistency that `C([0, ω₂])` does not embed into `C(ω*)`
[pearl-2007-open-problems-ii, Ch. 52, Question 5(b), p. 571; Type C (Consistency)].
Is it consistent with ZFC that the Banach space `C([0, ω₂])` does not embed isomorphically
into `C(ω*)`? -/
def KoszmiderBetaNatRemainderOmitsOmegaTwo : Prop :=
  ¬ ∃ T : C(Set.Iic (Ordinal.omega 2 : Ordinal.{0}), ℝ) → C(BetaNatRemainder, ℝ),
    IsBoundedLinearEmbeddingCK T

/-- Koszmider Question 8: consistency that every Boolean Grothendieck `C(K)` has the Nikodým
property [pearl-2007-open-problems-ii, Ch. 52, Question 8, p. 573; Type C (Consistency)].
Is it consistent with ZFC that every totally disconnected compact Hausdorff space `K` whose
`C(K)` has the Grothendieck property also has the Nikodým property? -/
def KoszmiderConsistentGrothendieckImpliesNikodym : Prop :=
  ∀ (K : Type) [TopologicalSpace K],
    CompactSpace K → T2Space K → TotallyDisconnectedSpace K →
    IsGrothendieckCK K → IsNikodymCK K

/-- Koszmider Question 9: consistency that no totally disconnected `K` with Talagrand's
property `(*)` has the Grothendieck property
[pearl-2007-open-problems-ii, Ch. 52, Question 9, p. 573; Type C (Consistency)].
Is it consistent with ZFC that no totally disconnected compact Hausdorff space `K` whose
clopen algebra carries a countable-Maharam-type finitely additive measure `lam` dominating a
sequence of functionals witnessing failure of Nikodým has the Grothendieck property? -/
def KoszmiderConsistentPropertyStarNotGrothendieck : Prop :=
  ∀ (K : Type) [TopologicalSpace K],
    CompactSpace K → T2Space K → TotallyDisconnectedSpace K →
    (∃ (lam : Set K → ℝ) (A₀ : Set (Set K)) (μ : ℕ → (C(K, ℝ) →L[ℝ] ℝ)),
      A₀.Countable ∧ (∀ U ∈ A₀, IsClopen U) ∧
      lam ∅ = 0 ∧ lam univ = 1 ∧ (∀ U : Set K, IsClopen U → 0 ≤ lam U) ∧
      (∀ U V : Set K, IsClopen U → IsClopen V → Disjoint U V → lam (U ∪ V) = lam U + lam V) ∧
      (∀ U : Set K, IsClopen U → ∀ ε : ℝ, 0 < ε →
        ∃ V ∈ A₀, lam ((U \ V) ∪ (V \ U)) < ε) ∧
      (∀ U : Set K, IsClopen U → ∀ f : C(K, ℝ),
        (∀ x : K, (x ∈ U → f x = 1) ∧ (x ∉ U → f x = 0)) →
        ∃ B : ℝ, ∀ n : ℕ, |μ n f| ≤ B) ∧
      (¬ ∃ M : ℝ, ∀ (n : ℕ) (f : C(K, ℝ)), (∀ x : K, |f x| ≤ 1) → |μ n f| ≤ M) ∧
      (∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ U : Set K, IsClopen U → lam U < δ → ∀ f : C(K, ℝ),
          (∀ x : K, (x ∈ U → f x = 1) ∧ (x ∉ U → f x = 0)) → |μ n f| < ε)) →
    ¬ IsGrothendieckCK K

/-- Koszmider Question 10(a) (`ni = p`): equality of the Nikodým cardinal `ni` and `𝔭`
[pearl-2007-open-problems-ii, Ch. 52, Question 10(a), p. 573; Type A (ZFC)].
Does the minimum infinite weight `ni` of a totally disconnected compactum with the Nikodým
property equal the pseudo-intersection number `𝔭` in ZFC? -/
def KoszmiderNiEqP : Prop :=
  minNikodymWeight = pseudoIntersectionNumber

/-- Koszmider Question 10(a) (`vhs = p`): equality of the Vitali--Hahn--Saks cardinal `vhs`
and `𝔭` [pearl-2007-open-problems-ii, Ch. 52, Question 10(a), p. 573; Type A (ZFC)].
Does the minimum infinite weight `vhs` of a totally disconnected compactum with the
Vitali--Hahn--Saks property equal `𝔭` in ZFC? -/
def KoszmiderVhsEqP : Prop :=
  minVhsWeight = pseudoIntersectionNumber

/-- Koszmider Question 10(a) (`gr = vhs`): equality of `gr` and `vhs`
[pearl-2007-open-problems-ii, Ch. 52, Question 10(a), p. 573; Type A (ZFC)].
Does the Grothendieck cardinal invariant `gr` equal the Vitali--Hahn--Saks cardinal
invariant `vhs` in ZFC? -/
def KoszmiderGrEqVhs : Prop :=
  minGrothendieckWeight = minVhsWeight

/-- Koszmider Question 11: subsequential completeness without a continuum-sized independent
family [pearl-2007-open-problems-ii, Ch. 52, Question 11, p. 574; Type C (Consistency)].
Is it consistent with ZFC that there exists a totally disconnected compact Hausdorff space `K`
whose clopen algebra has the subsequential completeness property yet admits no independent
family of clopen subsets of cardinality `𝔠`? -/
def KoszmiderSubsequentialCompleteNoIndependentC : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K),
    CompactSpace K ∧ T2Space K ∧ TotallyDisconnectedSpace K ∧ Infinite K ∧
    (∀ U : ℕ → Set K, (∀ n, IsClopen (U n)) → Pairwise (fun m n => Disjoint (U m) (U n)) →
      ∃ M : Set ℕ, M.Infinite ∧ IsOpen (closure (⋃ n ∈ M, U n))) ∧
    ¬ ∃ ℐ : Set (Set K), #ℐ = 𝔠 ∧ (∀ U ∈ ℐ, IsClopen U) ∧
      ∀ (F G : Finset (Set K)), (↑F : Set (Set K)) ⊆ ℐ → (↑G : Set (Set K)) ⊆ ℐ →
        Disjoint F G → ((⋂ U ∈ F, U) ∩ (⋂ V ∈ G, Vᶜ)).Nonempty

/-- Koszmider Question 15: consistency that every Banach space has an infinite-dimensional
complemented subspace of density `≤ 𝔠`
[pearl-2007-open-problems-ii, Ch. 52, Question 15, p. 576; Type C (Consistency)].
Is it consistent with ZFC that every infinite-dimensional real Banach space admits an
infinite-dimensional complemented closed subspace of density at most `𝔠`? -/
def KoszmiderConsistentEveryCkHasComplementedDensityC : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], CompleteSpace X →
    (¬ ∃ (n : ℕ) (v : Fin n → X), ∀ x : X, ∃ c : Fin n → ℝ,
      x = Finset.univ.sum (fun i => c i • v i)) →
    ∃ P : X →L[ℝ] X, (∀ x : X, P (P x) = P x) ∧
      (¬ ∃ (n : ℕ) (v : Fin n → X), ∀ x : X, ∃ c : Fin n → ℝ,
        P x = Finset.univ.sum (fun i => c i • v i)) ∧
      topDensity (range P) ≤ 𝔠

/-- Argyros / Koszmider Question 16: cardinal bound on the density of indecomposable Banach
spaces [pearl-2007-open-problems-ii, Ch. 52, Question 16, p. 576; Type A (ZFC)].
Does there exist a cardinal `κ` bounding the density of every indecomposable real Banach
space? -/
def ArgyrosDensityBoundIndecomposableBanach : Prop :=
  ∃ κ : Cardinal.{0}, ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], CompleteSpace X →
    (¬ ∃ (n : ℕ) (v : Fin n → X), ∀ x : X, ∃ c : Fin n → ℝ,
      x = Finset.univ.sum (fun i => c i • v i)) →
    (∀ P : X →L[ℝ] X, (∀ x : X, P (P x) = P x) →
      (∃ (n : ℕ) (v : Fin n → X), ∀ x : X, ∃ c : Fin n → ℝ,
        P x = Finset.univ.sum (fun i => c i • v i)) ∨
      (∃ (n : ℕ) (v : Fin n → X), ∀ x : X, P x = 0 → ∃ c : Fin n → ℝ,
        x = Finset.univ.sum (fun i => c i • v i))) →
    topDensity X ≤ κ

/-- Koszmider Question 20: consistency that `C(ω*) ≃ ℓ_∞ / c₀` is not primary
[pearl-2007-open-problems-ii, Ch. 52, Question 20, p. 577; Type C (Consistency)].
Is it consistent with ZFC that `C(ω*)` decomposes as a Banach direct sum `A ⊕ B` in which
neither `A` nor `B` is Banach-isomorphic to `C(ω*)`? -/
def KoszmiderConsistentComegaStarNotPrimary : Prop :=
  ∃ P : C(BetaNatRemainder, ℝ) →L[ℝ] C(BetaNatRemainder, ℝ),
    (∀ f, P (P f) = P f) ∧
    (¬ ∃ T S : C(BetaNatRemainder, ℝ) →L[ℝ] C(BetaNatRemainder, ℝ),
      (∀ f, S (T f) = f) ∧ ∀ f, T (S f) = P f) ∧
    (¬ ∃ T S : C(BetaNatRemainder, ℝ) →L[ℝ] C(BetaNatRemainder, ℝ),
      (∀ f, S (T f) = f) ∧ ∀ f, T (S f) = f - P f)

/-- Koszmider Question 21: consistency of splitting `ω*` into two open sets meeting at one
boundary point neither with closure homeomorphic to `ω*`
[pearl-2007-open-problems-ii, Ch. 52, Question 21, p. 577; Type C (Consistency)].
Is it consistent with ZFC that there exist `p ∈ ω*` and disjoint open sets `X, Y ⊆ ω*` such
that `closure X ∩ closure Y = {p}`, `closure X ∪ closure Y = univ`, and neither `closure X`
nor `closure Y` is homeomorphic to `ω*`? -/
def KoszmiderConsistentOmegaStarOpenSplitNotHomeo : Prop :=
  ∃ (p : BetaNatRemainder) (X Y : Set BetaNatRemainder),
    IsOpen X ∧ IsOpen Y ∧ Disjoint X Y ∧
    closure X ∩ closure Y = {p} ∧ closure X ∪ closure Y = univ ∧
    ¬ Nonempty (closure X ≃ₜ BetaNatRemainder) ∧
    ¬ Nonempty (closure Y ≃ₜ BetaNatRemainder)

/-! ### Chapter 53: Okunev, Tightness and `t`-Equivalence -/

/-- Okunev Problem 1: preservation of tightness by `M`-equivalence for normal spaces
[pearl-2007-open-problems-ii, Ch. 53, Problem 1, p. 581; Type A (ZFC)].
If `X` and `Y` are normal `M`-equivalent Tychonoff spaces, must `t(X) = t(Y)`? -/
def OkunevMEquivNormalTightnessEqual : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → NormalSpace X → NormalSpace Y →
    AreMEquivalent X Y → topTightness X = topTightness Y

/-- Okunev Problem 2 (`M`-equivalence): preservation of tightness by `M`-equivalence for
`σ`-compact spaces [pearl-2007-open-problems-ii, Ch. 53, Problem 2, p. 582; Type A (ZFC)].
If `X` and `Y` are `M`-equivalent `σ`-compact Tychonoff spaces, must `t(X) = t(Y)`? -/
def OkunevMEquivSigmaCompactTightnessEqual : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → SigmaCompactSpace X → SigmaCompactSpace Y →
    AreMEquivalent X Y → topTightness X = topTightness Y

/-- Okunev Problem 4 (`M`-equivalence): preservation of tightness by `M`-equivalence for
Lindelöf spaces [pearl-2007-open-problems-ii, Ch. 53, Problem 4, p. 582; Type A (ZFC)].
If `X` and `Y` are `M`-equivalent Lindelöf Tychonoff spaces, must `t(X) = t(Y)`? -/
def OkunevMEquivLindelofTightnessEqual : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → LindelofSpace X → LindelofSpace Y →
    AreMEquivalent X Y → topTightness X = topTightness Y

/-- Okunev Problem 4 (`l`-equivalence): preservation of tightness by `l`-equivalence for
Lindelöf spaces [pearl-2007-open-problems-ii, Ch. 53, Problem 4, p. 582; Type A (ZFC)].
If `X` and `Y` are `l`-equivalent Lindelöf Tychonoff spaces, must `t(X) = t(Y)`? -/
def OkunevLEquivLindelofTightnessEqual : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → LindelofSpace X → LindelofSpace Y →
    AreLEquivalent X Y → topTightness X = topTightness Y

/-- Okunev Problem 4 (`t`-equivalence): preservation of tightness by `t`-equivalence for
Lindelöf spaces [pearl-2007-open-problems-ii, Ch. 53, Problem 4, p. 582; Type A (ZFC)].
If `X` and `Y` are `t`-equivalent Lindelöf Tychonoff spaces, must `t(X) = t(Y)`? -/
def OkunevTEquivLindelofTightnessEqual : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → LindelofSpace X → LindelofSpace Y →
    AreTEquivalent X Y → topTightness X = topTightness Y

/-- Okunev Problem 5 (`M`-equivalence): preservation of tightness by `M`-equivalence for
paracompact spaces [pearl-2007-open-problems-ii, Ch. 53, Problem 5, p. 582; Type A (ZFC)].
If `X` and `Y` are `M`-equivalent paracompact Tychonoff spaces, must `t(X) = t(Y)`? -/
def OkunevMEquivParacompactTightnessEqual : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → ParacompactSpace X → ParacompactSpace Y →
    AreMEquivalent X Y → topTightness X = topTightness Y

/-- Okunev Problem 5 (`l`-equivalence): preservation of tightness by `l`-equivalence for
paracompact spaces [pearl-2007-open-problems-ii, Ch. 53, Problem 5, p. 582; Type A (ZFC)].
If `X` and `Y` are `l`-equivalent paracompact Tychonoff spaces, must `t(X) = t(Y)`? -/
def OkunevLEquivParacompactTightnessEqual : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → ParacompactSpace X → ParacompactSpace Y →
    AreLEquivalent X Y → topTightness X = topTightness Y

/-- Okunev Problem 5 (`t`-equivalence): preservation of tightness by `t`-equivalence for
paracompact spaces [pearl-2007-open-problems-ii, Ch. 53, Problem 5, p. 582; Type A (ZFC)].
If `X` and `Y` are `t`-equivalent paracompact Tychonoff spaces, must `t(X) = t(Y)`? -/
def OkunevTEquivParacompactTightnessEqual : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → ParacompactSpace X → ParacompactSpace Y →
    AreTEquivalent X Y → topTightness X = topTightness Y

/-- Okunev Problem 2 (`t*` bound): tightness of `Y` bounded by `t*(X) = sup_n t(X^n)` for
`t`-equivalent `σ`-compact spaces
[pearl-2007-open-problems-ii, Ch. 53, Problem 2 remark, p. 582; Type A (ZFC)].
If `X` and `Y` are `t`-equivalent `σ`-compact Tychonoff spaces, must
`t(Y) ≤ sup_{n : ℕ} t(X^n)`? -/
def OkunevTEquivSigmaCompactTightnessLeSupPowerTightness : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → SigmaCompactSpace X → SigmaCompactSpace Y →
    AreTEquivalent X Y → topTightness Y ≤ ⨆ n : ℕ, topTightness (Fin n → X)

/-- Okunev Problem 4 (`t*` bound): tightness of `Y` bounded by `t*(X) = sup_n t(X^n)` for
`t`-equivalent Lindelöf spaces
[pearl-2007-open-problems-ii, Ch. 53, Problem 4 remark, p. 582; Type A (ZFC)].
If `X` and `Y` are `t`-equivalent Lindelöf Tychonoff spaces, must
`t(Y) ≤ sup_{n : ℕ} t(X^n)`? -/
def OkunevTEquivLindelofTightnessLeSupPowerTightness : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y → LindelofSpace X → LindelofSpace Y →
    AreTEquivalent X Y → topTightness Y ≤ ⨆ n : ℕ, topTightness (Fin n → X)

/-! ### Chapter 55: Tkachuk, Metacompactness in Function Spaces (Remaining Variants) -/

/-- Tkachuk Problem 13 (general-space variant): closed subspaces of spaces with metacompact
`C_p(X)` [pearl-2007-open-problems-ii, Ch. 55, Problem 13 remark, p. 597; Type A (ZFC)].
If `X` is a Tychonoff space with metacompact `C_p(X)` and `Y ⊆ X` is a closed subspace, must
`C_p(Y)` be metacompact? -/
def TkachukCpMetacompactGeneralClosedSubspace : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T35Space X → MetacompactSpace (CpSpace X) →
    ∀ Y : Set X, IsClosed Y → MetacompactSpace (CpSpace Y)

/-- Tkachuk Problem 14 (general-space variant): metacompactness of `C_p(X, [0, 1])` implies
metacompactness of `C_p(X)`
[pearl-2007-open-problems-ii, Ch. 55, Problem 14 remark, p. 597; Type A (ZFC)].
For every Tychonoff space `X`, if `C_p(X, [0, 1])` is metacompact, must `C_p(X)` be
metacompact? -/
def TkachukCpUnitIntervalMetacompactGeneralImpliesCp : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T35Space X → MetacompactSpace {f : X → Set.Icc (0 : ℝ) 1 // Continuous f} →
    MetacompactSpace (CpSpace X)

/-! ### Follow-up formulations for faithful-as-printed statements -/

/-- Megrelishvili Question 2.5 (almost-transitive / dense-orbit follow-up to `TBE-OP-2409`,
proposed by V. Pestov, *Adv. Math.* 311 (2017), §6.5)
[pearl-2007-open-problems-ii, Ch. 43, Question 2.5, p. 424; Type A (ZFC)].
For every separable reflexive real Banach space `V` whose linear isometry group `Is(V)` has a
norm-dense orbit in the unit sphere `S_V`, does every bounded right-uniformly continuous function
on `S_V` (for the action of `Is(V)` with the strong operator topology) extend continuously to the
closed unit ball `B_V` in the weak topology? -/
def MegrelishviliAlmostTransitiveReflexiveSphereMaximalCompactificationWeakBall : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
    IsReflexiveBanach V → SeparableSpace V →
    ∀ (G : Type) [Group G] [TopologicalSpace G] (e : G ≃ₜ LinIsoOp V),
      IsTopologicalGroup G →
      (∀ v : V, (e 1).val v = v) →
      (∀ a b : G, ∀ v : V, (e (a * b)).val v = (e a).val ((e b).val v)) →
      let S : Set V := {v : V | ‖v‖ = 1}
      let B : Set V := {v : V | ‖v‖ ≤ 1}
      let actS : G → S → S := fun g x =>
        ⟨(e g).val x.val, ((e g).property.right.right.right x.val).trans x.property⟩
      (∃ x₀ : S, Dense (Set.range fun g : G => actS g x₀)) →
      ∀ f : S → ℝ, IsRUCGFunc actS f →
        ∃ F : B → ℝ,
          @Continuous B ℝ (TopologicalSpace.induced (Subtype.val : B → V)
            (⨅ φ : V →L[ℝ] ℝ, TopologicalSpace.induced (φ : V → ℝ) inferInstance)) _ F ∧
          ∀ x : S, F ⟨x.val, le_of_eq x.property⟩ = f x

/-- Megrelishvili Question 2.5 (transitive-sphere follow-up to `TBE-OP-2409`)
[pearl-2007-open-problems-ii, Ch. 43, Question 2.5, p. 424; Type A (ZFC)].
For every separable reflexive real Banach space `V` whose linear isometry group `Is(V)` acts
transitively on the unit sphere `S_V`, does every bounded right-uniformly continuous function on
`S_V` (for the action of `Is(V)` with the strong operator topology) extend continuously to the
closed unit ball `B_V` in the weak topology? -/
def MegrelishviliTransitiveReflexiveSphereMaximalCompactificationWeakBall : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V],
    IsReflexiveBanach V → SeparableSpace V →
    ∀ (G : Type) [Group G] [TopologicalSpace G] (e : G ≃ₜ LinIsoOp V),
      IsTopologicalGroup G →
      (∀ v : V, (e 1).val v = v) →
      (∀ a b : G, ∀ v : V, (e (a * b)).val v = (e a).val ((e b).val v)) →
      let S : Set V := {v : V | ‖v‖ = 1}
      let B : Set V := {v : V | ‖v‖ ≤ 1}
      let actS : G → S → S := fun g x =>
        ⟨(e g).val x.val, ((e g).property.right.right.right x.val).trans x.property⟩
      (∀ x y : S, ∃ g : G, actS g x = y) →
      ∀ f : S → ℝ, IsRUCGFunc actS f →
        ∃ F : B → ℝ,
          @Continuous B ℝ (TopologicalSpace.induced (Subtype.val : B → V)
            (⨅ φ : V →L[ℝ] ℝ, TopologicalSpace.induced (φ : V → ℝ) inferInstance)) _ F ∧
          ∀ x : S, F ⟨x.val, le_of_eq x.property⟩ = f x

/-- Dikranjan--Shakhmatov Problem 44 (below-continuum family follow-up to `TBE-OP-3574`)
[pearl-2007-open-problems-ii, Ch. 41, Problem 44, p. 398; Type C (Consistency)].
For an abelian group `G` with `#G ≤ 2^𝔠` and a family `ℰ` of subsets with `#ℰ < 𝔠`, does
there exist a precompact Hausdorff group topology realizing the `T_G`-closure of every
`E ∈ ℰ`? -/
def DikranjanShakhmatovRealisingAbelianZariskiClosuresLtContinuum : Prop :=
  ∀ (G : Type) [CommGroup G], #G ≤ (2 : Cardinal.{0}) ^ 𝔠 →
    ∀ ℰ : Set (Set G), #ℰ < 𝔠 →
    ∃ t : TopologicalSpace G, @IsPrecompactGroup G _ t ∧ @T2Space G t ∧
      ∀ A ∈ ℰ, @closure G t A =
        ⋂₀ {F : Set G | A ⊆ F ∧ IsAlgebraicSet F}

end TopologyByExample.OpenProblems.Opit2Ch38To55
