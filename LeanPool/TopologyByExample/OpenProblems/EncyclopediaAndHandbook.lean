/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.OpenProblems.DefinitionsExt

/-!
# Open Problems from the *Encyclopedia of General Topology*, *Handbook of Set-Theoretic Topology*,
Juhász (1980), Srivastava (1998), and Gao (2009)

This module exhaustively formalizes the remaining genuinely open pure-topology,
set-theoretic-topology, and descriptive-set-theory problems from five major reference works:

1. *Encyclopedia of General Topology* (`encyclopedia-general-topology`, Hart–Nagata–Vaughan);
2. *Handbook of Set-Theoretic Topology* (`handbook-set-theoretic-topology`, Kunen–Vaughan);
3. I. Juhász, *Cardinal Functions in Topology – Ten Years Later* (`juhasz-1980-cardinal`);
4. S. M. Srivastava, *A Course on Borel Sets* (`srivastava-1998-borel-sets`);
5. S. Gao, *Invariant Descriptive Set Theory* (`gao-2009-invariant-descriptive-set-theory`).

Problems already formalized in earlier modules of `TopologyByExample.OpenProblems` and problems
settled between 1980 and 2026 (such as Malliaris–Shelah `𝔭 = 𝔱`, Moore's ZFC L-space and
5-element basis, Balogh's size-`𝔠` Dowker space and supercompact locally compact CWN result,
Gruenhage–Koszmider, Daniels–Gruenhage, Dow's size-`ℵ₁` reflection, Bell's first-countable
compact non-`ω*`-image, Todorčević's ccc Rosenthal compacta, Gruenhage/Sokolov on Gul'ko
compacta, Nikiel's conjecture, Hoehn's span-zero counterexample, Manolescu's triangulation
disproof, Avilés–Koszmider on RN-compacta, Zielinski's compact-homeomorphism theorem, and
Paolini–Shelah on Borel completeness of countable torsion-free abelian groups) are excluded.

All statements are purely definitional (`def` / `abbrev`) with complete, self-contained types.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open TopologyByExample TopologyByExample.SelectionPrinciples TopologyByExample.OpenProblems
open TopologyByExample.CardinalCharacteristics TopologyByExample.SetTheory
open scoped Cardinal

namespace TopologyByExample.OpenProblems.EncyclopediaAndHandbook

universe u v

/-! ## Local Helper Abbreviations -/

/-- The box product topology on an indexed product `∀ i, X i`. -/
abbrev boxTopology {ι : Type u} (X : ι → Type v) [∀ i, TopologicalSpace (X i)] :
    TopologicalSpace (∀ i, X i) :=
  generateFrom {S : Set (∀ i, X i) |
    ∃ U : ∀ i, Set (X i), (∀ i, IsOpen (U i)) ∧ S = Set.pi univ U}

/-- The `Σ`-product subspace of `ω₁ → OnePoint ℕ` consisting of functions equal to `∞`
on all but countably many coordinates, equipped with the subspace topology from the box
product `□^{ω₁}(ω + 1)`. -/
abbrev BoxSigmaOmegaOne : Type :=
  {f : TopologyByExample.OmegaOne → OnePoint ℕ //
    {α : TopologyByExample.OmegaOne | f α ≠ OnePoint.infty}.Countable}

/-- The subspace topology on `BoxSigmaOmegaOne` inherited from `boxTopology`. -/
abbrev boxSigmaOmegaOneTop : TopologicalSpace BoxSigmaOmegaOne :=
  TopologicalSpace.induced Subtype.val
    (boxTopology (fun _ : TopologyByExample.OmegaOne => OnePoint ℕ))

/-- A Tychonoff space is *Dieudonné complete* if it admits a compatible complete uniformity. -/
abbrev IsDieudonneComplete (X : Type u) [t : TopologicalSpace X] : Prop :=
  T35Space X ∧ ∃ u : UniformSpace X, u.toTopologicalSpace = t ∧ @CompleteSpace X u

/-- A Hausdorff space is a *topological `n`-manifold* (without boundary) if it is second-countable
and locally homeomorphic to `ℝ^n`. -/
abbrev IsMetricNManifold (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ (Fin n → ℝ))

/-- A Hausdorff space is a *general (possibly non-metrizable) `n`-manifold* if every point has an
open neighborhood homeomorphic to `ℝ^n`. -/
abbrev IsGeneralNManifold (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ (Fin n → ℝ))

/-- A metrizable space `X` is an *absolute retract for metrizable spaces* (`AR(M)`) if whenever `X`
embeds as a closed subspace of a metrizable space `Y`, there is a continuous retraction of `Y`
onto the image of `X`. -/
abbrev IsMetricAR (X : Type) [TopologicalSpace X] : Prop :=
  MetrizableSpace X ∧ Nonempty X ∧
    ∀ (Y : Type) [TopologicalSpace Y], MetrizableSpace Y →
      ∀ e : X → Y, IsClosedEmbedding e →
        ∃ r : Y → X, Continuous r ∧ ∀ x : X, r (e x) = x

/-- A metrizable space `X` is an *absolute neighborhood retract for metrizable spaces* (`ANR(M)`)
if whenever `X` embeds as a closed subspace of a metrizable space `Y`, there is an open
neighborhood of `range e` in `Y` that retracts continuously onto `X`. -/
abbrev IsMetricANR (X : Type) [TopologicalSpace X] : Prop :=
  MetrizableSpace X ∧
    ∀ (Y : Type) [TopologicalSpace Y], MetrizableSpace Y →
      ∀ e : X → Y, IsClosedEmbedding e →
        ∃ (U : Set Y) (r : U → X) (_ : IsOpen U) (hU : range e ⊆ U),
          Continuous r ∧ ∀ x : X, r ⟨e x, hU ⟨x, rfl⟩⟩ = x

/-- A real vector space with a topology making addition and scalar multiplication continuous. -/
abbrev IsRealTvs (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  Continuous (fun p : E × E => p.fst + p.snd) ∧
    Continuous (fun p : ℝ × E => p.fst • p.snd)

/-- Convexity of a subset of a real vector space. -/
abbrev IsConvexSubset {E : Type u} [AddCommGroup E] [Module ℝ E] (C : Set E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • y ∈ C

/-- A function `f : X → Y` is a *connectivity function* if the graph of `f` restricted to every
connected subset `C ⊆ X` is connected in `X × Y`. -/
abbrev IsConnectivityMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ C : Set X, IsConnected C → IsConnected {p : X × Y | p.fst ∈ C ∧ p.snd = f p.fst}

/-- A function `f : ℝ → ℝ` is *extendable* if there exists a connectivity function
`F : ℝ × Icc (0 : ℝ) 1 → ℝ` such that `F (x, 0) = f x` for all `x ∈ ℝ`. -/
abbrev IsExtendableReal (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ × Icc (0 : ℝ) 1 → ℝ, IsConnectivityMap F ∧
    ∀ x : ℝ, F (x, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x

/-- A function `f : ℝ → ℝ` is an *everywhere-finite derivative* if there is `F : ℝ → ℝ`
whose difference quotient at every `x` tends to `f x`. -/
abbrev IsEverywhereDerivative (f : ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, ∀ x : ℝ,
    Tendsto (fun h : ℝ => (F (x + h) - F x) / h) (𝓝[≠] 0) (𝓝 (f x))

/-- A function `f : ℝ → ℝ` is *weakly symmetrically continuous* at `x` if there is a sequence
`h_n → 0` of nonzero reals with `f (x + h_n) - f (x - h_n) → 0`. -/
abbrev IsWeaklySymmContAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ h : ℕ → ℝ, (∀ n, h n ≠ 0) ∧ Tendsto h atTop (𝓝 0) ∧
    Tendsto (fun n => f (x + h n) - f (x - h n)) atTop (𝓝 0)

/-- The canonical pointwise uniformity on `CpSpace X`. -/
abbrev cpUniformity (X : Type u) [TopologicalSpace X] : UniformSpace (CpSpace X) :=
  UniformSpace.comap (fun f : CpSpace X => f.val) (Pi.uniformSpace (fun _ : X => ℝ))

/-- Two spaces are *`u`-equivalent* if `C_p(X)` and `C_p(Y)` are uniformly homeomorphic with
respect to their pointwise uniformities. -/
abbrev AreUEquivalent (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  letI := cpUniformity X
  letI := cpUniformity Y
  ∃ e : CpSpace X ≃ CpSpace Y, UniformContinuous e ∧ UniformContinuous e.symm

/-- A compact Hausdorff space is *Dugundji compact* (`AE(0)`) if every continuous map from a
closed subset of a Cantor cube `{0, 1}^κ` into `X` extends continuously to `{0, 1}^κ`. -/
abbrev IsDugundjiCompact (X : Type) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ T2Space X ∧
    ∀ (I : Type) (F : Set (I → Bool)) (f : F → X),
      IsClosed F → Continuous f →
        ∃ g : (I → Bool) → X, Continuous g ∧ ∀ x : F, g x.val = f x

/-- A Hausdorff space is *supercompact* if it admits a closed subbase `𝒮` that is binary:
every pairwise-intersecting (linked) subfamily of `𝒮` has nonempty intersection. -/
abbrev IsSupercompact (X : Type u) [t : TopologicalSpace X] : Prop :=
  T2Space X ∧
    ∃ 𝒮 : Set (Set X), (∀ S ∈ 𝒮, IsClosed S) ∧
      (TopologicalSpace.generateFrom {U : Set X | Uᶜ ∈ 𝒮} = t) ∧
      ∀ ℱ : Set (Set X), ℱ ⊆ 𝒮 → (∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B).Nonempty) → (⋂₀ ℱ).Nonempty

/-- The weak topology on a real normed space `E`, induced by all continuous linear functionals. -/
abbrev weakTop (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : TopologicalSpace E :=
  TopologicalSpace.induced (fun x : E => fun φ : E →L[ℝ] ℝ => φ x) inferInstance

/-- A real Banach space `E` is *`σ`-fragmentable* if for every `ε > 0`, `E` is a countable union
of sets `E_n` each having the property that every nonempty subset `A ⊆ E_n` has a nonempty
relatively weakly open subset of norm diameter `< ε`. -/
abbrev IsSigmaFragmentable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ F : ℕ → Set E, (⋃ n, F n) = univ ∧
      ∀ n, ∀ A : Set E, A ⊆ F n → A.Nonempty →
        ∃ U : Set E, @IsOpen E (weakTop E) U ∧ (A ∩ U).Nonempty ∧
          ∀ x ∈ A ∩ U, ∀ y ∈ A ∩ U, dist x y < ε

/-- A space is *weakly submetacompact* (`θ`-refinable) if every open cover has a sequence of open
refinements such that every point has finite order in at least one refinement. -/
abbrev IsWeaklySubmetacompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), IsOpenCover 𝒰 →
    ∃ 𝒱 : ℕ → Set (Set X),
      (∀ n, IsOpenCover (𝒱 n) ∧ ∀ V ∈ 𝒱 n, ∃ U ∈ 𝒰, V ⊆ U) ∧
      ∀ x : X, ∃ n, {V ∈ 𝒱 n | x ∈ V}.Finite

/-- A family of subsets of `X` is *hereditarily closure-preserving* if every choice of subsets
`B i ⊆ A i` forms a closure-preserving family. -/
abbrev IsHereditarilyClosurePreserving {X : Type u} [TopologicalSpace X] {ι : Type v}
    (A : ι → Set X) : Prop :=
  ∀ B : ι → Set X, (∀ i, B i ⊆ A i) → IsClosurePreserving B

/-- The midset of two distinct points `x, y` in a metric space. -/
abbrev midset {X : Type u} [MetricSpace X] (x y : X) : Set X :=
  {z : X | dist x z = dist y z}

/-- The unit `n`-sphere in `ℝ^{n+1}`. -/
abbrev UnitSphere (n : ℕ) : Type :=
  {x : Fin (n + 1) → ℝ // (∑ i : Fin (n + 1), (x i) ^ 2) = 1}

/-- The metrizability degree `m(X)` of `X`: the least infinite cardinal `κ` such that `X` has an
open base that is a union of `κ` discrete families of open sets. -/
noncomputable abbrev metrizabilityDegree (X : Type) [TopologicalSpace X] : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ℵ₀ ≤ κ ∧
    ∃ (I : Type) (ℬ : I → Set (Set X)), #I ≤ κ ∧
      (∀ i, ∀ U ∈ ℬ i, IsOpen U) ∧
      (∀ i, IsDiscreteFamily (fun U : ℬ i => U.val)) ∧
      IsTopologicalBasis (⋃ i, ℬ i)}

/-- The uniform weight `u(X)` of a Tychonoff space `X`: the least infinite cardinal `κ` such that
`X` has an open base that is a union of `κ` discrete families of cozero sets. -/
noncomputable abbrev uniformWeight (X : Type) [TopologicalSpace X] : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ℵ₀ ≤ κ ∧
    ∃ (I : Type) (ℬ : I → Set (Set X)), #I ≤ κ ∧
      (∀ i, ∀ U ∈ ℬ i, IsCozeroSet U) ∧
      (∀ i, IsDiscreteFamily (fun U : ℬ i => U.val)) ∧
      IsTopologicalBasis (⋃ i, ℬ i)}

/-- A space is a *`wΔ`-space* if it admits a sequence `(𝒰_n)` of open covers such that whenever
`x_n ∈ st(x, 𝒰_n)` for all `n`, the sequence `(x_n)` has a cluster point. -/
abbrev IsWDeltaSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ 𝒰 : ℕ → Set (Set X), (∀ n, IsOpenCover (𝒰 n)) ∧
    ∀ (x : X) (s : ℕ → X), (∀ n, s n ∈ starPoint x (𝒰 n)) →
      ∃ y : X, MapClusterPt y atTop s

/-- A space is *`ω_μ`-stratifiable* (`ω_μ`-`M₃`) for an infinite regular cardinal `κ` if it is
`κ`-additive (intersections of fewer than `κ` open sets are open) and there is a `κ`-indexed
operator `G` assigning to each closed set `F` and `α < κ.ord` an open set `G F α ⊇ F`
monotonically in `F` with `⋂ α, closure (G F α) = F`. -/
abbrev IsKappaStratifiable (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  T1Space X ∧
    (∀ 𝒰 : Set (Set X), #𝒰 < κ → (∀ U ∈ 𝒰, IsOpen U) → IsOpen (⋂₀ 𝒰)) ∧
    ∃ G : Set X → κ.ord.ToType → Set X,
      (∀ F, IsClosed F → ∀ α, IsOpen (G F α) ∧ F ⊆ G F α) ∧
      (∀ F₁ F₂, IsClosed F₁ → IsClosed F₂ → F₁ ⊆ F₂ → ∀ α, G F₁ α ⊆ G F₂ α) ∧
      (∀ F, IsClosed F → (⋂ α, closure (G F α)) = F)

/-- A space is *`ω_μ`-`M₁`* (`κ`-`M₁`) if it is `T₃` and has a base which is a union of `κ`
closure-preserving families of open sets. -/
abbrev IsKappaM1 (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ T1Space X ∧
    ∃ (I : Type) (ℬ : I → Set (Set X)), #I ≤ κ ∧
      (∀ i, ∀ U ∈ ℬ i, IsOpen U) ∧
      (∀ i, IsClosurePreserving (fun U : ℬ i => U.val)) ∧
      IsTopologicalBasis (⋃ i, ℬ i)

/-- A space is *`ω_μ`-`M₂`* (`κ`-`M₂`) if it is `T₃` and has a quasi-base which is a union of `κ`
closure-preserving families of closed sets. -/
abbrev IsKappaM2 (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ T1Space X ∧
    ∃ (I : Type) (ℱ : I → Set (Set X)), #I ≤ κ ∧
      (∀ i, ∀ F ∈ ℱ i, IsClosed F) ∧
      (∀ i, IsClosurePreserving (fun F : ℱ i => F.val)) ∧
      ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
        ∃ i, ∃ F ∈ ℱ i, x ∈ interior F ∧ F ⊆ U

/-- A space is *`ω_μ`-`M₀`* (`κ`-`M₀`) if it is `T₁` and has a base of clopen sets that is a
union of `κ` closure-preserving families. -/
abbrev IsKappaM0 (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  T1Space X ∧
    ∃ (I : Type) (ℬ : I → Set (Set X)), #I ≤ κ ∧
      (∀ i, ∀ U ∈ ℬ i, IsClopen U) ∧
      (∀ i, IsClosurePreserving (fun U : ℬ i => U.val)) ∧
      IsTopologicalBasis (⋃ i, ℬ i)

/-- A space is *`ω_μ`-Nagata* (`κ`-Nagata) if it is `T₁`, `κ`-additive (intersections of fewer
than `κ` open sets are open), and admits `κ`-indexed open neighborhood assignments `U_α(x), V_α(x)`
such that `{U_α(x)}` is a local base at `x` and `V_α(x) ∩ V_α(y) ≠ ∅ → y ∈ U_α(x)`. -/
abbrev IsKappaNagata (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  T1Space X ∧
    (∀ 𝒰 : Set (Set X), #𝒰 < κ → (∀ U ∈ 𝒰, IsOpen U) → IsOpen (⋂₀ 𝒰)) ∧
    ∃ U V : X → κ.ord.ToType → Set X,
      (∀ x α, IsOpen (U x α) ∧ x ∈ U x α ∧ IsOpen (V x α) ∧ x ∈ V x α) ∧
      (∀ x W, IsOpen W → x ∈ W → ∃ α, U x α ⊆ W) ∧
      (∀ x y α, (V x α ∩ V y α).Nonempty → y ∈ U x α)

/-- A homeomorphism `h` of a metric space is *expansive* if there is `c > 0` such that distinct
points are separated by distance `> c` along some integer iterate of `h`. -/
abbrev IsExpansiveHomeo {X : Type u} [MetricSpace X] (h : X ≃ₜ X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y : X, x ≠ y →
    ∃ n : ℤ, c < dist (((h.toEquiv : Equiv.Perm X) ^ n) x)
      (((h.toEquiv : Equiv.Perm X) ^ n) y)

/-- Complex multiplication on `ℝ × ℝ`. -/
abbrev cMul (z w : ℝ × ℝ) : ℝ × ℝ :=
  (z.fst * w.fst - z.snd * w.snd, z.fst * w.snd + z.snd * w.fst)

/-- Complex addition on `ℝ × ℝ`. -/
abbrev cAdd (z w : ℝ × ℝ) : ℝ × ℝ :=
  (z.fst + w.fst, z.snd + w.snd)

/-- Complex power `z ^ n` on `ℝ × ℝ`. -/
abbrev cPow : ℝ × ℝ → ℕ → ℝ × ℝ
  | _, 0 => (1, 0)
  | z, n + 1 => cMul z (cPow z n)

/-- Evaluation of a complex polynomial `∑_{k ≤ d} a_k z^k` on `ℝ × ℝ`. -/
abbrev evalCPoly (d : ℕ) (a : Fin (d + 1) → ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (∑ k : Fin (d + 1), (cMul (a k) (cPow z k.val)).fst,
   ∑ k : Fin (d + 1), (cMul (a k) (cPow z k.val)).snd)

/-- The filled Julia set of a map `f : ℝ × ℝ → ℝ × ℝ`: points with bounded forward orbit. -/
abbrev filledJulia (f : ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | ∃ R : ℝ, ∀ n : ℕ, dist (f^[n] z) (0, 0) ≤ R}

/-- The Julia set of a polynomial `f`: the topological frontier of its filled Julia set. -/
abbrev juliaSet (f : ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  frontier (filledJulia f)

/-- A finite tree: a compact connected locally connected metric space containing no embedded
circle `S¹` and locally homeomorphic to `ℝ` outside finitely many vertices. -/
abbrev IsFiniteTree (T : Type) [TopologicalSpace T] : Prop :=
  IsPeanoContinuum T ∧ MetrizableSpace T ∧
    (¬ ∃ e : UnitSphere 1 → T, IsEmbedding e) ∧
    ∃ F : Set T, F.Finite ∧ ∀ x : T, x ∉ F → ∃ U : Set T, IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ ℝ)

/-- The compact space of `p`-adic integers `ℤ_p` as an inverse limit of `ℤ / p^{n+1} ℤ`. -/
abbrev PAdicInt (p : ℕ) : Type :=
  {x : ℕ → ℕ // ∀ n, x n < p ^ (n + 1) ∧ x (n + 1) % (p ^ (n + 1)) = x n}

/-- A compact Hausdorff topological group `G` is a *`p`-adic integer group* (`ℤ_p`) if it is
topologically isomorphic to the inverse limit of `ℤ / p^{n+1} ℤ`. -/
abbrev IsPAdicIntGroup (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  CompactSpace G ∧ T2Space G ∧ IsTopologicalGroup G ∧
    ∃ e : G ≃ₜ PAdicInt p, ∀ g h : G, ∀ n : ℕ,
      (e (g * h)).val n = ((e g).val n + (e h).val n) % (p ^ (n + 1))

/-- A compatible metric `d` on `X` is *convex* if every two points are joined by an arc
isometric to a real interval (equivalently `d(x, z) = d(x, y) + d(y, z)` along the arc). -/
abbrev IsConvexMetric (X : Type u) [MetricSpace X] : Prop :=
  ∀ x z : X, ∃ γ : Icc (0 : ℝ) 1 → X, Continuous γ ∧ Injective γ ∧
    γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = x ∧
    γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = z ∧
    ∀ t : Icc (0 : ℝ) 1, dist x z = dist x (γ t) + dist (γ t) z

/-- A compact Hausdorff space is in the class *IOA* if it is a continuous image of a compact
linearly ordered topological space (generalized arc / ordered compactum). -/
abbrev IsIOAContinuum (X : Type) [TopologicalSpace X] : Prop :=
  IsContinuum X ∧
    ∃ (L : Type) (_ : LinearOrder L) (tL : TopologicalSpace L),
      @OrderTopology L tL _ ∧ @CompactSpace L tL ∧
        ∃ f : L → X, @Continuous L X tL _ f ∧ Surjective f

/-- A subset `B ⊆ X` is *Borel* in `X`. -/
abbrev IsBorelSet {X : Type u} [TopologicalSpace X] (B : Set X) : Prop :=
  ∀ 𝒮 : Set (Set X), (∀ U, IsOpen U → U ∈ 𝒮) → (∀ A ∈ 𝒮, Aᶜ ∈ 𝒮) →
    (∀ f : ℕ → Set X, (∀ n, f n ∈ 𝒮) → (⋃ n, f n) ∈ 𝒮) → B ∈ 𝒮

/-- A subset `A ⊆ X` is *analytic* (`Σ¹₁`) in a Polish space `X` if it is empty or a continuous
image of the Baire space `ℕ → ℕ`. -/
abbrev IsAnalyticSet {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  A = ∅ ∨ ∃ f : (ℕ → ℕ) → X, Continuous f ∧ range f = A

/-- A separable metrizable space is *absolute Borel* if it is a Borel subset of some Polish
space in which it embeds. -/
abbrev IsAbsoluteBorel (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (P : Type) (_ : TopologicalSpace P) (e : X → P),
    PolishSpace P ∧ IsEmbedding e ∧ IsBorelSet (range e)

/-- A space is *rigid* if its only autohomeomorphism is the identity. -/
abbrev IsRigidSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ h : X ≃ₜ X, ∀ x : X, h x = x

/-- A ring topology on an associative (not necessarily unital) ring `R`: addition, negation, and
multiplication are continuous. -/
abbrev IsRingTopology (R : Type u) [NonUnitalRing R] [TopologicalSpace R] : Prop :=
  Continuous (fun p : R × R => p.fst + p.snd) ∧
    Continuous (fun x : R => -x) ∧
    Continuous (fun p : R × R => p.fst * p.snd)

/-- A division ring topology on a division ring `D`: ring topology with continuous inversion on
nonzero elements. -/
abbrev IsDivisionRingTopology (D : Type u) [DivisionRing D] [TopologicalSpace D] : Prop :=
  IsRingTopology D ∧
    Continuous (fun x : {d : D // d ≠ 0} => x.val⁻¹)

/-- A subset `B` of a topological ring `R` is *bounded* if for every neighborhood `U` of `0`,
there is a neighborhood `V` of `0` with `V · B ⊆ U` and `B · V ⊆ U`. -/
abbrev IsRingBounded {R : Type u} [Ring R] [TopologicalSpace R] (B : Set R) : Prop :=
  ∀ U : Set R, IsOpen U → (0 : R) ∈ U →
    ∃ V : Set R, IsOpen V ∧ (0 : R) ∈ V ∧
      (∀ v ∈ V, ∀ b ∈ B, v * b ∈ U ∧ b * v ∈ U)

/-- A topological ring is *locally bounded* if `0` has a bounded open neighborhood. -/
abbrev IsLocallyBoundedRing (R : Type u) [Ring R] [TopologicalSpace R] : Prop :=
  ∃ B : Set R, IsOpen B ∧ (0 : R) ∈ B ∧ IsRingBounded B

/-- Player II has a winning strategy in the Banach–Mazur game `BM(X)`. -/
abbrev TwoWinsBanachMazur (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ σ : List (Set X) → Set X,
    (∀ l : List (Set X), ∀ U : Set X, IsOpen U → U.Nonempty →
      IsOpen (σ (U :: l)) ∧ (σ (U :: l)).Nonempty ∧ σ (U :: l) ⊆ U) ∧
    ∀ play : ℕ → Set X,
      (∀ n, IsOpen (play n) ∧ (play n).Nonempty) →
      (∀ n, play (n + 1) ⊆ σ ((List.range (n + 1)).reverse.map play)) →
      (⋂ n, σ ((List.range (n + 1)).reverse.map play)).Nonempty

/-- The family `𝒪(DC)` of open covers of `X` such that every discrete union of compact proper
subsets is contained in a single member of the cover (and `univ ∉ 𝒰`). -/
abbrev dcOpenCovers (X : Type u) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | IsOpenCover 𝒰 ∧ univ ∉ 𝒰 ∧
    ∀ (ι : Type u) (K : ι → Set X),
      (∀ i, IsCompact (K i)) → IsDiscreteFamily K → (⋃ i, K i) ≠ univ →
      ∃ U ∈ 𝒰, (⋃ i, K i) ⊆ U}

/-- Player II has a winning strategy in the diagonalization game `G₁(𝒜, 𝒪)` on `X`. -/
abbrev TwoWinsG1Cover (X : Type u) (𝒜 : Set (Set (Set X))) : Prop :=
  ∃ σ : List (Set (Set X)) → Set X,
    (∀ l : List (Set (Set X)), ∀ 𝒰 ∈ 𝒜, σ (𝒰 :: l) ∈ 𝒰) ∧
    ∀ play : ℕ → Set (Set X), (∀ n, play n ∈ 𝒜) →
      (⋃ n, σ ((List.range (n + 1)).reverse.map play)) = univ

/-- Player II has a winning strategy in the transfinite point-open / `G₁(𝒪, 𝒪)` game of length
`α` on `X`. -/
abbrev TwoWinsPointOpenOrdinal (X : Type) [TopologicalSpace X] (α : Ordinal.{0}) : Prop :=
  ∃ σ : (∀ β : α.ToType, ({γ : α.ToType // γ ≤ β} → Set (Set X)) → Set X),
    (∀ β (hist : {γ : α.ToType // γ ≤ β} → Set (Set X)),
      (∀ γ, SelectionPrinciples.IsOpenCover (hist γ)) → σ β hist ∈ hist ⟨β, le_refl β⟩) ∧
    ∀ play : α.ToType → Set (Set X), (∀ β, SelectionPrinciples.IsOpenCover (play β)) →
      (⋃ β : α.ToType, σ β (fun γ => play γ.val)) = univ

/-- A real Banach space `E` has the *Krein–Milman property* (KMP) if every nonempty closed
bounded convex subset is the closed convex hull of its extreme points. -/
abbrev HasKMP (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ C : Set E, IsClosed C → IsConvexSubset C → (∃ M : ℝ, ∀ x ∈ C, ‖x‖ ≤ M) → C.Nonempty →
    ∀ x ∈ C, ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (w : Fin (n + 1) → ℝ) (e : Fin (n + 1) → E),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∀ i, e i ∈ C ∧ ∀ y ∈ C, ∀ z ∈ C, (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = e i →
          y = e i ∧ z = e i) ∧
        dist x (∑ i, w i • e i) < ε

/-- A real Banach space `E` has the *Radon–Nikodým property* (RNP) via its geometric
characterization (dentability): every nonempty bounded subset has slices of arbitrarily small
diameter. -/
abbrev HasRNP (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ B : Set E, B.Nonempty → (∃ M : ℝ, ∀ x ∈ B, ‖x‖ ≤ M) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (φ : E →L[ℝ] ℝ) (α : ℝ),
        let S := {x ∈ B | α < φ x}
        S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y < ε

/-- A real Banach space `E` is an *Asplund space* if every separable closed linear subspace has a
separable continuous dual. -/
abbrev IsAsplundSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ S : Submodule ℝ E, IsClosed (S : Set E) → SeparableSpace S →
    SeparableSpace (S →L[ℝ] ℝ)

/-- A real Banach space `E` admits a *Fréchet-differentiable bump function* if there is a bounded
nonempty support function `f : E → ℝ` that is Fréchet-differentiable everywhere. -/
abbrev HasFrechetBump (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ f : E → ℝ, f 0 ≠ 0 ∧ (∃ R : ℝ, ∀ x : E, R < ‖x‖ → f x = 0) ∧
    ∀ x : E, ∃ L : E →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ → |f (x + h) - f x - L h| ≤ ε * ‖h‖

/-- The Hilbert cube `[0, 1]^ℕ`. -/
abbrev HilbertCube : Type := ℕ → Icc (0 : ℝ) 1

/-- A metric compactum `X` embedded in `HilbertCube` is *movable* if every open neighborhood `U`
contains an open neighborhood `V` deformable inside `U` into any open neighborhood `W` of `X`. -/
abbrev IsMovableInQ (X : Set HilbertCube) : Prop :=
  IsCompact X ∧
    ∀ U : Set HilbertCube, IsOpen U → X ⊆ U →
      ∃ V : Set HilbertCube, IsOpen V ∧ X ⊆ V ∧ V ⊆ U ∧
        ∀ W : Set HilbertCube, IsOpen W → X ⊆ W →
          ∃ H : V × Icc (0 : ℝ) 1 → U, Continuous H ∧
            (∀ v : V, (H (v, ⟨0, left_mem_Icc.mpr zero_le_one⟩)).val = v.val) ∧
            (∀ v : V, (H (v, ⟨1, right_mem_Icc.mpr zero_le_one⟩)).val ∈ W)

/-- A pointed compactum `(X, x₀)` in `HilbertCube` is *pointed movable* if the movability
homotopies can be chosen fixing the basepoint `x₀`. -/
abbrev IsPointedMovableInQ (X : Set HilbertCube) (x₀ : HilbertCube) : Prop :=
  IsCompact X ∧ ∃ hx₀ : x₀ ∈ X,
    ∀ U : Set HilbertCube, IsOpen U → X ⊆ U →
      ∃ (V : Set HilbertCube) (_ : IsOpen V) (hXV : X ⊆ V) (_ : V ⊆ U),
        ∀ W : Set HilbertCube, IsOpen W → X ⊆ W →
          ∃ H : V × Icc (0 : ℝ) 1 → U, Continuous H ∧
            (∀ v : V, (H (v, ⟨0, left_mem_Icc.mpr zero_le_one⟩)).val = v.val) ∧
            (∀ v : V, (H (v, ⟨1, right_mem_Icc.mpr zero_le_one⟩)).val ∈ W) ∧
            (∀ t : Icc (0 : ℝ) 1, (H (⟨x₀, hXV hx₀⟩, t)).val = x₀)

/-- A space is *aspherical* if for every `k ≥ 2`, every continuous map `S^k → X` is
null-homotopic. -/
abbrev IsAspherical (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ (k : ℕ), 2 ≤ k → ∀ f : UnitSphere k → X, Continuous f →
      ∃ (H : UnitSphere k × Icc (0 : ℝ) 1 → X) (c : X), Continuous H ∧
        (∀ s, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f s) ∧
        (∀ s, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = c)

/-- Two continuous maps `f, g : X → Y` are *homotopic*. -/
abbrev AreHomotopic {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : X → Y) : Prop :=
  ∃ H : X × Icc (0 : ℝ) 1 → Y, Continuous H ∧
    (∀ x, H (x, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f x) ∧
    (∀ x, H (x, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = g x)

/-- A continuous map `f : X → Y` is a *homotopy equivalence*. -/
abbrev IsHomotopyEquiv {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ ∃ g : Y → X, Continuous g ∧ AreHomotopic (g ∘ f) id ∧ AreHomotopic (f ∘ g) id

/-! ## Part I: *Encyclopedia of General Topology* (`encyclopedia-general-topology`) -/

/-! ### 1A. Box Products, Cleavability, and Perfect Maps -/

/-- Countable paracompactness of `□^{ω₁}(ω + 1)` [encyclopedia-general-topology, b-2, p. 38;
Type A (ZFC)]: is the box product of `ω₁` copies of `ω + 1` countably paracompact in ZFC? -/
def BoxOmegaPlusOneOmegaOneCountablyParacompact : Prop :=
  @CountablyParacompactSpace (TopologyByExample.OmegaOne → OnePoint ℕ)
    (boxTopology (fun _ : TopologyByExample.OmegaOne => OnePoint ℕ))

/-- Non-normality of the `Σ`-product in `□^{ω₁}(ω + 1)` [encyclopedia-general-topology, b-2,
p. 40; Type A (ZFC)]: is the `Σ`-product in `□^{ω₁}(ω + 1)` non-normal in ZFC? -/
def BoxSigmaProductOmegaOneNonNormalZfc : Prop :=
  ¬ @NormalSpace BoxSigmaOmegaOne boxSigmaOmegaOneTop

/-- CH and paracompactness of the `Σ`-product in `□^{ω₁}(ω + 1)` [encyclopedia-general-topology,
b-2, p. 40; Type B (Conditional)]: does the Continuum Hypothesis imply that the `Σ`-product in
`□^{ω₁}(ω + 1)` is paracompact? -/
def ChImpliesBoxSigmaProductOmegaOneParacompact : Prop :=
  (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1 →
    @ParacompactSpace BoxSigmaOmegaOne boxSigmaOmegaOneTop

/-- Compact spaces cleavable over `ind ≤ n` [encyclopedia-general-topology, b-7, p. 52;
Type A (ZFC)]: if a compact Hausdorff space `X` is cleavable over a Hausdorff space `Y` with
`ind Y ≤ n`, must `ind X ≤ n`? -/
def CompactCleavableOverSmallIndLeN : Prop :=
  ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    CompactSpace X → T2Space X → T2Space Y → SmallInductiveDimLe n Y →
      IsCleavableOver X Y → SmallInductiveDimLe n X

/-- Compact spaces cleavable over `Ind ≤ n` [encyclopedia-general-topology, b-7, p. 52;
Type A (ZFC)]: if a compact Hausdorff space `X` is cleavable over a Hausdorff space `Y` with
`Ind Y ≤ n`, must `Ind X ≤ n`? -/
def CompactCleavableOverLargeIndLeN : Prop :=
  ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    CompactSpace X → T2Space X → T2Space Y → LargeInductiveDimLe n Y →
      IsCleavableOver X Y → LargeInductiveDimLe n X

/-- Cardinality and density of large spaces cleavable over separable metrizable spaces
[encyclopedia-general-topology, b-7, p. 52; Type A (ZFC)]: if a Hausdorff space `X` is cleavable
over a separable metrizable space `Y` and `|X| ≥ 2^{2^{ℵ₀}}`, must `|X| = d(X)`? -/
def CleavableOverSeparableMetricCardGeTwoPowCDensity : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T2Space X → MetrizableSpace Y → SeparableSpace Y → IsCleavableOver X Y →
      (2 : Cardinal.{0}) ^ (Cardinal.continuum : Cardinal.{0}) ≤ #X →
      #X = topDensity X

/-- Closures of size-`≤ 𝔠` subsets in spaces cleavable over separable metrizable spaces
[encyclopedia-general-topology, b-7, p. 52; Type A (ZFC)]: if a Hausdorff space `X` is cleavable
over a separable metrizable space and `A ⊆ X` has `|A| ≤ 𝔠`, must `|closure A| ≤ 𝔠`? -/
def CleavableOverSeparableMetricClosureSizeC : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T2Space X → MetrizableSpace Y → SeparableSpace Y → IsCleavableOver X Y →
      ∀ A : Set X, #A ≤ (Cardinal.continuum : Cardinal.{0}) →
        #(closure A) ≤ (Cardinal.continuum : Cardinal.{0})

/-- Dieudonné completeness of spaces cleavable over separable metrizable spaces
[encyclopedia-general-topology, b-7, p. 53; Type A (ZFC)]: is every Tychonoff space cleavable
over a separable metrizable space Dieudonné complete? -/
def CleavableOverSeparableMetricDieudonneComplete : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → MetrizableSpace Y → SeparableSpace Y → IsCleavableOver X Y →
      IsDieudonneComplete X

/-- Cleavability of compact `n`-manifolds over `ℝ^{2n}` [encyclopedia-general-topology, b-7,
p. 53; Type A (ZFC)]: is every compact topological `n`-manifold (`n ≥ 1`) cleavable over
`ℝ^{2n}`? -/
def CompactNManifoldCleavableOverRTwoN : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (X : Type) [TopologicalSpace X],
    CompactSpace X → IsMetricNManifold n X → IsCleavableOver X (Fin (2 * n) → ℝ)

/-- Preservation of meta-Lindelöfness under perfect maps [encyclopedia-general-topology, c-4,
p. 89; Type A (ZFC)]: is the perfect continuous surjective image of every regular meta-Lindelöf
space meta-Lindelöf? -/
def PerfectImageOfMetaLindelofIsMetaLindelof : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    RegularSpace X → T1Space X → T2Space Y → IsMetaLindelof X →
      ∀ f : X → Y, IsPerfectMap f → IsMetaLindelof Y

/-! ### 1B. Absolute Retracts, Convex Sets, and Generalized Continuities -/

/-- Borsuk's problem on homogeneous finite-dimensional compact ARs [encyclopedia-general-topology,
c-10, p. 116; Type A (ZFC)]: is the one-point space the only homogeneous finite-dimensional
compact metrizable absolute retract? -/
def BorsukHomogeneousFiniteDimCompactArIsSingleton : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    CompactSpace X → IsMetricAR X → IsHomogeneousSpace X →
      (∃ n : ℕ, CoveringDimLe n X) → Subsingleton X

/-- Borsuk's embedding problem for `n`-dimensional compact ARs [encyclopedia-general-topology,
c-10, p. 116; Type A (ZFC)]: does every compact metrizable absolute retract of covering
dimension at most `n` (`n ≥ 1`) embed in `ℝ^{2n}`? -/
def BorsukCompactFiniteDimArEmbedsInRTwoN : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (X : Type) [TopologicalSpace X],
    CompactSpace X → IsMetricAR X → CoveringDimLe n X →
      ∃ e : X → (Fin (2 * n) → ℝ), IsEmbedding e

/-- Compact convex subsets of metrizable topological vector spaces as ARs
[encyclopedia-general-topology, c-10, p. 116 & k-7, p. 479; Type A (ZFC)]: is every nonempty
compact convex subset of a metrizable real topological vector space an absolute retract for
metrizable spaces? -/
def CompactConvexMetrizableTvsIsAr : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E],
    IsRealTvs E → MetrizableSpace E →
      ∀ C : Set E, IsCompact C → IsConvexSubset C → C.Nonempty → IsMetricAR C

/-- Schauder's conjecture for Hausdorff topological vector spaces [encyclopedia-general-topology,
h-9, p. 388; Type A (ZFC)]: does every nonempty compact convex subset of a Hausdorff real
topological vector space have the fixed-point property? -/
def SchauderConjectureHausdorffTvs : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E],
    IsRealTvs E → T2Space E →
      ∀ C : Set E, IsCompact C → IsConvexSubset C → C.Nonempty → HasFixedPointProperty C

/-- Closure of extendable real functions under composition [encyclopedia-general-topology, c-12,
p. 123; Type A (ZFC)]: is the composition of two extendable functions `ℝ → ℝ` always
extendable? -/
def ExtendableRealFunctionsClosedUnderComposition : Prop :=
  ∀ f g : ℝ → ℝ, IsExtendableReal f → IsExtendableReal g → IsExtendableReal (f ∘ g)

/-- Composition of two everywhere-finite derivatives as a connectivity function
[encyclopedia-general-topology, c-12, p. 124; Type A (ZFC)]: is the composition of any two
everywhere-finite derivatives `ℝ → ℝ` a connectivity function? -/
def CompositionOfTwoDerivativesIsConnectivity : Prop :=
  ∀ f g : ℝ → ℝ, IsEverywhereDerivative f → IsEverywhereDerivative g →
    IsConnectivityMap (f ∘ g)

/-- Nowhere weakly symmetrically continuous real functions with finite range
[encyclopedia-general-topology, c-12, p. 125; Type A (ZFC)]: does there exist a function
`f : ℝ → ℝ` with finite range that is nowhere weakly symmetrically continuous? -/
def NowhereWeaklySymmetricallyContinuousFiniteRange : Prop :=
  ∃ f : ℝ → ℝ, (range f).Finite ∧ ∀ x : ℝ, ¬ IsWeaklySymmContAt f x

/-! ### 1C. `C_p`-Theory, Separation, Compactness, and Special Metrics -/

/-- Separating `t`-equivalence from `u`-equivalence on compacta [encyclopedia-general-topology,
c-13, p. 128; Type A (ZFC)]: do there exist `t`-equivalent compact Hausdorff spaces that are not
`u`-equivalent? -/
def TEquivalentCompactaNotUEquivalent : Prop :=
  ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
    CompactSpace X ∧ T2Space X ∧ CompactSpace Y ∧ T2Space Y ∧
      AreTEquivalent X Y ∧ ¬ AreUEquivalent X Y

/-- Separating `t`-equivalence from `u`-equivalence on scattered compacta
[encyclopedia-general-topology, c-13, p. 128; Type A (ZFC)]: do there exist `t`-equivalent
scattered compact Hausdorff spaces that are not `u`-equivalent? -/
def TEquivalentScatteredCompactaNotUEquivalent : Prop :=
  ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
    CompactSpace X ∧ T2Space X ∧ ScatteredSpace X ∧
      CompactSpace Y ∧ T2Space Y ∧ ScatteredSpace Y ∧
      AreTEquivalent X Y ∧ ¬ AreUEquivalent X Y

/-- Normal Moore Space Conjecture implying normal first-countable spaces are CWN
[encyclopedia-general-topology, d-2, p. 153; Type B (Conditional)]: does the assertion that every
normal Moore space is metrizable imply that every normal first-countable `T₁` space is
collectionwise normal? -/
def NmscImpliesNormalFirstCountableCwn : Prop :=
  (∀ (X : Type) [TopologicalSpace X], NormalSpace X → IsMooreSpace X → MetrizableSpace X) →
    ∀ (Y : Type) [TopologicalSpace Y],
      T1Space Y → NormalSpace Y → FirstCountableTopology Y → IsCollectionwiseNormal Y

/-- Supercompactness of Dugundji compacta [encyclopedia-general-topology, d-4, p. 165;
Type A (ZFC)]: is every Dugundji compact space supercompact? -/
def EveryDugundjiCompactIsSupercompact : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsDugundjiCompact X → IsSupercompact X

/-- Blair's conjecture on realcompactness of perfectly normal spaces
[encyclopedia-general-topology, d-7, p. 180; Type C (Consistency)]: is it consistent with ZFC
that every perfectly normal `T₁` space of non-measurable cardinality is realcompact? -/
def BlairConjecturePerfectlyNormalRealcompact : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T1Space X → PerfectlyNormalSpace X →
      (¬ ∃ U : Ultrafilter X, (∀ x : X, {x} ∉ U) ∧
        ∀ F : ℕ → Set X, (∀ n, F n ∈ U) → (⋂ n, F n) ∈ U) →
      IsRealcompactSpace X

/-- Weak submetacompactness of `σ`-fragmentable Banach spaces [encyclopedia-general-topology,
d-10, p. 193; Type A (ZFC)]: is every `σ`-fragmentable real Banach space weakly submetacompact
in its weak topology? -/
def SigmaFragmentableBanachWeaklySubmetacompact : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    CompleteSpace E → IsSigmaFragmentable E →
      @IsWeaklySubmetacompact E (weakTop E)

/-- Normality of countably paracompact subspaces of `ω₁ × ω₁` [encyclopedia-general-topology,
d-11, p. 195; Type A (ZFC)]: is every countably paracompact subspace of `ω₁ × ω₁` normal in
ZFC? -/
def CountablyParacompactSubspaceOmegaOneSquareNormal : Prop :=
  ∀ S : Set (TopologyByExample.OmegaOne × TopologyByExample.OmegaOne),
    CountablyParacompactSpace S → NormalSpace S

/-- De Groot's `(2)_n` metric condition for general metrizable spaces
[encyclopedia-general-topology, e-5, p. 238; Type A (ZFC)]: if a metrizable space `X` admits a
compatible metric `ρ` such that among any `n + 3` points `x, y_0, …, y_{n+1}` there exist
`i ≠ j` and `k` with `ρ(y_i, y_j) ≤ ρ(x, y_k)`, must `dim X ≤ n`? -/
def DeGrootMetricConditionImpliesDimLeN : Prop :=
  ∀ (n : ℕ) (X : Type) [MetricSpace X],
    (∀ (x : X) (y : Fin (n + 2) → X),
      ∃ i j k : Fin (n + 2), i ≠ j ∧ dist (y i) (y j) ≤ dist x (y k)) →
    CoveringDimLe n X

/-- Unconditional metric condition `(c)` on metrizable spaces [encyclopedia-general-topology,
e-5, p. 238; Type A (ZFC)]: does every metrizable space admit a compatible metric `ρ` such that
for every `x` and sequence `(y_n)` there exist `i ≠ j` with `ρ(y_i, y_j) ≤ ρ(x, y_i)`? -/
def EveryMetrizableAdmitsUnconditionalMetricC : Prop :=
  ∀ (X : Type) [t : TopologicalSpace X], MetrizableSpace X →
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ (x : X) (y : ℕ → X), ∃ i j : ℕ, i ≠ j ∧ @dist X m.toDist (y i) (y j) ≤
        @dist X m.toDist x (y i)

/-- Nagata's question on hereditarily closure-preserving ball families
[encyclopedia-general-topology, e-5, p. 238; Type A (ZFC)]: does every metrizable space admit a
compatible metric whose unindexed family `{B(x, ε) : x ∈ X}` of open `ε`-balls is hereditarily
closure-preserving for every `ε > 0`? -/
def NagataMetricHereditarilyClosurePreservingBalls : Prop :=
  ∀ (X : Type) [t : TopologicalSpace X], MetrizableSpace X →
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ ε : ℝ, 0 < ε →
        IsHereditarilyClosurePreserving
          (fun U : {U : Set X | ∃ x : X, U = @Metric.ball X m.toPseudoMetricSpace x ε} => U.val)

/-- Loveland's Double Midset Conjecture [encyclopedia-general-topology, e-5, p. 239;
Type A (ZFC)]: is every nondegenerate metric continuum in which every pair of distinct points
has a two-point midset homeomorphic to `S¹`? -/
def LovelandDoubleMidsetConjecture : Prop :=
  ∀ (X : Type) [MetricSpace X], IsMetricContinuum X →
    (∀ x y : X, x ≠ y → #(midset x y) = 2) →
    Nonempty (X ≃ₜ UnitSphere 1)

/-- Sphere Midset Conjecture [encyclopedia-general-topology, e-5, p. 239; Type A (ZFC)]: if a
nondegenerate compact metric space has every midset of two distinct points homeomorphic to
`S^{n-1}` (`n ≥ 2`), must it be homeomorphic to `S^n`? -/
def SphereMidsetConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [MetricSpace X],
    CompactSpace X → ConnectedSpace X → Nontrivial X →
      (∀ x y : X, x ≠ y → Nonempty (midset x y ≃ₜ UnitSphere (n - 1))) →
      Nonempty (X ≃ₜ UnitSphere n)

/-- Equality of metrizability degree and uniform weight for Tychonoff spaces
[encyclopedia-general-topology, e-8, p. 252; Type A (ZFC)]: does `m(X) = u(X)` hold for every
Tychonoff space `X`? -/
def MetrizabilityDegreeEqualsUniformWeightTychonoff : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T35Space X →
    metrizabilityDegree X = uniformWeight X

/-! ### 1D. Generalized Metric Spaces and `ω_μ`-Metrizability -/

/-- Developability of regular `wΔ`-spaces with a point-countable base
[encyclopedia-general-topology, e-12, p. 270; Type A (ZFC)]: is every regular `T₁` `wΔ`-space
with a point-countable base a Moore space? -/
def WDeltaSpacePointCountableBaseDevelopable : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    RegularSpace X → T1Space X → IsWDeltaSpace X → HasPointCountableBase X →
      IsMooreSpace X

/-- `ω_μ`-`M₃` implies `ω_μ`-`M₂` for uncountable regular cardinals
[encyclopedia-general-topology, e-13, p. 273; Type A (ZFC)]: for every uncountable regular
cardinal `κ`, is every `κ`-stratifiable (`κ`-`M₃`) space a `κ`-`M₂` space? -/
def OmegaMuMThreeImpliesMTwo : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ → κ.IsRegular →
    ∀ (X : Type) [TopologicalSpace X],
      IsKappaStratifiable κ X → IsKappaM2 κ X

/-- `ω_μ`-`M₃` equals `ω_μ`-`M₁` for uncountable regular cardinals
[encyclopedia-general-topology, e-13, p. 273; Type A (ZFC)]: for every uncountable regular
cardinal `κ`, is every `κ`-stratifiable space a `κ`-`M₁` space? -/
def OmegaMuMThreeEqualsMOne : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ → κ.IsRegular →
    ∀ (X : Type) [TopologicalSpace X],
      IsKappaStratifiable κ X → IsKappaM1 κ X

/-- Strongly zero-dimensional `ω_μ`-stratifiable spaces as `ω_μ`-`M₀` spaces
[encyclopedia-general-topology, e-13, p. 274; Type A (ZFC)]: for every uncountable regular
cardinal `κ`, is every strongly zero-dimensional `κ`-stratifiable space a `κ`-`M₀` space? -/
def StronglyZeroDimOmegaMuStratifiableIsMZero : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ → κ.IsRegular →
    ∀ (X : Type) [TopologicalSpace X],
      StronglyZeroDimensional X → IsKappaStratifiable κ X → IsKappaM0 κ X

/-- Strong zero-dimensionality of `ω_μ`-stratifiable spaces [encyclopedia-general-topology,
e-13, p. 274; Type A (ZFC)]: for every uncountable regular cardinal `κ`, is every
`κ`-stratifiable space strongly zero-dimensional? -/
def UncountableRegularOmegaMuStratifiableStronglyZeroDim : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ → κ.IsRegular →
    ∀ (X : Type) [TopologicalSpace X],
      IsKappaStratifiable κ X → StronglyZeroDimensional X

/-- Uncountable regular `ω_μ`-Nagata spaces as `ω_μ`-`M₀` spaces [encyclopedia-general-topology,
e-13, p. 274; Type A (ZFC)]: for every uncountable regular cardinal `κ`, is every `κ`-Nagata
space a `κ`-`M₀` space? -/
def UncountableRegularOmegaMuNagataIsMZero : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ → κ.IsRegular →
    ∀ (X : Type) [TopologicalSpace X],
      IsKappaNagata κ X → IsKappaM0 κ X

/-! ### 1E. Continuum Theory, Dimension, and Descriptive Topology -/

/-- A metric continuum is *tree-like* if for every `ε > 0` it admits a continuous `ε`-map onto
a finite tree. -/
abbrev IsTreeLikeContinuum (X : Type) [MetricSpace X] : Prop :=
  IsMetricContinuum X ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ (T : Type) (_ : TopologicalSpace T) (f : X → T),
        IsFiniteTree T ∧ Continuous f ∧ Surjective f ∧
          ∀ a b : X, f a = f b → dist a b < ε

/-- Anderson's characterization of the Menger universal curve `M¹₃`: a 1-dimensional Peano
continuum with no local cut points and no nonempty planar open subset. -/
abbrev IsMengerUniversalCurve (M : Type) [MetricSpace M] : Prop :=
  IsPeanoContinuum M ∧ CoveringDimLe 1 M ∧ ¬ CoveringDimLe 0 M ∧
    (∀ U : Set M, IsOpen U → U.Nonempty → ¬ IsPlanarSpace U) ∧
    (∀ (U : Set M) (p : M), IsOpen U → IsConnected U → p ∈ U → IsConnected (U \ {p}))

/-- Expansive homeomorphism on the Menger universal curve [encyclopedia-general-topology, f-1,
Problem 5, p. 289; Type A (ZFC)]: does the Menger universal curve admit an expansive
homeomorphism? -/
def MengerUniversalCurveExpansiveHomeo : Prop :=
  ∀ (M : Type) [MetricSpace M], IsMengerUniversalCurve M →
    ∃ h : M ≃ₜ M, IsExpansiveHomeo h

/-- Hereditary decomposability of connected polynomial Julia sets
[encyclopedia-general-topology, f-1, Problem 6, p. 289; Type A (ZFC)]: is every connected
Julia set of a complex polynomial of degree at least `2` hereditarily decomposable? -/
def ConnectedPolynomialJuliaSetHereditarilyDecomposable : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (a : Fin (d + 1) → ℝ × ℝ),
    a ⟨d, Nat.lt_succ_self d⟩ ≠ (0, 0) →
    let J := juliaSet (evalCPoly d a)
    IsConnected J → IsHereditarilyDecomposable J

/-- Siegel disk boundary as a simple closed curve [encyclopedia-general-topology, f-1,
Problem 7, p. 289; Type A (ZFC)]: if a quadratic complex polynomial has a Siegel disk `Δ`
around a fixed point (a maximal open connected set on which the polynomial is conjugate to an
irrational rotation of the open unit disk), is `frontier Δ` always homeomorphic to `S¹`? -/
def SiegelDiskBoundarySimpleClosedCurve : Prop :=
  ∀ (c : ℝ × ℝ) (Δ : Set (ℝ × ℝ)),
    let P : ℝ × ℝ → ℝ × ℝ := fun z => cAdd (cMul z z) c
    IsOpen Δ → IsConnected Δ → ∀ hP : P '' Δ = Δ,
    (∃ (u : ℝ × ℝ) (φ : Δ ≃ₜ {w : ℝ × ℝ // w.fst ^ 2 + w.snd ^ 2 < 1}),
      u.fst ^ 2 + u.snd ^ 2 = 1 ∧ (∀ n : ℕ, 0 < n → cPow u n ≠ (1, 0)) ∧
      ∀ (z : Δ), (φ ⟨P z.val, hP.subset ⟨z.val, z.property, rfl⟩⟩).val =
        cMul u (φ z).val) →
    (∀ U : Set (ℝ × ℝ), IsOpen U → IsConnected U → Δ ⊆ U → ∀ hPU : P '' U = U,
      (∃ (v : ℝ × ℝ) (ψ : U ≃ₜ {w : ℝ × ℝ // w.fst ^ 2 + w.snd ^ 2 < 1}),
        v.fst ^ 2 + v.snd ^ 2 = 1 ∧ (∀ n : ℕ, 0 < n → cPow v n ≠ (1, 0)) ∧
        ∀ (z : U), (ψ ⟨P z.val, hPU.subset ⟨z.val, z.property, rfl⟩⟩).val =
          cMul v (ψ z).val) →
      U = Δ) →
    Nonempty ((frontier Δ) ≃ₜ UnitSphere 1)

/-- `ε`-retractions of dendroids onto finite trees [encyclopedia-general-topology, f-1,
Problem 8, p. 289; Type A (ZFC)]: for every metric dendroid `D` and every `ε > 0`, does there
exist a finite tree `T ⊆ D` and a continuous retraction `r : D → T` moving each point by at
most `ε`? -/
def DendroidEpsilonRetractionOntoTree : Prop :=
  ∀ (D : Type) [MetricSpace D], IsDendroid D →
    ∀ ε : ℝ, 0 < ε →
      ∃ (T : Set D) (r : D → T), IsFiniteTree T ∧ Continuous r ∧
        (∀ t : T, r t.val = t) ∧ (∀ x : D, dist x (r x).val < ε)

/-- Bing–Borsuk Conjecture [encyclopedia-general-topology, f-1, Conjecture 11, p. 290;
Type A (ZFC)]: is every homogeneous finite-dimensional compact metrizable ANR (ENR) a
topological `n`-manifold for some `n`? -/
def BingBorsukConjecture : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    CompactSpace X → IsMetricANR X → IsHomogeneousSpace X →
      (∃ n : ℕ, CoveringDimLe n X) →
      ∃ m : ℕ, IsMetricNManifold m X

/-- Hilbert–Smith Conjecture for effective `p`-adic actions [encyclopedia-general-topology,
f-1, Conjecture 12, p. 290 & k-7, p. 480; Type A (ZFC)]: can the `p`-adic integer group `ℤ_p`
act continuously and effectively on a connected topological `n`-manifold? -/
def HilbertSmithConjectureEffective : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
    ∀ (G : Type) [Group G] [TopologicalSpace G] (M : Type) [TopologicalSpace M],
      IsPAdicIntGroup p G → IsMetricNManifold n M → ConnectedSpace M →
      ¬ ∃ act : G → M → M,
        Continuous (fun q : G × M => act q.fst q.snd) ∧
        (∀ x, act 1 x = x) ∧
        (∀ g h x, act (g * h) x = act g (act h x)) ∧
        (∀ g : G, (∀ x : M, act g x = x) → g = 1)

/-- Hilbert–Smith Conjecture for free `p`-adic actions [encyclopedia-general-topology, f-1,
p. 290 & k-7, p. 480; Type A (ZFC)]: can the `p`-adic integer group `ℤ_p` act continuously and
freely on a connected topological `n`-manifold? -/
def HilbertSmithConjectureFree : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
    ∀ (G : Type) [Group G] [TopologicalSpace G] (M : Type) [TopologicalSpace M],
      IsPAdicIntGroup p G → IsMetricNManifold n M → ConnectedSpace M →
      ¬ ∃ act : G → M → M,
        Continuous (fun q : G × M => act q.fst q.snd) ∧
        (∀ x, act 1 x = x) ∧
        (∀ g h x, act (g * h) x = act g (act h x)) ∧
        (∀ g : G, ∀ x : M, act g x = x → g = 1)

/-- Tymchatyn's Convex Metric Conjecture [encyclopedia-general-topology, f-1, Conjecture 13,
p. 290; Type A (ZFC)]: does every connected, locally arcwise connected separable metrizable
space admit a compatible convex metric? -/
def TymchatynConvexMetricConjecture : Prop :=
  ∀ (X : Type) [t : TopologicalSpace X],
    MetrizableSpace X → SeparableSpace X → ConnectedSpace X → LocallyPathConnectedSpace X →
      ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
        @IsConvexMetric X m

/-- Lelek's problem on products of confluent maps onto tree-like continua
[encyclopedia-general-topology, f-2, p. 293; Type A (ZFC)]: is the product of two confluent
maps between metric continua onto tree-like continua always confluent? -/
def LelekProductConfluentMapsTreeLike : Prop :=
  ∀ (X₁ X₂ Y₁ Y₂ : Type) [MetricSpace X₁] [MetricSpace X₂]
    [MetricSpace Y₁] [MetricSpace Y₂] (f : X₁ → Y₁) (g : X₂ → Y₂),
    IsMetricContinuum X₁ → IsMetricContinuum X₂ →
    IsTreeLikeContinuum Y₁ → IsTreeLikeContinuum Y₂ →
    IsConfluentMap f → IsConfluentMap g →
    IsConfluentMap (fun p : X₁ × X₂ => (f p.fst, g p.snd))

/-- Krasinkiewicz's problem on compact metric ANRs as free continua
[encyclopedia-general-topology, f-2, p. 294; Type A (ZFC)]: is every compact connected
metrizable ANR a free continuum (every continuous map from a metric continuum into it is
uniformly approximable by maps with hereditarily indecomposable point-preimages)? -/
def KrasinkiewiczCompactMetricAnrIsFreeContinuum : Prop :=
  ∀ (X : Type) [MetricSpace X],
    IsMetricContinuum X → IsMetricANR X →
      ∀ (Z : Type) [MetricSpace Z], IsMetricContinuum Z →
        ∀ (f : Z → X), Continuous f → ∀ ε : ℝ, 0 < ε →
          ∃ g : Z → X, Continuous g ∧ (∀ z : Z, dist (f z) (g z) < ε) ∧
            ∀ x : X, ∀ K : Set Z, K ⊆ g ⁻¹' {x} →
              IsCompact K → IsConnected K → K.Nontrivial → IsIndecomposableContinuum K

/-- Monotone preimages of continua in `IOA` [encyclopedia-general-topology, f-2, p. 295;
Type A (ZFC)]: is every continuum in `IOA` (continuous image of an ordered compactum) the
monotone continuous image of a 1-dimensional continuum in `IOA`? -/
def IoaContinuumMonotoneImageOneDimIoa : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y], IsIOAContinuum Y →
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → Y),
      IsIOAContinuum X ∧ CoveringDimLe 1 X ∧ IsMonotoneMap f

/-- Pasynkov's problem on zero-dimensional perfect preimages of paracompact spaces
[encyclopedia-general-topology, f-3, p. 301; Type A (ZFC)]: is every nonempty paracompact
Hausdorff space `Y` the perfect image of a paracompact Hausdorff space `X` with `dim X ≤ 0`
and `w(X) ≤ w(Y)`? -/
def PasynkovParacompactZeroDimPerfectPreimage : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y],
    Nonempty Y → T2Space Y → ParacompactSpace Y →
      ∃ (X : Type) (_ : TopologicalSpace X) (f : X → Y),
        T2Space X ∧ ParacompactSpace X ∧ CoveringDimLe 0 X ∧
          topWeight X ≤ topWeight Y ∧ IsPerfectMap f

/-- Van Engelen's conjecture on zero-dimensional first-category Borel groups
[encyclopedia-general-topology, f-9, p. 324; Type A (ZFC)]: is every nonempty zero-dimensional
separable metrizable first-category absolute Borel topological group homeomorphic to its
square? -/
def VanEngelenZeroDimFirstCategoryBorelGroupSquare : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → MetrizableSpace G → SeparableSpace G →
      ZeroDimensionalSpace G → IsAbsoluteBorel G → IsMeagre (univ : Set G) →
      Nonempty (G ≃ₜ G × G)

/-- Rigid zero-dimensional analytic subspace of `ℝ` [encyclopedia-general-topology, f-9,
p. 324; Type A (ZFC)]: does there exist a non-singleton zero-dimensional analytic subspace of
`ℝ` whose only autohomeomorphism is the identity? -/
def RigidZeroDimAnalyticRealSubspace : Prop :=
  ∃ A : Set ℝ, IsAnalyticSet A ∧ Nontrivial A ∧ ZeroDimensionalSpace A ∧ IsRigidSpace A

/-! ### 1F. Topological Groups, Rings, Division Rings, and Fields -/

/-- Nondiscrete Hausdorff ring topologies on infinite associative rings
[encyclopedia-general-topology, g-11, p. 350; Type A (ZFC)]: does every infinite associative
ring admit a nondiscrete Hausdorff ring topology? -/
def EveryInfiniteAssociativeRingNondiscreteT2 : Prop :=
  ∀ (R : Type) [NonUnitalRing R], Infinite R →
    ∃ t : TopologicalSpace R, @IsRingTopology R _ t ∧ @T2Space R t ∧ ¬ @DiscreteTopology R t

/-- Nondiscrete Hausdorff division ring topologies on infinite division rings
[encyclopedia-general-topology, g-11, p. 350; Type A (ZFC)]: does every infinite division ring
admit a nondiscrete Hausdorff division ring topology? -/
def EveryInfiniteDivisionRingNondiscreteT2 : Prop :=
  ∀ (D : Type) [DivisionRing D], Infinite D →
    ∃ t : TopologicalSpace D,
      @IsDivisionRingTopology D _ t ∧ @T2Space D t ∧ ¬ @DiscreteTopology D t

/-- Coarser division ring topology inside every ring topology on a division ring
[encyclopedia-general-topology, g-11, p. 350; Type A (ZFC)]: does every nondiscrete Hausdorff
ring topology on a division ring contain a coarser nondiscrete Hausdorff division ring
topology? -/
def DivisionRingTopologyCoarserDivisionRingTopology : Prop :=
  ∀ (D : Type) [DivisionRing D] (t₁ : TopologicalSpace D),
    @IsRingTopology D _ t₁ → @T2Space D t₁ → ¬ @DiscreteTopology D t₁ →
      ∃ t₂ : TopologicalSpace D,
        t₁ ≤ t₂ ∧ @IsDivisionRingTopology D _ t₂ ∧ @T2Space D t₂ ∧ ¬ @DiscreteTopology D t₂

/-- Local boundedness of minimal nondiscrete ring topologies on fields
[encyclopedia-general-topology, g-11, p. 353; Type A (ZFC)]: is every topological field whose
topology is minimal among nondiscrete Hausdorff ring topologies locally bounded? -/
def MinimalTopologicalFieldLocallyBounded : Prop :=
  ∀ (K : Type) [Field K] (t : TopologicalSpace K),
    @IsDivisionRingTopology K _ t → @T2Space K t → ¬ @DiscreteTopology K t →
      (∀ t' : TopologicalSpace K,
        t ≤ t' → @IsRingTopology K _ t' → @T2Space K t' → ¬ @DiscreteTopology K t' → t' = t) →
      @IsLocallyBoundedRing K _ t

/-- Embedding Hausdorff topological fields into connected topological fields
[encyclopedia-general-topology, g-11, p. 353; Type A (ZFC)]: does every Hausdorff topological
field embed as a topological subfield into a connected Hausdorff topological field? -/
def TopologicalFieldEmbedsInConnectedField : Prop :=
  ∀ (K : Type) [Field K] [TopologicalSpace K],
    IsDivisionRingTopology K → T2Space K →
      ∃ (L : Type) (_ : Field L) (_ : TopologicalSpace L) (e : K →+* L),
        IsDivisionRingTopology L ∧ T2Space L ∧ ConnectedSpace L ∧ IsEmbedding e

/-- Existence of a Dowker topological field [encyclopedia-general-topology, g-11, p. 354;
Type A (ZFC)]: does there exist a Hausdorff topological field whose underlying topological
space is a Dowker space? -/
def TopologicalFieldDowkerSpace : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : TopologicalSpace K),
    IsDivisionRingTopology K ∧ T2Space K ∧ IsDowkerSpace K

/-- Dieudonné completeness of topological fields [encyclopedia-general-topology, g-11, p. 354;
Type A (ZFC)]: is every Hausdorff topological field Dieudonné complete? -/
def EveryTopologicalFieldDieudonneComplete : Prop :=
  ∀ (K : Type) [Field K] [TopologicalSpace K],
    IsDivisionRingTopology K → T2Space K → IsDieudonneComplete K

/-! ### 1G. Representations, Games, Banach Spaces, Shape, and Manifolds -/

/-- Coproduct representation of commutative semigroups [encyclopedia-general-topology, h-11,
p. 397; Type A (ZFC)]: can every commutative semigroup be represented by topological coproducts
of pairwise non-homeomorphic topological spaces? -/
def CommutativeSemigroupCoproductRepresentation : Prop :=
  ∀ (S : Type) [CommSemigroup S],
    ∃ (X : S → Type) (_ : ∀ s, TopologicalSpace (X s)),
      (∀ s₁ s₂ : S, s₁ ≠ s₂ → IsEmpty (X s₁ ≃ₜ X s₂)) ∧
      (∀ s₁ s₂ : S, Nonempty (X (s₁ * s₂) ≃ₜ (X s₁ ⊕ X s₂)))

/-- Compact product representation of commutative semigroups [encyclopedia-general-topology,
h-11, p. 398; Type A (ZFC)]: can every commutative semigroup be represented by Cartesian
products of pairwise non-homeomorphic compact Hausdorff spaces? -/
def CommutativeSemigroupCompactProductRepresentation : Prop :=
  ∀ (S : Type) [CommSemigroup S],
    ∃ (X : S → Type) (_ : ∀ s, TopologicalSpace (X s)),
      (∀ s, CompactSpace (X s) ∧ T2Space (X s)) ∧
      (∀ s₁ s₂ : S, s₁ ≠ s₂ → IsEmpty (X s₁ ≃ₜ X s₂)) ∧
      (∀ s₁ s₂ : S, Nonempty (X (s₁ * s₂) ≃ₜ (X s₁ × X s₂)))

/-- Trnková's `(m_X, n_X) = (3, 2)` problem [encyclopedia-general-topology, h-11, p. 398;
Type A (ZFC)]: does there exist a topological space `X` homeomorphic to `X ⊕ X ⊕ X` and to
`X × X`, yet not homeomorphic to `X ⊕ X`? -/
def TrnkovaPowerThreeCopowerTwoSpace : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    Nonempty (X ≃ₜ (X ⊕ (X ⊕ X))) ∧ IsEmpty (X ≃ₜ (X ⊕ X)) ∧ Nonempty (X ≃ₜ (X × X))

/-- Galvin's Conjecture on the Banach–Mazur game and box powers [encyclopedia-general-topology,
j-6, p. 422; Type C (Consistency)]: if every box power `□^I X` of a space `X` is a Baire space,
must Player II have a winning strategy in the Banach–Mazur game `BM(X)`? -/
def GalvinConjectureBanachMazurBoxPowers : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    (∀ (I : Type), @BaireSpace (I → X) (boxTopology (fun _ : I => X))) →
    TwoWinsBanachMazur X

/-- Telgársky's product problem for `G₁(𝒪(DC), 𝒪)` [encyclopedia-general-topology, j-6, p. 424;
Type A (ZFC)]: if Player II has a winning strategy in `G₁(𝒪(DC), 𝒪)` on Tychonoff spaces `X`
and `Y`, must Player II have a winning strategy in `G₁(𝒪(DC), 𝒪)` on `X × Y`? -/
def TelgarskyGameDcProductTychonoff : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T35Space X → T35Space Y →
      TwoWinsG1Cover X (dcOpenCovers X) → TwoWinsG1Cover Y (dcOpenCovers Y) →
      TwoWinsG1Cover (X × Y) (dcOpenCovers (X × Y))

/-- Point-open type of infinite sets of reals [encyclopedia-general-topology, j-6, p. 424;
Type A (ZFC)]: is the least ordinal `α ≤ ω₁` for which Player II wins the length-`α`
point-open game `G₁(𝒪, 𝒪)` on an infinite subset of `ℝ` always a limit ordinal? -/
def PointOpenTypeInfiniteRealSetLimitOrdinal : Prop :=
  ∀ A : Set ℝ, A.Infinite →
    ∀ α : Ordinal.{0}, α ≤ Ordinal.omega 1 →
      TwoWinsPointOpenOrdinal A α →
      (∀ β < α, ¬ TwoWinsPointOpenOrdinal A β) →
      α ≠ 0 ∧ ∀ β : Ordinal.{0}, β < α → β + 1 < α

/-- Weak Lindelöfness of squares of weakly Lindelöf Banach spaces
[encyclopedia-general-topology, j-8, p. 434; Type A (ZFC)]: if a real Banach space `E` is
Lindelöf in its weak topology, must `E × E` be Lindelöf in its weak topology? -/
def WeaklyLindelofBanachSquareWeaklyLindelof : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    CompleteSpace E → @LindelofSpace E (weakTop E) →
      @LindelofSpace (E × E) (@instTopologicalSpaceProd E E (weakTop E) (weakTop E))

/-- Krein–Milman property implies Radon–Nikodým property [encyclopedia-general-topology, j-8,
p. 434; Type A (ZFC)]: does every real Banach space with the Krein–Milman property have the
Radon–Nikodým property? -/
def BanachKmpImpliesRnp : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    CompleteSpace E → HasKMP E → HasRNP E

/-- Asplund spaces and Fréchet-differentiable bump functions [encyclopedia-general-topology,
j-8, p. 436; Type A (ZFC)]: does a real Banach space have the Asplund property if and only if
it admits a Fréchet-differentiable bump function? -/
def AsplundIffFrechetBumpFunction : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    CompleteSpace E → (IsAsplundSpace E ↔ HasFrechetBump E)

/-- Movability versus pointed movability for continua [encyclopedia-general-topology, k-5,
p. 470; Type A (ZFC)]: is every movable metric continuum pointed movable? -/
def MovableContinuumPointedMovable : Prop :=
  ∀ (X : Set HilbertCube) (x₀ : HilbertCube),
    IsConnected X → x₀ ∈ X → IsMovableInQ X → IsPointedMovableInQ X x₀

/-- Borel Conjecture for closed aspherical topological manifolds [encyclopedia-general-topology,
k-6, p. 476; Type A (ZFC)]: for every `n ≥ 5`, is every homotopy equivalence between closed
connected aspherical topological `n`-manifolds homotopic to a homeomorphism? -/
def BorelConjectureAsphericalManifolds : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
    ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N],
      CompactSpace M → CompactSpace N →
      IsMetricNManifold n M → IsMetricNManifold n N →
      IsAspherical M → IsAspherical N →
      ∀ f : M → N, IsHomotopyEquiv f →
        ∃ h : M ≃ₜ N, AreHomotopic f h

/-- Absolute retract property of the homeomorphism group of an `n`-cube
[encyclopedia-general-topology, k-7, p. 478; Type A (ZFC)]: for every `n ≥ 3`, is the space of
homeomorphisms of `[0, 1]^n` (with the compact-open topology) an absolute retract for
metrizable spaces? -/
def HomeoGroupCubeIsAr : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    IsMetricAR {f : C(Fin n → Icc (0 : ℝ) 1, Fin n → Icc (0 : ℝ) 1) // Bijective f}

/-- Anderson's conjecture on semi-free involutions of the Hilbert cube
[encyclopedia-general-topology, k-7, p. 480; Type A (ZFC)]: are any two continuous involutions
on the Hilbert cube `[0, 1]^ℕ` each having a unique fixed point topologically conjugate? -/
def AndersonConjectureSemiFreeInvolutionHilbertCube : Prop :=
  ∀ (h₁ h₂ : HilbertCube ≃ₜ HilbertCube),
    (∀ x, h₁ (h₁ x) = x) → (∀ x, h₂ (h₂ x) = x) →
    (∃! x, h₁ x = x) → (∃! x, h₂ x = x) →
    ∃ φ : HilbertCube ≃ₜ HilbertCube, ∀ x, φ (h₁ x) = h₂ (φ x)

/-! ## Part II: *Handbook of Set-Theoretic Topology* (`handbook-set-theoretic-topology`) -/

/-! ### Additional Helper Abbreviations for Set-Theoretic Topology -/

/-- A `κ`-tree structure on a partially ordered type `T`, witnessed by a height function
`ht : T → κ.ord.ToType` whose strict predecessors below each node form a unique chain of
all smaller heights. -/
abbrev IsKappaTree (κ : Cardinal.{0}) {T : Type} [PartialOrder T]
    (ht : T → κ.ord.ToType) : Prop :=
  (∀ x y : T, y < x → ht y < ht x) ∧
    (∀ x : T, ∀ β : κ.ord.ToType, β < ht x → ∃! y : T, y < x ∧ ht y = β) ∧
    (∀ α : κ.ord.ToType, (∃ x : T, ht x = α) ∧ #{x : T | ht x = α} < κ)

/-- A cofinal branch in a `κ`-tree `(T, ht)`. -/
abbrev IsTreeBranch {κ : Cardinal.{0}} {T : Type} [PartialOrder T]
    (ht : T → κ.ord.ToType) (B : Set T) : Prop :=
  (∀ x ∈ B, ∀ y ∈ B, x ≤ y ∨ y ≤ x) ∧ ∀ α : κ.ord.ToType, ∃ x ∈ B, ht x = α

/-- A `κ`-Aronszajn tree: a `κ`-tree with no cofinal branch. -/
abbrev IsKappaAronszajnTree (κ : Cardinal.{0}) {T : Type} [PartialOrder T]
    (ht : T → κ.ord.ToType) : Prop :=
  IsKappaTree κ ht ∧ ¬ ∃ B : Set T, IsTreeBranch ht B

/-- A `κ`-Suslin tree: a `κ`-tree in which every chain and every antichain has size `< κ`. -/
abbrev IsKappaSuslinTree (κ : Cardinal.{0}) {T : Type} [PartialOrder T]
    (ht : T → κ.ord.ToType) : Prop :=
  IsKappaTree κ ht ∧
    (∀ C : Set T, (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) → #C < κ) ∧
    (∀ A : Set T, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (x ≤ y) ∧ ¬ (y ≤ x)) → #A < κ)

/-- A `κ`-Kurepa tree: a `κ`-tree with strictly more than `κ` cofinal branches. -/
abbrev IsKappaKurepaTree (κ : Cardinal.{0}) {T : Type} [PartialOrder T]
    (ht : T → κ.ord.ToType) : Prop :=
  IsKappaTree κ ht ∧ κ < #{B : Set T | IsTreeBranch ht B}

/-- The Generalized Continuum Hypothesis (`GCH`): for every infinite cardinal `κ`,
`2^κ = Order.succ κ`. -/
abbrev GCH : Prop :=
  ∀ κ : Cardinal.{0}, (ℵ₀ : Cardinal.{0}) ≤ κ → (2 : Cardinal.{0}) ^ κ = Order.succ κ

/-- A space is *pseudonormal* if every countable closed set and disjoint closed set can be
separated by disjoint open sets. -/
abbrev IsPseudonormal (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F G : Set X, IsClosed F → IsClosed G → Disjoint F G → F.Countable →
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ F ⊆ U ∧ G ⊆ V ∧ Disjoint U V

/-- A space has *property `D`* if every countable closed discrete subset has a discrete open
expansion (equivalently, can be separated from any disjoint closed set). -/
abbrev HasPropertyD (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsClosed D → IsDiscrete D → D.Countable →
    ∀ F : Set X, IsClosed F → Disjoint D F →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ D ⊆ U ∧ F ⊆ V ∧ Disjoint U V

/-- A continuous surjection `f : X → Y` is *quasi-perfect* if it is closed and all its fibers
are countably compact. -/
abbrev IsQuasiPerfectMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  Continuous f ∧ Surjective f ∧ IsClosedMap f ∧ ∀ y : Y, CountablyCompactSpace (f ⁻¹' {y})

/-- Van Douwen's cardinal `μ`: the least cardinal `κ` for which there exists a family of `κ`
sequentially compact `T₃.₅` spaces whose product is not sequentially compact. -/
noncomputable abbrev seqCompactProductCardinal : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} |
    ∃ (I : Type) (X : I → Type) (_ : ∀ i, TopologicalSpace (X i)),
      #I = κ ∧ (∀ i, T35Space (X i) ∧ SeqCompactSpace (X i)) ∧
      ¬ SeqCompactSpace (∀ i, X i)}

/-- The closed-embedding exponent `Exp_Y(X)`: the least cardinal `κ` such that `X` embeds as a
closed subspace of `Y^κ` (with `sInf ∅` representing non-embeddability). -/
noncomputable abbrev closedEmbedExp (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ (I : Type) (e : X → (I → Y)), #I = κ ∧ IsClosedEmbedding e}

/-- A subset `X ⊆ ℝ` is a *`σ`-set* if every `G_δ` subset of `X` is an `F_σ` subset of `X`. -/
abbrev IsSigmaSetReal (X : Set ℝ) : Prop :=
  ∀ A : Set X, IsGδ A → ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n

/-- Transfinite Borel additive hierarchy `Σ⁰_α` on a topological space `X`, indexed by
`α : Ordinal.{0}`: `Σ⁰_0` is the open sets, and `Σ⁰_α` (`α > 0`) consists of countable unions
of complements of sets in `⋃_{β < α} Σ⁰_β`. -/
abbrev IsBorelAdditiveOfRank (X : Type) [TopologicalSpace X] (α : Ordinal.{0})
    (B : Set X) : Prop :=
  ∀ ℋ : Ordinal.{0} → Set (Set X),
    (∀ U : Set X, IsOpen U → U ∈ ℋ 0) →
    (∀ γ : Ordinal.{0}, ∀ f : ℕ → Set X,
      (∀ n, ∃ β < γ, (f n)ᶜ ∈ ℋ β) → (⋃ n, f n) ∈ ℋ γ) →
    B ∈ ℋ α

/-- A subset `X ⊆ ℝ` has *bounded Borel order* if there exists `α < ω₁` such that every Borel
subset of `X` belongs to `Σ⁰_α(X)`. -/
abbrev HasBoundedBorelOrder (X : Set ℝ) : Prop :=
  ∃ α : Ordinal.{0}, α < Ordinal.omega 1 ∧
    ∀ B : Set X, IsBorelSet B → IsBorelAdditiveOfRank X α B

/-- A subset `A ⊆ ℝ` is *universally measurable* if for every finite Borel probability measure
`μ` on `ℝ` (represented as a countably additive `[0, 1]`-valued function on Borel sets),
there exist Borel sets `B₁ ⊆ A ⊆ B₂` with `μ(B₂ \ B₁) = 0`. -/
abbrev IsUniversallyMeasurableReal (A : Set ℝ) : Prop :=
  ∀ μ : Set ℝ → ℝ,
    (∀ B, IsBorelSet B → 0 ≤ μ B ∧ μ B ≤ 1) →
    μ ∅ = 0 → μ univ = 1 →
    (∀ f : ℕ → Set ℝ, (∀ n, IsBorelSet (f n)) → Pairwise (Disjoint on f) →
      HasSum (fun n => μ (f n)) (μ (⋃ n, f n))) →
    ∃ B₁ B₂ : Set ℝ, IsBorelSet B₁ ∧ IsBorelSet B₂ ∧ B₁ ⊆ A ∧ A ⊆ B₂ ∧ μ (B₂ \ B₁) = 0

/-- A point `p ∈ βℕ \ ℕ` is an *R-point* (van Mill) if there exists an open `F_σ`-subset `U` of
`βℕ \ ℕ` with `p ∈ closure U` such that `p ∉ closure A` for every subset `A ⊆ U` of cardinality
strictly less than `𝔠`. -/
abbrev IsRPoint (p : BetaNatRemainder) : Prop :=
  ∃ U : Set BetaNatRemainder, IsOpen U ∧
    (∃ F : ℕ → Set BetaNatRemainder, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n) ∧
    p ∈ closure U ∧
    ∀ A : Set BetaNatRemainder, A ⊆ U → #A < (Cardinal.continuum : Cardinal.{0}) → p ∉ closure A

/-- A closed subset `P` of a space `X` is a *P-set* if every `G_δ` set containing `P` contains
`P` in its interior. -/
abbrev IsPSet {X : Type u} [TopologicalSpace X] (P : Set X) : Prop :=
  IsClosed P ∧ ∀ G : Set X, IsGδ G → P ⊆ G → P ⊆ interior G

/-- A point `p ∈ βℕ \ ℕ` is a *`P_𝔠`-point* if the intersection of fewer than `𝔠` open
neighborhoods of `p` is still a neighborhood of `p`. -/
abbrev IsPContinuumPoint (p : BetaNatRemainder) : Prop :=
  ∀ 𝒰 : Set (Set BetaNatRemainder), #𝒰 < (Cardinal.continuum : Cardinal.{0}) →
    (∀ U ∈ 𝒰, IsOpen U ∧ p ∈ U) → p ∈ interior (⋂₀ 𝒰)

/-! ### 2A. Cardinal Functions, Sequential Compactness, and Box Products -/

/-- No Kurepa trees implying character `≤ ℵ₁` for `ω₁` in first-countable spaces
[handbook-set-theoretic-topology, Ch. 2, p. 102; Type B (Conditional)]: does the non-existence
of an `ℵ₁`-Kurepa tree (`¬KH`) imply that whenever `ω₁` embeds in a first-countable `T₃`
space `X`, the embedded copy of `ω₁` has a neighborhood base of size at most `ℵ₁` in `X`? -/
def NotKhImpliesCharacterOmegaOneFirstCountable : Prop :=
  (¬ ∃ (T : Type) (_ : PartialOrder T) (ht : T → (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType),
      IsKappaKurepaTree (Cardinal.aleph 1) ht) →
    ∀ (X : Type) [TopologicalSpace X] (e : TopologyByExample.OmegaOne → X),
      RegularSpace X → T1Space X → FirstCountableTopology X → IsEmbedding e →
      ∃ ℬ : Set (Set X), #ℬ ≤ (Cardinal.aleph 1 : Cardinal.{0}) ∧
        (∀ U ∈ ℬ, IsOpen U ∧ range e ⊆ U) ∧
        (∀ W : Set X, IsOpen W → range e ⊆ W → ∃ U ∈ ℬ, U ⊆ W)

/-- Spread attainment at singular cardinals of uncountable cofinality above `𝔠`
[handbook-set-theoretic-topology, Ch. 2, p. 108; Type A (ZFC)]: if `X` is Hausdorff and
`s(X) = μ` is a singular cardinal of uncountable cofinality with `2^{ℵ₀} < μ`, must `X` have
a discrete subset of cardinality `μ`? -/
def SpreadAttainmentSingularUncountableCofAboveContinuum : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T2Space X →
      (Cardinal.continuum : Cardinal.{0}) < topSpread X →
      (ℵ₀ : Cardinal.{0}) < (Cardinal.ord (topSpread X)).cof →
      (Cardinal.ord (topSpread X)).cof < topSpread X →
      ∃ D : Set X, IsDiscrete D ∧ #D = topSpread X

/-- Compact non-sequentially-compact space of cardinality `2^𝔱`
[handbook-set-theoretic-topology, Ch. 3, Question 6.6, p. 129; Type A (ZFC)]: does there exist
in ZFC a compact Hausdorff space of cardinality `2^𝔱` that is not sequentially compact? -/
def CompactCardTwoPowTowerNotSeqCompact : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    CompactSpace X ∧ T2Space X ∧
      #X = (2 : Cardinal.{0}) ^ TopologyByExample.towerNumber ∧
      ¬ SeqCompactSpace X

/-- Ismail–Nyikos sequentiality criterion in ZFC [handbook-set-theoretic-topology, Ch. 3,
Question 6.7, p. 129; Type A (ZFC)]: in ZFC, if `X` is a compact Hausdorff space in which every
countably compact subspace is closed, must `X` be sequential? -/
def IsmailNyikosCountablyCompactClosedEquivSequentialZfc : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    CompactSpace X → T2Space X →
      (∀ A : Set X, CountablyCompactSpace A → IsClosed A) →
      SequentialSpace X

/-- Van Douwen's Question 6.10 (`μ = 𝔱`) [handbook-set-theoretic-topology, Ch. 3,
Question 6.10, p. 130; Type A (ZFC)]: is the least cardinal `μ` of sequentially compact
Tychonoff spaces whose product is not sequentially compact equal to the tower number `𝔱`? -/
def SeqCompactProductCardinalEqualsTower : Prop :=
  seqCompactProductCardinal = TopologyByExample.towerNumber

/-- Van Douwen's Question 6.10 (`μ = 𝔰`) [handbook-set-theoretic-topology, Ch. 3,
Question 6.10, p. 130; Type A (ZFC)]: is the least cardinal `μ` of sequentially compact
Tychonoff spaces whose product is not sequentially compact equal to the splitting number `𝔰`? -/
def SeqCompactProductCardinalEqualsSplitting : Prop :=
  seqCompactProductCardinal = CardinalCharacteristics.splittingNumber

/-- Van Douwen's Question 8.17 on `Exp_ℝ(X) < Exp_ω(X) < ∞` [handbook-set-theoretic-topology,
Ch. 3, Question 8.17, p. 144; Type A (ZFC)]: does there exist a non-locally-compact metrizable
space `X` embedding as a closed subspace of some `ℕ^κ` such that `Exp_ℝ(X) < Exp_ℕ(X)`? -/
def NonLocallyCompactMetricExpRealLtExpOmega : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    MetrizableSpace X ∧ ¬ LocallyCompactSpace X ∧
      (∃ (I : Type) (e : X → (I → ℕ)), IsClosedEmbedding e) ∧
      closedEmbedExp X ℝ < closedEmbedExp X ℕ

/-- Van Douwen's Question 12.6 on first-countable pseudocompact spaces
[handbook-set-theoretic-topology, Ch. 3, Question 12.6, p. 155; Type A (ZFC)]: does there exist
in ZFC a first-countable separable locally compact Tychonoff pseudocompact space that is not
countably compact and has no uncountable closed discrete subset? -/
def ZfcFirstCountablePseudocompactNonCountablyCompactOmegaOneCompact : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    T35Space X ∧ FirstCountableTopology X ∧ SeparableSpace X ∧ LocallyCompactSpace X ∧
      PseudocompactSpace X ∧ ¬ CountablyCompactSpace X ∧
      ∀ D : Set X, IsClosed D → IsDiscrete D → D.Countable

/-- ZFC `≤ ω₁`-collectionwise Hausdorff non-collectionwise Hausdorff Moore space
[handbook-set-theoretic-topology, Ch. 3, p. 156; Type A (ZFC)]: does there exist in ZFC a
Moore space in which every closed discrete subset of size `≤ ℵ₁` can be separated by pairwise
disjoint open sets, yet the space is not collectionwise Hausdorff? -/
def ZfcOmegaOneCwhNonCwhMooreSpace : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    IsMooreSpace X ∧ ¬ IsCollectionwiseHausdorff X ∧
      ∀ D : Set X, IsClosed D → IsDiscrete D → #D ≤ (Cardinal.aleph 1 : Cardinal.{0}) →
        ∃ U : D → Set X, (∀ x, IsOpen (U x) ∧ x.val ∈ U x) ∧ Pairwise (Disjoint on U)

/-- ZFC first-countable property-`D` non-pseudonormal space [handbook-set-theoretic-topology,
Ch. 3, p. 156; Type A (ZFC)]: does there exist in ZFC a first-countable regular `T₁` space
with property `D` that is not pseudonormal? -/
def ZfcFirstCountablePropertyDNonPseudonormal : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    RegularSpace X ∧ T1Space X ∧ FirstCountableTopology X ∧
      HasPropertyD X ∧ ¬ IsPseudonormal X

/-- Normality of uncountable box products of locally compact metrizable spaces
[handbook-set-theoretic-topology, Ch. 4, p. 177; Type A (ZFC)]: can the box product of
uncountably many non-singleton locally compact metrizable spaces ever be normal? -/
def UncountableBoxProductLocallyCompactMetricNormal : Prop :=
  ∃ (I : Type) (X : I → Type) (_ : ∀ i, TopologicalSpace (X i)),
    Uncountable I ∧
      (∀ i, Nontrivial (X i) ∧ LocallyCompactSpace (X i) ∧ MetrizableSpace (X i)) ∧
      @NormalSpace (∀ i, X i) (boxTopology X)

/-- Normality implying paracompactness in countable box products of compacta
[handbook-set-theoretic-topology, Ch. 4, p. 180; Type A (ZFC)]: if the box product of
countably many compact Hausdorff spaces is normal, must it be paracompact? -/
def CountableBoxProductCompactNormalImpliesParacompact : Prop :=
  ∀ (X : ℕ → Type) [∀ n, TopologicalSpace (X n)],
    (∀ n, CompactSpace (X n) ∧ T2Space (X n)) →
    @NormalSpace (∀ n, X n) (boxTopology X) →
    @ParacompactSpace (∀ n, X n) (boxTopology X)

/-- Normality of the countable box product `□^ω(ω + 1)` in ZFC
[handbook-set-theoretic-topology, Ch. 4, p. 194; Type A (ZFC)]: is the countable box product
of copies of `ω + 1` normal in ZFC? -/
def BoxOmegaPlusOneOmegaNormalZfc : Prop :=
  @NormalSpace (ℕ → OnePoint ℕ) (boxTopology (fun _ : ℕ => OnePoint ℕ))

/-! ### 2B. Special Sets of Reals, Trees, Suslin/Kurepa Hypotheses, and S/L-Spaces -/

/-- Mauldin's problem on bounded Borel order and relatively analytic sets
[handbook-set-theoretic-topology, Ch. 5, p. 207; Type C (Consistency)]: is it consistent with
ZFC that there exists a subset `X ⊆ ℝ` of bounded Borel order possessing a relatively analytic
subset that is not relatively Borel in `X`? -/
def MauldinBoundedBaireOrderNonRelativelyBorelAnalytic : Prop :=
  ∃ X : Set ℝ, HasBoundedBorelOrder X ∧
    ∃ A : Set ℝ, IsAnalyticSet A ∧ ¬ IsBorelSet ({x : X | x.val ∈ A} : Set X)

/-- Mauldin's problem on the cardinality of universally measurable sets of reals
[handbook-set-theoretic-topology, Ch. 5, p. 209; Type A (ZFC)]: does ZFC prove that there are
strictly more than `2^{ℵ₀}` universally measurable subsets of `ℝ`? -/
def MauldinMoreThanContinuumUniversallyMeasurable : Prop :=
  (Cardinal.continuum : Cardinal.{0}) < #{A : Set ℝ | IsUniversallyMeasurableReal A}

/-- Continuous surjection of a `σ`-set onto `ℝ` [handbook-set-theoretic-topology, Ch. 5,
p. 220; Type C (Consistency)]: is it consistent with ZFC that there exists a `σ`-set `X ⊆ ℝ`
admitting a continuous surjection onto `ℝ`? -/
def ConsistentSigmaSetMapsOntoReal : Prop :=
  ∃ X : Set ℝ, IsSigmaSetReal X ∧ ∃ f : X → ℝ, Continuous f ∧ Surjective f

/-- Generalized Suslin Hypothesis (GSH) [handbook-set-theoretic-topology, Ch. 6, p. 245;
Type C (Consistency)]: is it consistent with ZFC that no uncountable regular cardinal `κ`
admits a `κ`-Suslin tree? -/
def GeneralizedSuslinHypothesisConsistent : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ → κ.IsRegular →
    ¬ ∃ (T : Type) (_ : PartialOrder T) (ht : T → κ.ord.ToType), IsKappaSuslinTree κ ht

/-- GCH and the Suslin hypothesis at `ℵ₂` [handbook-set-theoretic-topology, Ch. 6, p. 267;
Type B (Conditional)]: does GCH imply the existence of an `ℵ₂`-Suslin tree? -/
def GchImpliesNotSuslinHypothesisAlephTwo : Prop :=
  GCH →
    ∃ (T : Type) (_ : PartialOrder T)
      (ht : T → (Cardinal.aleph 2 : Cardinal.{0}).ord.ToType),
      IsKappaSuslinTree (Cardinal.aleph 2) ht

/-- Non-club-isomorphic `σ`-closed `ℵ₂`-Aronszajn trees under GCH
[handbook-set-theoretic-topology, Ch. 6, p. 269; Type B (Conditional)]: does GCH imply that
there exist two `σ`-closed `ℵ₂`-Aronszajn trees whose restrictions to every club subset of
`ω₂` fail to be order-isomorphic? -/
def GchImpliesTwoNonClubIsomorphicSigmaClosedAlephTwoAronszajn : Prop :=
  GCH →
    let κ : Cardinal.{0} := Cardinal.aleph 2
    ∃ (T₁ T₂ : Type) (_ : PartialOrder T₁) (_ : PartialOrder T₂)
      (ht₁ : T₁ → κ.ord.ToType) (ht₂ : T₂ → κ.ord.ToType),
      IsKappaAronszajnTree κ ht₁ ∧ IsKappaAronszajnTree κ ht₂ ∧
      (∀ f : ℕ → T₁, Monotone f → ∃ u : T₁, ∀ n, f n ≤ u) ∧
      (∀ f : ℕ → T₂, Monotone f → ∃ u : T₂, ∀ n, f n ≤ u) ∧
      ∀ C : Set κ.ord.ToType,
        (∀ α : κ.ord.ToType, ∃ β ∈ C, α ≤ β) →
        (∀ S : Set κ.ord.ToType, S ⊆ C → S.Nonempty → (∃ γ, ∀ s ∈ S, s < γ) →
          ∃ μ ∈ C, IsLUB S μ) →
        IsEmpty ({x : T₁ // ht₁ x ∈ C} ≃o {y : T₂ // ht₂ y ∈ C})

/-- Kurepa Hypothesis `KH_{ℵ_ω}` under GCH [handbook-set-theoretic-topology, Ch. 6, §8, p. 282;
Type B (Conditional)]: does GCH imply the existence of an `ℵ_ω`-Kurepa family, i.e., a family
`ℱ ⊆ 𝒫(ℵ_ω)` of size `> ℵ_ω` whose trace `{A ∩ X : A ∈ ℱ}` on every infinite `X ⊆ ℵ_ω` of size
`< ℵ_ω` has size `≤ |X|`? -/
def KurepaHypothesisAtAlephOmega : Prop :=
  GCH →
    let κ : Cardinal.{0} := Cardinal.aleph Ordinal.omega0
    ∃ ℱ : Set (Set κ.ord.ToType),
      κ < #ℱ ∧
      ∀ X : Set κ.ord.ToType, X.Infinite → #X < κ →
        #{t : Set κ.ord.ToType | ∃ A ∈ ℱ, t = A ∩ X} ≤ #X

/-- ZFC Baire `ω₁`-tree of size `≤ 𝔠` with special off-diagonal square
[handbook-set-theoretic-topology, Ch. 6, p. 282; Type A (ZFC)]: does there exist in ZFC a
Baire `ω₁`-tree `U` of cardinality `≤ 𝔠` such that the off-diagonal tree product
`{(t, u) ∈ U × U : ht t = ht u ∧ t ≠ u}` is a countable union of antichains? -/
def ZfcBaireTreeSizeCSpecialOffDiagonal : Prop :=
  ∃ (U : Type) (_ : PartialOrder U) (ht : U → (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType),
    IsKappaTree (Cardinal.aleph 1) ht ∧ #U ≤ (Cardinal.continuum : Cardinal.{0}) ∧
    (∀ D : ℕ → Set U,
      (∀ n, (∀ x : U, ∃ y ∈ D n, x ≤ y) ∧ ∀ x ∈ D n, ∀ y : U, x ≤ y → y ∈ D n) →
      ∀ x : U, ∃ y : U, x ≤ y ∧ ∀ n, y ∈ D n) ∧
    ∃ f : {p : U × U // ht p.fst = ht p.snd ∧ p.fst ≠ p.snd} → ℕ,
      ∀ p q, f p = f q → p ≠ q →
        ¬ (p.val.fst ≤ q.val.fst ∧ p.val.snd ≤ q.val.snd)

/-- First-countable L-space implies first-countable S-space [handbook-set-theoretic-topology,
Ch. 8, p. 320; Type A (ZFC)]: does the existence of a first-countable regular L-space imply
the existence of a first-countable regular S-space? -/
def FirstCountableLSpaceImpliesFirstCountableSSpace : Prop :=
  (∃ (X : Type) (_ : TopologicalSpace X),
      RegularSpace X ∧ T1Space X ∧ FirstCountableTopology X ∧
      topHereditaryLindelof X ≤ (ℵ₀ : Cardinal.{0}) ∧ ¬ SeparableSpace X) →
    ∃ (Y : Type) (_ : TopologicalSpace Y),
      RegularSpace Y ∧ T1Space Y ∧ FirstCountableTopology Y ∧
      topHereditaryDensity Y ≤ (ℵ₀ : Cardinal.{0}) ∧ ¬ LindelofSpace Y

/-! ### 2C. Generalized Metric Spaces and `βℕ \ ℕ` -/

/-- Reed's question on perfectly normal locally compact spaces under `MA + ¬CH`
[handbook-set-theoretic-topology, Ch. 9, p. 402; Type B (Conditional)]: under `MA + ¬CH`, is
every perfectly normal locally compact Hausdorff space subparacompact? -/
def ReedMaNotChPerfectlyNormalLocallyCompactSubparacompact : Prop :=
  MartinsAxiom → (Cardinal.aleph 1 : Cardinal.{0}) < Cardinal.continuum →
    ∀ (X : Type) [TopologicalSpace X],
      T2Space X → LocallyCompactSpace X → PerfectlyNormalSpace X → IsSubparacompact X

/-- Consistency of perfectly normal paracompact spaces with point-countable base being
metrizable [handbook-set-theoretic-topology, Ch. 10, p. 461; Type C (Consistency)]: is it
consistent with ZFC that every perfectly normal paracompact Hausdorff space with a
point-countable base is metrizable? -/
def ConsistentPerfectlyNormalParacompactPcbMetrizable : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T2Space X → PerfectlyNormalSpace X → ParacompactSpace X →
      HasPointCountableBase X → MetrizableSpace X

/-- Consistency of perfectly normal spaces with point-countable base being metrizable
[handbook-set-theoretic-topology, Ch. 10, p. 461; Type C (Consistency)]: is it consistent with
ZFC that every perfectly normal `T₁` space with a point-countable base is metrizable? -/
def ConsistentPerfectlyNormalPcbMetrizable : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T1Space X → PerfectlyNormalSpace X → HasPointCountableBase X → MetrizableSpace X

/-- Consistency of every point of `βℕ \ ℕ` being an R-point [handbook-set-theoretic-topology,
Ch. 11, Question 5, p. 549; Type C (Consistency)]: is it consistent with ZFC that every point
of `βℕ \ ℕ` is an R-point? -/
def ConsistentEveryPointOmegaStarIsRPoint : Prop :=
  ∀ p : BetaNatRemainder, IsRPoint p

/-- ZFC ccc closed P-set in `βℕ \ ℕ` [handbook-set-theoretic-topology, Ch. 11, p. 524 &
Question 6, p. 549; Type A (ZFC)]: does there exist in ZFC a nonempty closed ccc P-set in
`βℕ \ ℕ`? -/
def ZfcCccClosedPSetInOmegaStar : Prop :=
  ∃ P : Set BetaNatRemainder, P.Nonempty ∧ IsPSet P ∧
    topCellularity P ≤ (ℵ₀ : Cardinal.{0})

/-- ZFC separable closed subspace of `βℕ \ ℕ` not a retract of `βℕ`
[handbook-set-theoretic-topology, Ch. 11, Question 12, p. 549; Type A (ZFC)]: does there exist
in ZFC a nonempty separable closed subspace of `βℕ \ ℕ` that is not a retract of `βℕ`? -/
def ZfcSeparableClosedSubspaceOmegaStarNotRetract : Prop :=
  ∃ F : Set BetaNatRemainder, F.Nonempty ∧ IsClosed F ∧ SeparableSpace F ∧
    ¬ ∃ r : Ultrafilter ℕ → F, Continuous r ∧ ∀ x : F, r x.val.val = x

/-- ZFC point of `βℕ \ ℕ` whose complement is not `C*`-embedded
[handbook-set-theoretic-topology, Ch. 11, Question 17, p. 550; Type A (ZFC)]: does there exist
in ZFC a point `p ∈ βℕ \ ℕ` such that `(βℕ \ ℕ) \ {p}` is not `C*`-embedded in `βℕ \ ℕ`? -/
def ZfcPointOmegaStarComplementNotCStarEmbedded : Prop :=
  ∃ p : BetaNatRemainder, ¬ IsCStarEmbedded ({p}ᶜ : Set BetaNatRemainder)

/-- Two non-autohomeomorphic `P_𝔠`-points in `βℕ \ ℕ` under `MA + ¬CH`
[handbook-set-theoretic-topology, Ch. 11, Question 18, p. 550; Type B (Conditional)]: does
`MA + ¬CH` imply that there exist two `P_𝔠`-points `p, q ∈ βℕ \ ℕ` such that no
autohomeomorphism of `βℕ \ ℕ` maps `p` to `q`? -/
def MaImpliesTwoNonAutohomeoPcPointsOmegaStar : Prop :=
  MartinsAxiom → (Cardinal.aleph 1 : Cardinal.{0}) < Cardinal.continuum →
    ∃ p q : BetaNatRemainder, IsPContinuumPoint p ∧ IsPContinuumPoint q ∧
      ∀ h : BetaNatRemainder ≃ₜ BetaNatRemainder, h p ≠ q

/-- ZFC point of `βℕ \ ℕ` whose every non-principal `βf`-image has character `𝔠`
[handbook-set-theoretic-topology, Ch. 11, Question 24, p. 550; Type A (ZFC)]: does there exist
in ZFC a point `p ∈ βℕ \ ℕ` such that for every `f : ℕ → ℕ`, either `βf(p) ∈ ℕ` or
`χ(βf(p), βℕ) = 𝔠`? -/
def ZfcPointOmegaStarEveryImageCharacterC : Prop :=
  ∃ p : BetaNatRemainder, ∀ f : ℕ → ℕ,
    let q : Ultrafilter ℕ := p.val.map f
    ¬ IsFreeUltrafilter q ∨
      topCharacterAt (Ultrafilter ℕ) q = (Cardinal.continuum : Cardinal.{0})

/-! ### 2D. Countable Compactness, Initial `κ`-Compactness, and Manifolds -/

/-- A space is *initially `κ`-compact* if every open cover of cardinality `≤ κ` has a finite
subcover. -/
abbrev IsInitiallyKappaCompact (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), IsOpenCover 𝒰 → #𝒰 ≤ κ →
    ∃ ℱ : Set (Set X), ℱ ⊆ 𝒰 ∧ ℱ.Finite ∧ ⋃₀ ℱ = univ

/-- A space is *totally initially `κ`-compact* if every family of subsets of cardinality `≤ κ`
with the finite intersection property admits a nonempty compact set meeting the closure of
every member. -/
abbrev IsTotallyInitiallyKappaCompact (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] :
    Prop :=
  ∀ ℱ : Set (Set X), #ℱ ≤ κ →
    (∀ 𝒢 : Set (Set X), 𝒢 ⊆ ℱ → 𝒢.Finite → (⋂₀ 𝒢).Nonempty) →
    ∃ K : Set X, IsCompact K ∧ K.Nonempty ∧ ∀ F ∈ ℱ, (K ∩ closure F).Nonempty

/-- A space is *`κ`-total* if every family of subsets of cardinality `≤ κ` with the finite
intersection property extends to a filter base converging to a nonempty compact subset. -/
abbrev IsKappaTotal (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ ℱ : Set (Set X), #ℱ ≤ κ →
    (∀ 𝒢 : Set (Set X), 𝒢 ⊆ ℱ → 𝒢.Finite → (⋂₀ 𝒢).Nonempty) →
    ∃ (K : Set X) (𝒢 : Set (Set X)), IsCompact K ∧ K.Nonempty ∧ ℱ ⊆ 𝒢 ∧
      (∀ ℋ : Set (Set X), ℋ ⊆ 𝒢 → ℋ.Finite → (⋂₀ ℋ).Nonempty) ∧
      ∀ U : Set X, IsOpen U → K ⊆ U → ∃ G ∈ 𝒢, G ⊆ U

/-- A space is *`ω`-bounded* if every countable subset has compact closure. -/
abbrev IsOmegaBoundedSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, C.Countable → IsCompact (closure C)

/-- A space is *simply connected* if it is path-connected and every continuous loop `S¹ → X` is
null-homotopic. -/
abbrev IsSimplyConnected (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ f : UnitSphere 1 → X, Continuous f →
      ∃ (H : UnitSphere 1 × Icc (0 : ℝ) 1 → X) (c : X), Continuous H ∧
        (∀ s, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f s) ∧
        (∀ s, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = c)

/-- A *long pipe* in dimension `n`: a connected `ω`-bounded `n`-manifold expressible as an
increasing union of `ω₁` open subspaces `U_α` (`α < ω₁`) each with compact closure
`closure (U_α) ⊆ U_{α+1}` and `frontier (U_α)` connected. -/
abbrev IsLongPipe (n : ℕ) (P : Type) [TopologicalSpace P] : Prop :=
  IsGeneralNManifold n P ∧ ConnectedSpace P ∧ IsOmegaBoundedSpace P ∧
    ∃ U : TopologyByExample.OmegaOne → Set P,
      (∀ α, IsOpen (U α) ∧ IsCompact (closure (U α)) ∧ IsConnected (frontier (U α))) ∧
      (∀ α β, α < β → closure (U α) ⊆ U β) ∧
      (⋃ α, U α) = univ

/-- Vaughan's question on reducing `2^𝔠` in the product countable-compactness test
[handbook-set-theoretic-topology, Ch. 12, p. 571; Type A (ZFC)]: is there a cardinal
`κ < 2^𝔠` such that for every `T₃.₅` space `X`, countable compactness of `X^κ` implies
countable compactness of all powers `X^μ`? -/
def VaughanReduceTwoPowCInProductCountableCompactness : Prop :=
  ∃ κ : Cardinal.{0}, κ < (2 : Cardinal.{0}) ^ (Cardinal.continuum : Cardinal.{0}) ∧
    ∀ (X : Type) [TopologicalSpace X], T35Space X →
      (∀ (I : Type), #I = κ → CountablyCompactSpace (I → X)) →
      ∀ (J : Type), CountablyCompactSpace (J → X)

/-- ZFC single sequentially compact space whose `2^𝔠`-th power is not countably compact
[handbook-set-theoretic-topology, Ch. 12, p. 573; Type A (ZFC)]: does there exist in ZFC a
sequentially compact `T₃.₅` space `S` such that `S^{2^𝔠}` is not countably compact? -/
def ZfcSingleSeqCompactSpacePowerTwoPowCNotCountCompact : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (I : Type),
    T35Space S ∧ SeqCompactSpace S ∧
      #I = (2 : Cardinal.{0}) ^ (Cardinal.continuum : Cardinal.{0}) ∧
      ¬ CountablyCompactSpace (I → S)

/-- ZFC single first-countable countably compact space with a non-countably-compact power
[handbook-set-theoretic-topology, Ch. 12, p. 583; Type A (ZFC)]: does there exist in ZFC a
first-countable countably compact `T₃` space `X` some power of which is not countably
compact? -/
def ZfcSingleFirstCountableCountCompactNonCountCompactPower : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (I : Type),
    RegularSpace X ∧ T1Space X ∧ FirstCountableTopology X ∧ CountablyCompactSpace X ∧
      ¬ CountablyCompactSpace (I → X)

/-- Productivity of total initial `κ`-compactness for uncountable `κ`
[handbook-set-theoretic-topology, Ch. 13, Question 6.4, p. 608; Type A (ZFC)]: for every
uncountable cardinal `κ`, is every product of totally initially `κ`-compact `T₃` spaces
initially `κ`-compact? -/
def TotallyInitiallyKappaCompactProductiveUncountable : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ →
    ∀ (I : Type) (X : I → Type) [∀ i, TopologicalSpace (X i)],
      (∀ i, RegularSpace (X i) ∧ T1Space (X i) ∧ IsTotallyInitiallyKappaCompact κ (X i)) →
      IsInitiallyKappaCompact κ (∀ i, X i)

/-- Productivity of total initial `κ`-compactness for singular `κ`
[handbook-set-theoretic-topology, Ch. 13, Question 6.5, p. 608; Type A (ZFC)]: for every
singular cardinal `κ`, is every product of totally initially `κ`-compact `T₃` spaces totally
initially `κ`-compact? -/
def TotallyInitiallyKappaCompactProductiveSingular : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ → (Cardinal.ord κ).cof < κ →
    ∀ (I : Type) (X : I → Type) [∀ i, TopologicalSpace (X i)],
      (∀ i, RegularSpace (X i) ∧ T1Space (X i) ∧ IsTotallyInitiallyKappaCompact κ (X i)) →
      IsTotallyInitiallyKappaCompact κ (∀ i, X i)

/-- Equivalence of total initial `κ`-compactness and `κ`-totality for singular `κ`
[handbook-set-theoretic-topology, Ch. 13, Question 6.6, p. 608; Type A (ZFC)]: for every
singular cardinal `κ`, is every totally initially `κ`-compact `T₃` space `κ`-total? -/
def TotallyInitiallyKappaCompactIsKappaTotalSingular : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ → (Cardinal.ord κ).cof < κ →
    ∀ (X : Type) [TopologicalSpace X],
      RegularSpace X → T1Space X → IsTotallyInitiallyKappaCompact κ X → IsKappaTotal κ X

/-- Characterization of cardinals where initial `κ`-compactness is productive
[handbook-set-theoretic-topology, Ch. 13, Question 6.18, p. 611; Type A (ZFC)]: if an infinite
cardinal `κ` has the property that every product of initially `κ`-compact `T₃` spaces is
initially `κ`-compact, must `κ` be a singular strong limit cardinal? -/
def InitialKappaCompactProductiveOnlySingularStrongLimit : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) ≤ κ →
    (∀ (I : Type) (X : I → Type) [∀ i, TopologicalSpace (X i)],
      (∀ i, RegularSpace (X i) ∧ T1Space (X i) ∧ IsInitiallyKappaCompact κ (X i)) →
      IsInitiallyKappaCompact κ (∀ i, X i)) →
    (Cardinal.ord κ).cof < κ ∧ ∀ μ < κ, (2 : Cardinal.{0}) ^ μ < κ

/-- Closed discrete sets as `G_δ`-sets in normal first-countable spaces under `MA + ¬CH`
[handbook-set-theoretic-topology, Ch. 14, Problem 1.2, p. 617; Type B (Conditional)]: under
`MA + ¬CH`, is every closed discrete subset of a normal first-countable `T₁` space a
`G_δ`-set? -/
def MaNotChNormalFirstCountableClosedDiscreteGDelta : Prop :=
  MartinsAxiom → (Cardinal.aleph 1 : Cardinal.{0}) < Cardinal.continuum →
    ∀ (X : Type) [TopologicalSpace X],
      T1Space X → NormalSpace X → FirstCountableTopology X →
        ∀ D : Set X, IsClosed D → IsDiscrete D → IsGδ D

/-- Collectionwise normality of normal manifolds [handbook-set-theoretic-topology, Ch. 14,
Problem 2.19, p. 624; Type C (Consistency)]: is it consistent with ZFC that every normal
general `n`-manifold (`n ≥ 1`) is collectionwise normal? -/
def EveryNormalManifoldCollectionwiseNormal : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M],
    IsGeneralNManifold n M → NormalSpace M → IsCollectionwiseNormal M

/-- Consistency of hereditarily normal manifolds of dimension `> 1` being metrizable
[handbook-set-theoretic-topology, Ch. 14, Problem 4.18, p. 643; Type C (Consistency)]: is it
consistent with ZFC that every hereditarily normal general `n`-manifold (`n ≥ 2`) is
metrizable? -/
def ConsistentHereditarilyNormalManifoldDimGtOneMetrizable : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (M : Type) [TopologicalSpace M],
    IsGeneralNManifold n M → (∀ S : Set M, NormalSpace S) → MetrizableSpace M

/-- Manifolds of weight `< 𝔠` under `¬CH` [handbook-set-theoretic-topology, Ch. 14,
Problem 4.19, p. 643; Type C (Consistency)]: is it consistent with `¬CH` that every connected
general `n`-manifold (`n ≥ 1`) of weight `< 𝔠` either is metrizable or contains an embedded
copy of `ω₁`? -/
def ConsistentNotChManifoldWeightLtCMetrizableOrOmegaOne : Prop :=
  (Cardinal.aleph 1 : Cardinal.{0}) < Cardinal.continuum ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M],
      IsGeneralNManifold n M → ConnectedSpace M →
      topWeight M < (Cardinal.continuum : Cardinal.{0}) →
      MetrizableSpace M ∨ ∃ e : TopologyByExample.OmegaOne → M, IsEmbedding e

/-- Higher-dimensional Bagpipe Conjecture for `ω`-bounded manifolds
[handbook-set-theoretic-topology, Ch. 14, Problem 5.17, p. 650; Type A (ZFC)]: does every
connected `ω`-bounded general `n`-manifold (`n ≥ 3`) contain a compact subset `K` whose
complement is a finite disjoint union of open long pipes? -/
def HigherDimBagpipeConjectureOmegaBoundedManifold : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (M : Type) [TopologicalSpace M],
    IsGeneralNManifold n M → ConnectedSpace M → IsOmegaBoundedSpace M →
    ∃ (K : Set M) (k : ℕ) (P : Fin k → Set M),
      IsCompact K ∧ Pairwise (Disjoint on P) ∧
      (∀ i, IsOpen (P i) ∧ IsLongPipe n (P i)) ∧
      Kᶜ = ⋃ i, P i

/-- Simply connected noncompact `ω`-bounded surfaces contain `ω₁`
[handbook-set-theoretic-topology, Ch. 14, p. 652; Type A (ZFC)]: does every noncompact simply
connected `ω`-bounded general `2`-manifold contain a closed copy of `ω₁`? -/
def SimplyConnectedOmegaBoundedSurfaceContainsOmegaOne : Prop :=
  ∀ (M : Type) [TopologicalSpace M],
    IsGeneralNManifold 2 M → IsSimplyConnected M → IsOmegaBoundedSpace M →
      ¬ CompactSpace M → ∃ e : TopologyByExample.OmegaOne → M, IsClosedEmbedding e

/-! ### 2E. Normality vs. Collectionwise Normality, Dowker Spaces, and Products -/

/-- A space is *symmetrizable* if its topology is determined by a symmetric distance function
`d : X × X → ℝ` (a set `F` is closed iff `d(x, F) > 0` for all `x ∉ F`). -/
abbrev IsSymmetrizableSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ d : X → X → ℝ,
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
    ∀ F : Set X, IsClosed F ↔ ∀ x ∉ F, ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ F, ε ≤ d x y

/-- A space is a *paracompact `p`-space* (`M`-space) if it admits a perfect map onto a
metrizable space (Arhangel'skii–Morita characterization). -/
abbrev IsParacompactPSpace (X : Type) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ∃ (M : Type) (_ : TopologicalSpace M) (f : X → M),
    MetrizableSpace M ∧ IsPerfectMap f

/-- A Hausdorff space `X` is a *Tamano space* if `X` is paracompact and `X × Y` is paracompact
for every paracompact Hausdorff space `Y`. -/
abbrev IsTamanoSpace (X : Type) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ParacompactSpace X ∧
    ∀ (Y : Type) [TopologicalSpace Y], T2Space Y → ParacompactSpace Y →
      ParacompactSpace (X × Y)

/-- A space `X` is *`κ`-collectionwise Hausdorff* if every closed discrete subset of cardinality
`≤ κ` can be separated by pairwise disjoint open sets. -/
abbrev IsKappaCwh (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsClosed D → IsDiscrete D → #D ≤ κ →
    ∃ U : D → Set X, (∀ x, IsOpen (U x) ∧ x.val ∈ U x) ∧ Pairwise (Disjoint on U)

/-- A space `X` is *`κ`-collectionwise normal* if every discrete family of at most `κ` closed
sets can be separated by pairwise disjoint open sets. -/
abbrev IsKappaCwn (κ : Cardinal.{0}) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (I : Type) (F : I → Set X), #I ≤ κ → (∀ i, IsClosed (F i)) → IsDiscreteFamily F →
    ∃ U : I → Set X, (∀ i, IsOpen (U i) ∧ F i ⊆ U i) ∧ Pairwise (Disjoint on U)

/-- Normal Moore spaces of size `≤ 𝔠` metrizable (consistency without large cardinals)
[handbook-set-theoretic-topology, Ch. 15, Problem 2(b)(ii), p. 703; Type C (Consistency)]: is
it consistent with ZFC (without large cardinals) that every normal Moore space of cardinality
at most `𝔠` is metrizable? -/
def NormalMooreSizeCMetrizable : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    NormalSpace X → IsMooreSpace X → #X ≤ (Cardinal.continuum : Cardinal.{0}) →
      MetrizableSpace X

/-- Ccc normal non-metrizable Moore space implies a Q-set [handbook-set-theoretic-topology,
Ch. 15, Problem 2(d), p. 703; Type A (ZFC)]: does the existence of a ccc normal non-metrizable
Moore space imply the existence of an uncountable Q-set of reals? -/
def CccNormalNonMetrizableMooreImpliesQSet : Prop :=
  (∃ (X : Type) (_ : TopologicalSpace X),
      NormalSpace X ∧ IsMooreSpace X ∧ topCellularity X ≤ (ℵ₀ : Cardinal.{0}) ∧
      ¬ MetrizableSpace X) →
    ∃ Q : Set ℝ, ¬ Q.Countable ∧ IsQSet Q

/-- Reflection of `< κ`-cwH to `κ`-cwH for spaces of character `< κ`
[handbook-set-theoretic-topology, Ch. 15, Problem 3(b), p. 703; Type A (ZFC)]: if `κ` is a
limit cardinal (or successor of a singular cardinal) and `X` is a normal `T₁` space of
character `< κ` that is `ν`-cwH for all `ν < κ`, must `X` be `κ`-cwH? -/
def LessThanKappaCwhImpliesKappaCwhSmallChar : Prop :=
  ∀ (κ : Cardinal.{0}), (ℵ₀ : Cardinal.{0}) < κ →
    ((∀ μ < κ, Order.succ μ < κ) ∨
      ∃ ν : Cardinal.{0}, (Cardinal.ord ν).cof < ν ∧ κ = Order.succ ν) →
    ∀ (X : Type) [TopologicalSpace X],
      T1Space X → NormalSpace X → topCharacter X < κ →
      (∀ ν < κ, IsKappaCwh ν X) → IsKappaCwh κ X

/-- Locally compact normal screenable spaces are paracompact [handbook-set-theoretic-topology,
Ch. 15, Problem 4(c), p. 703; Type C (Consistency)]: is every locally compact normal screenable
Hausdorff space paracompact? -/
def LocallyCompactNormalScreenableIsParacompact : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T2Space X → LocallyCompactSpace X → NormalSpace X → IsScreenable X → ParacompactSpace X

/-- Jones's inequality `2^{ℵ₀} < 2^{ℵ₁}` and countably paracompact separable spaces
[handbook-set-theoretic-topology, Ch. 15, Problem 5(b), p. 704; Type B (Conditional)]: does
`2^{ℵ₀} < 2^{ℵ₁}` imply that every countably paracompact separable `T₃` space has no
uncountable closed discrete subset? -/
def JonesInequalityCountablyParacompactSeparableNoUncountableClosedDiscrete : Prop :=
  (2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) <
      (2 : Cardinal.{0}) ^ (Cardinal.aleph 1 : Cardinal.{0}) →
    ∀ (X : Type) [TopologicalSpace X],
      RegularSpace X → T1Space X → SeparableSpace X → CountablyParacompactSpace X →
      ∀ D : Set X, IsClosed D → IsDiscrete D → D.Countable

/-- CH, small character, and `ℵ₁`-CWN implying CWN [handbook-set-theoretic-topology, Ch. 15,
Problem 6(a), p. 704; Type B (Conditional)]: under CH, is every normal `T₁` space of character
`< 2^𝔠` that is `ℵ₁`-collectionwise normal actually collectionwise normal? -/
def ChSmallCharAlephOneCwnImpliesCwn : Prop :=
  (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1 →
    ∀ (X : Type) [TopologicalSpace X],
      T1Space X → NormalSpace X →
      topCharacter X < (2 : Cardinal.{0}) ^ (Cardinal.continuum : Cardinal.{0}) →
      IsKappaCwn (Cardinal.aleph 1) X → IsCollectionwiseNormal X

/-- CH and normal non-cwH P-spaces of character `ℵ₂` [handbook-set-theoretic-topology, Ch. 15,
Problem 6(b), p. 704; Type B (Conditional)]: under CH, does there exist a normal `T₁` P-space
of character `ℵ₂` that is not collectionwise Hausdorff? -/
def ChNormalNonCwhPSpaceCharAlephTwo : Prop :=
  (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1 →
    ∃ (X : Type) (_ : TopologicalSpace X),
      T1Space X ∧ NormalSpace X ∧ IsPSpace X ∧
      topCharacter X = (Cardinal.aleph 2 : Cardinal.{0}) ∧
      ¬ IsCollectionwiseHausdorff X

/-- Existence of a Dowker space with a `σ`-disjoint base [handbook-set-theoretic-topology,
Ch. 17, p. 752; Type A (ZFC)]: does there exist a Dowker space with a `σ`-disjoint base? -/
def DowkerSpaceWithSigmaDisjointBase : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ HasSigmaDisjointBase X

/-- Rudin–Starbird closed-image problem for products with paracompact `p`-spaces
[handbook-set-theoretic-topology, Ch. 18, Problem 2, p. 799; Type A (ZFC)]: if `T` is a
paracompact `p`-space, `X × T` is normal, and `f : X → Y` is a closed continuous surjection,
must `Y × T` be normal? -/
def RudinStarbirdClosedImageNormalProductParacompactP : Prop :=
  ∀ (X Y T : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
    (f : X → Y),
    T2Space X → T2Space Y → IsParacompactPSpace T →
    NormalSpace (X × T) → Continuous f → Surjective f → IsClosedMap f →
    NormalSpace (Y × T)

/-- Closed-image preservation of paracompactness in products [handbook-set-theoretic-topology,
Ch. 18, Problem 3, p. 799; Type A (ZFC)]: if `X × Z` is paracompact and `f : X → Y` is a
closed continuous surjection onto a Hausdorff space `Y`, must `Y × Z` be paracompact? -/
def ClosedImageParacompactProduct : Prop :=
  ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y),
    T2Space X → T2Space Y → T2Space Z →
    ParacompactSpace (X × Z) → Continuous f → Surjective f → IsClosedMap f →
    ParacompactSpace (Y × Z)

/-- Kunen's perfect-preimage problem for normality of products with compacta
[handbook-set-theoretic-topology, Ch. 18, Problem 4, p. 799; Type A (ZFC)]: if `C` is compact
Hausdorff, `X` is normal, `f : X → Y` is a perfect surjection, and `Y × C` is normal, must
`X × C` be normal? -/
def KunenPerfectPreimageNormalProductCompact : Prop :=
  ∀ (X Y C : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace C]
    (f : X → Y),
    T2Space X → T2Space Y → CompactSpace C → T2Space C →
    NormalSpace X → IsPerfectMap f → NormalSpace (Y × C) →
    NormalSpace (X × C)

/-- Countable power of a Tamano space [handbook-set-theoretic-topology, Ch. 18, Problem 5a,
p. 799; Type A (ZFC)]: if `X` is a Tamano space, must `X^ℕ` be paracompact? -/
def TamanoSpaceCountablePowerParacompact : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsTamanoSpace X → ParacompactSpace (ℕ → X)

/-- Closed images of Tamano spaces [handbook-set-theoretic-topology, Ch. 18, Problem 5b,
p. 799; Type A (ZFC)]: is every closed continuous Hausdorff image of a Tamano space a Tamano
space? -/
def ClosedImageOfTamanoSpaceIsTamano : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    IsTamanoSpace X → T2Space Y → Continuous f → Surjective f → IsClosedMap f →
    IsTamanoSpace Y

/-- Lindelöf spaces whose products with all Lindelöf spaces are normal
[handbook-set-theoretic-topology, Ch. 18, Problem 6, p. 800; Type A (ZFC)]: if `X` is Lindelöf
`T₃` and `X × Y` is normal for every Lindelöf `T₃` space `Y`, must `X × Y` be Lindelöf for
every Lindelöf `T₃` space `Y`? -/
def LindelofNormalProductAllLindelofImpliesLindelof : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    RegularSpace X → T1Space X → LindelofSpace X →
    (∀ (Y : Type) [TopologicalSpace Y],
      RegularSpace Y → T1Space Y → LindelofSpace Y → NormalSpace (X × Y)) →
    ∀ (Y : Type) [TopologicalSpace Y],
      RegularSpace Y → T1Space Y → LindelofSpace Y → LindelofSpace (X × Y)

/-- Zero-dimensional compact lift preserving product normality [handbook-set-theoretic-topology,
Ch. 18, Problem 11, p. 800; Type A (ZFC)]: if `C` is compact Hausdorff and `X × C` is normal,
does there exist a zero-dimensional compact Hausdorff space `C'` mapping continuously onto `C`
such that `X × C'` is normal? -/
def NormalProductCompactZeroDimLift : Prop :=
  ∀ (X C : Type) [TopologicalSpace X] [TopologicalSpace C],
    T2Space X → CompactSpace C → T2Space C → Nonempty C → NormalSpace (X × C) →
    ∃ (C' : Type) (_ : TopologicalSpace C') (g : C' → C),
      CompactSpace C' ∧ T2Space C' ∧ ZeroDimensionalSpace C' ∧
      Continuous g ∧ Surjective g ∧ NormalSpace (X × C')

/-! ### 2F. Posets, `σ`-Ideals, Reflexive Banach Spaces, and Topological Groups -/

/-- A subset `A` of a preorder `P` is *`m`-linked* if every subset of `A` of size `≤ m` has a
common lower bound in `P`. -/
abbrev IsMLinked {P : Type u} [Preorder P] (m : ℕ) (A : Set P) : Prop :=
  ∀ F : Finset P, (F : Set P) ⊆ A → F.card ≤ m → ∃ r : P, ∀ x ∈ F, r ≤ x

/-- A poset `P` has the *strictly positive finitely additive measure* property (Horn–Tarski /
Kelley condition) on its separative quotient: equivalently, `P` carries a function
`μ : P → ℝ` with `μ p > 0`, `p ≤ q → μ p ≤ μ q`, and finite subadditivity on antichains
bounded by `1`. -/
abbrev HasStrictlyPositiveAntichainMeasure (P : Type u) [Preorder P] : Prop :=
  ∃ μ : P → ℝ, (∀ p : P, 0 < μ p) ∧ (∀ p q : P, p ≤ q → μ p ≤ μ q) ∧
    ∀ F : Finset P,
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ¬ Compatible p q) → (∑ p ∈ F, μ p) ≤ 1

/-- Horn–Tarski `σ`-`m`-linked problem [handbook-set-theoretic-topology, Ch. 19, p. 821;
Type A (ZFC)]: if a poset `P` admits a strictly positive finitely additive antichain measure
(equivalently, its Boolean algebra carries a strictly positive finitely additive measure), is
`P` a countable union of `m`-linked sets for every `m ≥ 2`? -/
def HornTarskiPositiveMeasureImpliesSigmaMLinked : Prop :=
  ∀ (P : Type) [Preorder P], HasStrictlyPositiveAntichainMeasure P →
    ∀ m : ℕ, 2 ≤ m → ∃ A : ℕ → Set P, (⋃ n, A n) = univ ∧ ∀ n, IsMLinked m (A n)

/-- Kunen's classification problem for invariant ccc Baire `σ`-ideals on `2^ℕ`
[handbook-set-theoretic-topology, Ch. 20, Question 1.27, p. 874; Type A (ZFC)]: is every proper
`σ`-ideal `ℐ` on `ℕ → Bool` containing singletons, invariant under permutations of `ℕ` and
coordinatewise XOR translations, generated by Borel sets, and satisfying ccc on Borel sets
modulo `ℐ`, necessarily equal to the meagre ideal, the Haar-null ideal, or their
intersection? -/
def KunenInvariantCccBorelIdealClassification : Prop :=
  ∀ ℐ : Set (Set (ℕ → Bool)),
    ∅ ∈ ℐ → univ ∉ ℐ → (∀ x, {x} ∈ ℐ) →
    (∀ A B, A ⊆ B → B ∈ ℐ → A ∈ ℐ) →
    (∀ f : ℕ → Set (ℕ → Bool), (∀ n, f n ∈ ℐ) → (⋃ n, f n) ∈ ℐ) →
    (∀ A ∈ ℐ, ∃ B ∈ ℐ, IsBorelSet B ∧ A ⊆ B) →
    (∀ σ : Equiv.Perm ℕ, ∀ A ∈ ℐ, {x : ℕ → Bool | x ∘ σ ∈ A} ∈ ℐ) →
    (∀ y : ℕ → Bool, ∀ A ∈ ℐ, {x : ℕ → Bool | (fun n => xor (x n) (y n)) ∈ A} ∈ ℐ) →
    (∀ 𝒜 : Set (Set (ℕ → Bool)), (∀ A ∈ 𝒜, IsBorelSet A ∧ A ∉ ℐ) →
      (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → A ∩ B ∈ ℐ) → 𝒜.Countable) →
    (ℐ = {A : Set (ℕ → Bool) | IsMeagre A}) ∨
    (∃ 𝒩 : Set (Set (ℕ → Bool)),
      (∀ A : Set (ℕ → Bool), A ∈ 𝒩 ↔
        ∀ ε : ℝ, 0 < ε → ∃ (F : ℕ → Finset ℕ) (c : ℕ → (ℕ → Bool)),
          A ⊆ ⋃ n, {x : ℕ → Bool | ∀ i ∈ F n, x i = c n i} ∧
          ∃ S : ℝ, HasSum (fun n => (2 : ℝ)⁻¹ ^ (F n).card) S ∧ S < ε) ∧
      (ℐ = 𝒩 ∨ ℐ = {A : Set (ℕ → Bool) | IsMeagre A ∧ A ∈ 𝒩}))

/-- Reflexive Banach space fixed-point property for nonexpansive maps
[handbook-set-theoretic-topology, Ch. 23, Problem 8.28, p. 1108; Type A (ZFC)]: does every
nonempty closed bounded convex subset of a reflexive real Banach space have the fixed-point
property for nonexpansive self-maps? -/
def ReflexiveBanachNonexpansiveFixedPointProperty : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    CompleteSpace E →
    (∀ Φ : (E →L[ℝ] ℝ) →L[ℝ] ℝ, ∃ x : E, ∀ φ : E →L[ℝ] ℝ, Φ φ = φ x) →
    ∀ C : Set E, IsClosed C → IsConvexSubset C → (∃ M : ℝ, ∀ x ∈ C, ‖x‖ ≤ M) → C.Nonempty →
      ∀ f : C → C, (∀ x y : C, dist (f x) (f y) ≤ dist x y) → ∃ x : C, f x = x

/-- Existence of an S-space implies existence of an S-group
[handbook-set-theoretic-topology, Ch. 24, p. 1171; Type A (ZFC)]: does the existence of a
regular S-space imply the existence of a Hausdorff topological group that is an S-space? -/
def ExistsSSpaceImpliesExistsSGroup : Prop :=
  (∃ (X : Type) (_ : TopologicalSpace X),
      RegularSpace X ∧ T1Space X ∧
      topHereditaryDensity X ≤ (ℵ₀ : Cardinal.{0}) ∧ ¬ LindelofSpace X) →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧
      topHereditaryDensity G ≤ (ℵ₀ : Cardinal.{0}) ∧ ¬ LindelofSpace G

/-! ## Part III: Juhász, *Cardinal Functions in Topology – Ten Years Later*
(`juhasz-1980-cardinal`) -/

/-- The *weak Lindelöf degree* `wL(X)` of a topological space: the least infinite cardinal `κ`
such that every open cover has a subfamily of cardinality `≤ κ` with dense union. -/
noncomputable abbrev topWeakLindelofDegree (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ℵ₀ ≤ κ ∧
    ∀ 𝒰 : Set (Set X), IsOpenCover 𝒰 →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ Dense (⋃₀ 𝒱)}

/-- `sup = max` for hereditary density at singular cardinals of countable cofinality in `T₂`
spaces [juhasz-1980-cardinal, Ch. 4, p. 102; Type A (ZFC)]: if `X` is Hausdorff and `hd(X) = μ`
is a singular cardinal with `cf(μ) = ω`, does `X` contain a subspace of density `μ`? -/
def HereditaryDensityAttainmentSingularCountableCofHausdorff : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T2Space X →
    (ℵ₀ : Cardinal.{0}) < topHereditaryDensity X →
    (Cardinal.ord (topHereditaryDensity X)).cof = (ℵ₀ : Cardinal.{0}) →
    ∃ Y : Set X, topDensity Y = topHereditaryDensity X

/-- Bell–Ginsburg–Woods `2^{wL(X) · χ(X)}` cardinality bound for `T₃` spaces
[juhasz-1980-cardinal, Ch. 2 §2.36, p. 44; Type A (ZFC)]: does `|X| ≤ 2^{wL(X) · χ(X)}` hold
for every regular Hausdorff space `X`? -/
def BellGinsburgWoodsWeakLindelofCharBoundT3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    RegularSpace X → T1Space X →
    #X ≤ (2 : Cardinal.{0}) ^ (max (topWeakLindelofDegree X) (topCharacter X))

/-- Weakly Lindelöf first-countable Tychonoff space cardinality bound `≤ 𝔠`
[juhasz-1980-cardinal, Ch. 2 §2.36, p. 44; Type A (ZFC)]: does every weakly Lindelöf
first-countable Tychonoff space have cardinality at most `2^{ℵ₀}`? -/
def WeaklyLindelofFirstCountableTychonoffCardLeC : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T35Space X → IsWeaklyLindelof X → FirstCountableTopology X →
    #X ≤ (Cardinal.continuum : Cardinal.{0})

/-- Arhangel'skii's `2^{L(X) · t(X) · ψ(X)}` cardinality bound for Hausdorff spaces
[juhasz-1980-cardinal, Ch. 2, pp. 37–38; Type A (ZFC)]: does `|X| ≤ 2^{L(X) · t(X) · ψ(X)}`
hold for every Hausdorff space `X` (in particular, does every Lindelöf countably tight
Hausdorff space with `G_δ` points have cardinality at most `2^{ℵ₀}`)? -/
def ArhangelskiiLindelofTightnessPseudocharBound : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    T2Space X →
    #X ≤ (2 : Cardinal.{0}) ^
      (max (topLindelofDegree X) (max (topTightness X) (topPseudocharacter X)))

/-! ## Part IV: Srivastava, *A Course on Borel Sets* (`srivastava-1998-borel-sets`) -/

/-- A function `f : X → Y` between topological spaces is *Borel measurable* if preimages of
open sets are Borel. -/
abbrev IsBorelMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsBorelSet (f ⁻¹' U)

/-- A function `f : X → Y` has *bounded Borel class* if there is a countable ordinal `α < ω₁`
such that the preimage of every open set in `Y` lies in the additive Borel class `Σ⁰_α(X)`. -/
abbrev HasBoundedBorelClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∃ α : Ordinal.{0}, α < Ordinal.omega 1 ∧
    ∀ U : Set Y, IsOpen U → IsBorelAdditiveOfRank X α (f ⁻¹' U)

/-- A continuous action of a topological group `G` on a topological space `X`. -/
abbrev IsContinuousGroupAction {G X : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (act : G → X → X) : Prop :=
  Continuous (fun p : G × X => act p.fst p.snd) ∧
    (∀ x, act 1 x = x) ∧ (∀ g h x, act (g * h) x = act g (act h x))

/-- An equivalence relation `E` on `X` has *perfectly many equivalence classes* if there is a
continuous injection of the Cantor space `ℕ → Bool` into `X` whose range consists of pairwise
`E`-inequivalent points. -/
abbrev HasPerfectlyManyClasses {X : Type} [TopologicalSpace X] (E : X → X → Prop) : Prop :=
  ∃ e : (ℕ → Bool) → X, Continuous e ∧ ∀ a b : ℕ → Bool, a ≠ b → ¬ E (e a) (e b)

/-- An equivalence relation `E` on `X` has *countably many equivalence classes* if there is a
countable subset meeting every equivalence class. -/
abbrev HasCountablyManyClasses {X : Type} (E : X → X → Prop) : Prop :=
  ∃ C : Set X, C.Countable ∧ ∀ x : X, ∃ c ∈ C, E x c

/-- A. H. Stone's Problem on bounded Borel class of Borel maps between metrizable spaces
[srivastava-1998-borel-sets, Ch. 4, p. 153; Type A (ZFC)]: is every Borel measurable function
between metrizable spaces of bounded Borel class `α < ω₁`? -/
def StoneBorelMapBetweenMetrizableBoundedClass : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    MetrizableSpace X → MetrizableSpace Y →
      ∀ f : X → Y, IsBorelMap f → HasBoundedBorelClass f

/-- A. H. Stone's Problem for coanalytic domains [srivastava-1998-borel-sets, Ch. 4, p. 153;
Type A (ZFC)]: if `X ⊆ ℝ` is coanalytic (`Π¹₁`) and `Y` is metrizable, is every Borel
measurable map `f : X → Y` of bounded Borel class `α < ω₁`? -/
def StoneBorelMapCoanalyticRealToMetrizableBoundedClass : Prop :=
  ∀ (X : Set ℝ), IsAnalyticSet Xᶜ →
    ∀ (Y : Type) [TopologicalSpace Y], MetrizableSpace Y →
      ∀ f : X → Y, IsBorelMap f → HasBoundedBorelClass f

/-- The Topological Vaught Conjecture (TVC) [srivastava-1998-borel-sets, Ch. 5, p. 236;
Type A (ZFC)]: for every continuous action of a Polish group `G` on a Polish space `X`, the
orbit equivalence relation has either countably many or perfectly many orbits. -/
def TopologicalVaughtConjecture : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] (act : G → X → X),
    IsTopologicalGroup G → PolishSpace G → PolishSpace X → IsContinuousGroupAction act →
    let E : X → X → Prop := fun x y => ∃ g : G, act g x = y
    HasCountablyManyClasses E ∨ HasPerfectlyManyClasses E

/-- The Weak Topological Vaught Conjecture (WTVC) [srivastava-1998-borel-sets, Ch. 5, p. 239;
Type A (ZFC)]: for every continuous action of a Polish group `G` on a Polish space `X`, either
the space of orbits is countable or it has cardinality at least `2^{ℵ₀}`. -/
def WeakTopologicalVaughtConjecture : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] (act : G → X → X),
    IsTopologicalGroup G → PolishSpace G → PolishSpace X → IsContinuousGroupAction act →
    let E : X → X → Prop := fun x y => ∃ g : G, act g x = y
    HasCountablyManyClasses E ∨
      ∃ T : Set X, #T = (Cardinal.continuum : Cardinal.{0}) ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ E x y

/-- Stern's Problem on bounded-Borel-rank analytic equivalence relations
[srivastava-1998-borel-sets, Ch. 5, p. 244; Type A (ZFC)]: if `E` is an analytic (`Σ¹₁`)
equivalence relation on a Polish space `X` and there is `α < ω₁` such that every `E`-class
belongs to `Σ⁰_α(X)`, must `E` have either countably many or perfectly many equivalence
classes? -/
def SternBoundedBorelRankAnalyticEquivRelation : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (E : X → X → Prop),
    PolishSpace X → Equivalence E → IsAnalyticSet {p : X × X | E p.fst p.snd} →
    (∃ α : Ordinal.{0}, α < Ordinal.omega 1 ∧
      ∀ x : X, IsBorelAdditiveOfRank X α {y : X | E x y}) →
    HasCountablyManyClasses E ∨ HasPerfectlyManyClasses E

/-! ## Part V: Gao, *Invariant Descriptive Set Theory*
(`gao-2009-invariant-descriptive-set-theory`) -/

/-- The Polish topology on the infinite symmetric group `S_∞ = Equiv.Perm ℕ`, induced from the
Baire space `ℕ → ℕ`. -/
abbrev sInfinityTop : TopologicalSpace (Equiv.Perm ℕ) :=
  TopologicalSpace.induced (fun σ : Equiv.Perm ℕ => (σ : ℕ → ℕ)) inferInstance

/-- Borel reducibility `E ≤_B F` between equivalence relations on topological spaces. -/
abbrev IsBorelReducible {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, IsBorelMap f ∧ ∀ x₁ x₂ : X, E x₁ x₂ ↔ F (f x₁) (f x₂)

/-- The benchmark Borel equivalence relation `E₁` on `(ℕ → ℝ)` (eventual equality of sequences
of real numbers). -/
abbrev EquivE1 (x y : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, x n = y n

/-- The `ℓ_p` equivalence relation on `ℕ → ℝ` for real `p > 0`: `∑_n |x n - y n|^p < ∞`
(expressed without `Real.rpow` for integer `p ≥ 1`, and via `ℓ_p` for rational/integer
exponents; here for every natural `p ≥ 3`, covering the open case `p > 2`). -/
abbrev EquivEllP (p : ℕ) (x y : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ N : ℕ, (∑ n ∈ Finset.range N, |x n - y n| ^ p) ≤ M

/-- The `c_0` equivalence relation on `ℕ → ℝ`: `x n - y n → 0`. -/
abbrev EquivC0 (x y : ℕ → ℝ) : Prop :=
  Tendsto (fun n => x n - y n) atTop (𝓝 0)

/-- The space of Borel probability measures on `2^ℕ` coded by their cylinder-set weights on
finite binary prefixes `List Bool`, with the subspace topology from `List Bool → ℝ`. -/
abbrev CantorProbMeasure : Type :=
  {μ : List Bool → ℝ //
    (∀ s, 0 ≤ μ s) ∧ μ [] = 1 ∧ ∀ s, μ s = μ (s ++ [false]) + μ (s ++ [true])}

/-- Equivalence `≡_m` (mutual absolute continuity) of two Borel probability measures on `2^ℕ`:
they have the exact same null sets (characterized via open covers by cylinder sets). -/
abbrev EquivMeasure (μ ν : CantorProbMeasure) : Prop :=
  ∀ A : Set (ℕ → Bool),
    (∀ ε : ℝ, 0 < ε → ∃ s : ℕ → List Bool,
      A ⊆ ⋃ n, {x : ℕ → Bool | ∀ i : Fin (s n).length, x i.val = (s n)[i]} ∧
      ∃ S : ℝ, HasSum (fun n => μ.val (s n)) S ∧ S < ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ s : ℕ → List Bool,
      A ⊆ ⋃ n, {x : ℕ → Bool | ∀ i : Fin (s n).length, x i.val = (s n)[i]} ∧
      ∃ S : ℝ, HasSum (fun n => ν.val (s n)) S ∧ S < ε)

/-- A Polish metric space `U` is *Urysohn universal* if it is complete, separable, and every
finite metric space embeds isometrically into `U` with the one-point extension property. -/
abbrev IsUrysohnSpace (U : Type) [MetricSpace U] : Prop :=
  CompleteSpace U ∧ SeparableSpace U ∧
    (∀ (M : Type) [MetricSpace M], Finite M → ∃ e : M → U, Isometry e) ∧
    ∀ (A : Finset U) (d : U → ℝ),
      (∀ a ∈ A, 0 ≤ d a) →
      (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ d a + d b ∧ d a ≤ dist a b + d b) →
      ∃ z : U, ∀ a ∈ A, dist z a = d a

/-- The Topological Vaught Conjecture for `S_∞` (`L_{ω₁ω}`-Vaught Conjecture)
[gao-2009-invariant-descriptive-set-theory, Ch. 11, pp. 264–265 & Ch. 13, p. 305;
Type A (ZFC)]: for every continuous action of `S_∞` on a Polish space `X`, there are either
countably many or perfectly many orbits. -/
def TopologicalVaughtConjectureSInfinity : Prop :=
  letI := sInfinityTop
  ∀ (X : Type) [TopologicalSpace X] (act : Equiv.Perm ℕ → X → X),
    PolishSpace X → IsContinuousGroupAction act →
    let E : X → X → Prop := fun x y => ∃ g : Equiv.Perm ℕ, act g x = y
    HasCountablyManyClasses E ∨ HasPerfectlyManyClasses E

/-- Kechris–Louveau `E₁` Conjecture [gao-2009-invariant-descriptive-set-theory, Ch. 15, p. 350;
Type A (ZFC)]: is every Borel equivalence relation `E` on a Polish space `X` with `E₁ ≰_B E`
Borel reducible to the orbit equivalence relation of a continuous Polish group action on a
Polish space? -/
def KechrisLouveauEOneConjecture : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (E : X → X → Prop),
    PolishSpace X → Equivalence E → IsBorelSet {p : X × X | E p.fst p.snd} →
    ¬ IsBorelReducible EquivE1 E →
    ∃ (G Y : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : TopologicalSpace Y)
      (act : G → Y → Y),
      IsTopologicalGroup G ∧ PolishSpace G ∧ PolishSpace Y ∧ IsContinuousGroupAction act ∧
      IsBorelReducible E (fun y₁ y₂ => ∃ g : G, act g y₁ = y₂)

/-- Non-reducibility of `ℓ_p` (`p > 2`) to measure equivalence `≡_m`
[gao-2009-invariant-descriptive-set-theory, Ch. 15, p. 349; Type A (ZFC)]: for every integer
`p ≥ 3`, is `ℓ_p` not Borel reducible to mutual absolute continuity `≡_m` of Borel probability
measures on `2^ℕ`? -/
def EllPNotBorelReducibleToMeasureEquivForPGtTwo : Prop :=
  ∀ p : ℕ, 3 ≤ p → ¬ IsBorelReducible (EquivEllP p) EquivMeasure

/-- Reducibility of `c_0` to measure equivalence `≡_m`
[gao-2009-invariant-descriptive-set-theory, Ch. 15, p. 349; Type A (ZFC)]: is the `c_0`
equivalence relation on `ℝ^ℕ` Borel reducible to mutual absolute continuity `≡_m` of Borel
probability measures on `2^ℕ`? -/
def CZeroBorelReducibleToMeasureEquiv : Prop :=
  IsBorelReducible EquivC0 EquivMeasure

/-- Analytic complexity of homeomorphism of general Polish metric spaces
[gao-2009-invariant-descriptive-set-theory, Ch. 14, p. 341 & Ch. 15, p. 353; Type A (ZFC)]:
is the homeomorphism relation on closed subsets of the Urysohn universal space `𝕌` (equipped
with the Effros Borel structure generated by `{F closed : F ∩ U ≠ ∅}` for open `U ⊆ 𝕌`)
Borel reducible to an analytic (`Σ¹₁`) equivalence relation on a Polish space? -/
def HomeomorphismPolishMetricSpacesBorelReducibleToAnalytic : Prop :=
  ∀ (U : Type) [MetricSpace U], IsUrysohnSpace U →
    let EffrosTop : TopologicalSpace {F : Set U // IsClosed F} :=
      generateFrom {S : Set {F : Set U // IsClosed F} |
        ∃ V : Set U, IsOpen V ∧ S = {F | (F.val ∩ V).Nonempty}}
    letI := EffrosTop
    ∃ (Y : Type) (_ : TopologicalSpace Y) (E : Y → Y → Prop),
      PolishSpace Y ∧ Equivalence E ∧ IsAnalyticSet {p : Y × Y | E p.fst p.snd} ∧
      IsBorelReducible (fun F₁ F₂ : {F : Set U // IsClosed F} => Nonempty (F₁.val ≃ₜ F₂.val)) E

end TopologyByExample.OpenProblems.EncyclopediaAndHandbook
