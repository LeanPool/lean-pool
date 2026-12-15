/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.OpenProblems.Definitions
public import LeanPool.TopologyByExample.Spaces.SorgenfreyLine
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.Submetrizable

/-!
# Flagship Open Problems in Set-Theoretic Topology

This module formalizes 74 flagship open problems in set-theoretic topology drawn from
*Open Problems in Topology II* (`pearl-2007-open-problems-ii`, especially Chapters 10, 12, 13, 14,
15, 16, 18, 19, 20, 21, 24, 26, 27, 28, and 29) and *Open Problems in Topology*
(`van-mill-reed-1990-open-problems`, especially Chapters 3, 4, 8, 9, and 10).

The problems are organized into seven thematic sections:
1. Hrušák and Moore's *Twenty Problems in Set-Theoretic Topology* and close companions (excluding
   the solved Malykhin Problem 9 and Nyikos Problem 16, which lives in `FrontierMined.lean`, and
   honestly noting Boaz Tsaban's September 2026 preprint on the Lindelöf D-space problem).
2. Mary Ellen Rudin's surviving conjectures (Morita's conjectures, `σ`-disjoint bases,
   para-Lindelöf spaces, shrinking, and box products `□(ω+1)^ω` and `□(ω+1)^{ω₁}`; excluding the
   solved L-space conjecture and Balogh's size-`𝔠` Dowker half).
3. Linearly Lindelöf problems (Arhangel'skii–Buzyakova).
4. Small Dowker spaces (Szeptycki, Rudin, Watson, Kemoto).
5. Reflection of topological properties to `ℵ₁` (Tall, Fleissner, Hamburger, Balogh, Arhangel'skii,
   Hajnal–Juhász).
6. Scarborough–Stone, Good/Splendid/Jakovlev, and countably compact spaces (Vaughan, Juhász–Weiss,
   Nyikos).
7. Normal Moore spaces, collectionwise normality, para-Lindelöf spaces, and topology complements
   (Tall, Watson, Reed).

Every entry is stated as a pure Lean 4 `Prop` definition with explicit standing separation and
nontriviality hypotheses, zero `sorry`, and zero custom axioms.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function
open TopologyByExample.CardinalCharacteristics TopologyByExample.SetTheory
open TopologyByExample.SelectionPrinciples TopologyByExample.OpenProblems
open scoped Cardinal

namespace TopologyByExample.OpenProblems.SetTheoreticFlagship

/-! ### 1. Hrušák and Moore's Twenty Problems and Companions -/

/-- Efimov's problem [pearl-2007-open-problems-ii, Ch. 10, Problem 1, p. 111; Ch. 18, p. 171]:
does every infinite compact Hausdorff space contain either a nontrivial convergent sequence or an
embedded copy of `βℕ` (equivalently, does ZFC rule out Efimov spaces)? -/
def EfimovProblem : Prop :=
  ∀ (X : Type) [TopologicalSpace X], Infinite X → CompactSpace X → T2Space X →
    HasNontrivialConvergentSequence X ∨ ContainsBetaNat X

/-- Arhangel'skii–Franklin sequential order problem [pearl-2007-open-problems-ii, Ch. 10,
Problem 2, p. 111; Ch. 12, p. 125]: is there a finite upper bound on the sequential order of
compact Hausdorff sequential spaces? -/
def ArhangelskiiFranklinSequentialOrder : Prop :=
  ∃ n : ℕ, ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X → SequentialSpace X →
    HasFiniteSequentialOrderLe X n

/-- Compact sequential spaces of order exceeding two [pearl-2007-open-problems-ii, Ch. 12,
Question 1, p. 125]: does there exist in ZFC a compact Hausdorff sequential space whose sequential
order is strictly greater than 2? -/
def CompactSequentialOrderGtTwo : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    CompactSpace X ∧ T2Space X ∧ SequentialSpace X ∧ ¬ HasFiniteSequentialOrderLe X 2

/-- Fremlin's problem on perfectly normal compacta [pearl-2007-open-problems-ii, Ch. 10,
Problem 3, p. 111; Ch. 16, Question 1, p. 151]: does every perfectly normal compact Hausdorff
space admit a continuous at-most-2-to-1 map onto a metrizable space? (Consistent with ZFC is open;
refuted by a Souslin line.) -/
def FremlinPerfectlyNormalCompacta : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X → PerfectlyNormalSpace X →
    ∃ (M : Type) (_ : TopologicalSpace M), MetrizableSpace M ∧
      ∃ f : X → M, Continuous f ∧ ∀ y : M, #(f ⁻¹' {y}) ≤ 2

/-- Gruenhage's basis problem for uncountable first-countable spaces [pearl-2007-open-problems-ii,
Ch. 10, Problem 4, p. 111; Ch. 16, Question 2, p. 151]: does every uncountable regular `T₁`
first-countable space contain an uncountable discrete subspace or an uncountable subspace
homeomorphic to a subspace of `ℝ` or the Sorgenfrey line? (Consistency with ZFC is open.) -/
def GruenhageFirstCountableBasis : Prop :=
  ∀ (X : Type) [TopologicalSpace X], ¬ Countable X → RegularSpace X → T1Space X →
    FirstCountableTopology X →
    (∃ D : Set X, ¬ D.Countable ∧ IsDiscrete D) ∨
    (∃ (S : Set X) (T : Set ℝ), ¬ S.Countable ∧ Nonempty (S ≃ₜ T)) ∨
    (∃ (S : Set X) (T : Set TopologyByExample.SorgenfreyLine),
      ¬ S.Countable ∧ Nonempty (S ≃ₜ T))

/-- van Douwen's cellularity problem [pearl-2007-open-problems-ii, Ch. 10, Problem 5, p. 111;
Ch. 21, Problem 2, p. 191]: does every compact homogeneous Hausdorff space have cellularity at
most `𝔠`? -/
def VanDouwenHomogeneousCellularity : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X → IsHomogeneousSpace X →
    topCellularity X ≤ Cardinal.continuum.{0}

/-- W. Rudin's problem on compact homogeneous spaces [pearl-2007-open-problems-ii, Ch. 10,
Problem 6, p. 112; Ch. 21, Problem 1, p. 190]: does every infinite compact homogeneous Hausdorff
space contain a nontrivial convergent sequence? -/
def WalterRudinHomogeneousConvergentSequence : Prop :=
  ∀ (X : Type) [TopologicalSpace X], Infinite X → CompactSpace X → T2Space X →
    IsHomogeneousSpace X → HasNontrivialConvergentSequence X

/-- Arhangel'skii's problem on homogeneous compacta of countable tightness
[pearl-2007-open-problems-ii, Ch. 21, Problem 3, p. 191]: is every homogeneous compact Hausdorff
space of countable tightness first countable? -/
def ArhangelskiiHomogeneousCtFirstCountable : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X → IsHomogeneousSpace X →
    CountablyTightSpace X → FirstCountableTopology X

/-- Howes–Miščenko linearly Lindelöf normal problem [pearl-2007-open-problems-ii, Ch. 10,
Problem 7, p. 112; Ch. 26, Question 1, p. 225; van-mill-reed-1990-open-problems, Ch. 10,
Conjecture 13, p. 190]: is every normal `T₁` linearly Lindelöf space Lindelöf? -/
def HowesMiscenkoLinearlyLindelofNormal : Prop :=
  ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X → LinearlyLindelofSpace X →
    LindelofSpace X

/-- M. E. Rudin's small Dowker space problem [pearl-2007-open-problems-ii, Ch. 10, Problem 8,
p. 112; Ch. 27, Problem 1, p. 234; van-mill-reed-1990-open-problems, Ch. 10, Conjecture 4, p. 187]:
does there exist in ZFC a Dowker space of cardinality `ℵ₁` (equivalently, a normal `T₁` space of
cardinality `ℵ₁` whose product with the unit interval is not normal)? -/
def MeRudinDowkerSizeAlephOne : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ #X = Cardinal.aleph 1

/-- Arhangel'skii's extremally disconnected group problem [pearl-2007-open-problems-ii, Ch. 10,
Problem 10, p. 112]: does there exist in ZFC a non-discrete extremally disconnected Hausdorff
topological group? -/
def ArhangelskiiExtremallyDisconnectedGroup : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ ExtremallyDisconnected G ∧ ¬ DiscreteTopology G

/-- Simon's problem on extremally disconnected groups of size `ℵ₁` [pearl-2007-open-problems-ii,
Ch. 10, p. 113]: does there exist (even consistently) a non-discrete extremally disconnected
Hausdorff topological group of cardinality `ℵ₁`? -/
def SimonExtremallyDisconnectedGroupAlephOne : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ ExtremallyDisconnected G ∧ ¬ DiscreteTopology G ∧
    #G = Cardinal.aleph 1

/-- Dow's problem on extremally disconnected images of `ℕ*` [pearl-2007-open-problems-ii, Ch. 10,
Problem 11, p. 112; Ch. 14, Question 2, p. 136]: is every extremally disconnected Hausdorff
continuous image of `ℕ*` separable? -/
def DowExtremallyDisconnectedImageBetaNat : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → ExtremallyDisconnected X →
    (∃ f : BetaNatRemainder → X, Continuous f ∧ Surjective f) → SeparableSpace X

/-- Szymański's problem on remainders of `ω` and `ω₁` [pearl-2007-open-problems-ii, Ch. 10,
Problem 12, p. 112; Ch. 24, Problem 1, p. 207]: can `ω*` and `ω₁*` be homeomorphic? (Refuted by
CH; consistency with ZFC is open.) -/
def SzymanskiOmegaStarHomeomorphicOmega1Star : Prop :=
  Nonempty (BetaNatRemainder ≃ₜ BetaDiscreteRemainder TopologyByExample.OmegaOne)

/-- Scarborough–Stone problem [pearl-2007-open-problems-ii, Ch. 10, Problem 13, p. 112; Ch. 29,
Problems 1.1–1.2, p. 249]: is every product of sequentially compact Tychonoff spaces countably
compact? -/
def ScarboroughStoneProblem : Prop :=
  ∀ (ι : Type) (X : ι → Type) [∀ i, TopologicalSpace (X i)],
    (∀ i, T2Space (X i) ∧ CompletelyRegularSpace (X i) ∧ SeqCompactSpace (X i)) →
    CountablyCompactSpace (∀ i, X i)

/-- van Douwen's Lindelöf D-space problem [pearl-2007-open-problems-ii, Ch. 10, Problem 14,
p. 112; Ch. 13, Question 1, p. 130]: is every regular `T₁` Lindelöf space a D-space? (Note:
Boaz Tsaban released a September 2026 preprint claiming a resolution of the Lindelöf D-space
problem; community verification is ongoing and stronger D-space variants remain active.) -/
def VanDouwenLindelofDSpace : Prop :=
  ∀ (X : Type) [TopologicalSpace X], RegularSpace X → T1Space X → LindelofSpace X → IsDSpace X

/-- Paracompact D-space problem [pearl-2007-open-problems-ii, Ch. 13, Question 2, p. 130]: is
every paracompact Hausdorff space a D-space? (See note on Tsaban's September 2026 preprint for
the Lindelöf case.) -/
def GruenhageParacompactDSpace : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → ParacompactSpace X → IsDSpace X

/-- Subparacompact D-space problem [pearl-2007-open-problems-ii, Ch. 13, Question 3, p. 130]: is
every regular `T₁` subparacompact space a D-space? -/
def GruenhageSubparacompactDSpace : Prop :=
  ∀ (X : Type) [TopologicalSpace X], RegularSpace X → T1Space X → IsSubparacompact X → IsDSpace X

/-- Ceder's `M₃ = M₁` problem [pearl-2007-open-problems-ii, Ch. 10, Problem 15, p. 112; Ch. 15,
Problem 1, p. 144; van-mill-reed-1990-open-problems, Ch. 10, Conjecture 6, p. 187]: is every
stratifiable (`M₃`) space an `M₁`-space? -/
def CederStratifiableM1Problem : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsStratifiableSpace X → IsM1Space X

/-- Hušek's small diagonal problem [pearl-2007-open-problems-ii, Ch. 10, Problem 17, p. 112]: is
every compact Hausdorff space with a small diagonal metrizable? -/
def HusekSmallDiagonalMetrizable : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X → HasSmallDiagonal X →
    MetrizableSpace X

/-- van Mill–Wattel weak selection problem [pearl-2007-open-problems-ii, Ch. 10, Problem 18,
p. 112]: is every Hausdorff space admitting a continuous weak selection weakly orderable? -/
def VanMillWattelWeakSelection : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → HasWeakSelection X → IsWeaklyOrderable X

/-- Erdős–Shelah completely separable MAD family problem [pearl-2007-open-problems-ii, Ch. 10,
Problem 19, p. 112; Ch. 19, Problem 1, p. 179]: does there exist in ZFC a completely separable
MAD family on `ℕ`? -/
def ErdosShelahCompletelySeparableMad : Prop :=
  ∃ 𝒜 : Set (Set ℕ), IsCompletelySeparableMAD 𝒜

/-- Roitman's problem comparing `𝔡` and `𝔞` [pearl-2007-open-problems-ii, Ch. 19, Problem 12,
p. 183]: does `𝔡 = ℵ₁` imply `𝔞 = ℵ₁`? -/
def RoitmanDEqAleph1ImpliesAEqAleph1 : Prop :=
  CardinalCharacteristics.dominatingNumber = Cardinal.aleph 1 →
    CardinalCharacteristics.almostDisjointNumber = Cardinal.aleph 1

/-- Michael's Lindelöf product problem [pearl-2007-open-problems-ii, Ch. 10, Problem 20, p. 112;
van-mill-reed-1990-open-problems, Ch. 10, Conjecture 14, p. 190]: does there exist in ZFC a
regular `T₁` Lindelöf space whose product with the irrationals (`ℕ → ℕ`) is not Lindelöf? -/
def MichaelLindelofProductProblem : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    RegularSpace X ∧ T1Space X ∧ LindelofSpace X ∧ ¬ LindelofSpace (X × (ℕ → ℕ))

/-! ### 2. Mary Ellen Rudin's Surviving Conjectures (OPIT I, Ch. 10) -/

/-- Morita's conjecture M(a) [van-mill-reed-1990-open-problems, Ch. 10, M(a), p. 189]: is a normal
`T₁` space `X` discrete whenever `X × Y` is normal for every normal `T₁` space `Y`? -/
def MoritaConjectureA : Prop :=
  ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X →
    (∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y → NormalSpace (X × Y)) →
    DiscreteTopology X

/-- Morita's conjecture M(b) [van-mill-reed-1990-open-problems, Ch. 10, M(b), p. 189]: is a normal
`T₁` space `X` metrizable whenever `X × Y` is normal for every normal `T₁` space `Y` whose product
with every metrizable space is normal? -/
def MoritaConjectureB : Prop :=
  ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X →
    (∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      (∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M)) →
      NormalSpace (X × Y)) →
    MetrizableSpace X

/-- Morita's conjecture M(c) [van-mill-reed-1990-open-problems, Ch. 10, M(c), p. 189]: is a normal
`T₁` space `X` metrizable and `σ`-locally compact whenever `X × Y` is normal for every normal `T₁`
countably paracompact space `Y`? -/
def MoritaConjectureC : Prop :=
  ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X →
    (∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      CountablyParacompactSpace Y → NormalSpace (X × Y)) →
    MetrizableSpace X ∧
      ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ LocallyCompactSpace (F n)) ∧ ⋃ n, F n = univ

/-- M. E. Rudin's Conjecture 5 on `σ`-disjoint bases [van-mill-reed-1990-open-problems, Ch. 10,
Conjecture 5, p. 187; pearl-2007-open-problems-ii, Ch. 27, Problem 14, p. 236]: is every normal
`T₁` space with a `σ`-disjoint base paracompact? -/
def RudinSigmaDisjointBaseParacompact : Prop :=
  ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X → HasSigmaDisjointBase X →
    ParacompactSpace X

/-- M. E. Rudin's Conjecture 8 on para-Lindelöf spaces [van-mill-reed-1990-open-problems, Ch. 10,
Conjecture 8, p. 188; Ch. 4, Problem 41, p. 53]: is every collectionwise normal, para-Lindelöf `T₁`
space paracompact (equivalently, does every normal non-paracompact para-Lindelöf `T₁` space fail
to be collectionwise normal)? -/
def RudinNormalNonparacompactParalindelofNotCwn : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T1Space X → NormalSpace X → IsParaLindelof X →
    IsCollectionwiseNormal X → ParacompactSpace X

/-- M. E. Rudin's Problem (A) on shrinking in compact products [van-mill-reed-1990-open-problems,
Ch. 10, (A), p. 189]: if `X` is a shrinking `T₁` space, `Y` is compact Hausdorff, and `X × Y` is
normal, must every open cover of `X × Y` admit a closed shrinking? -/
def RudinShrinkingCompactProduct : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T1Space X → CompactSpace Y → T2Space Y → NormalSpace (X × Y) →
    (∀ (ι : Type) (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
      ∃ F : ι → Set X, (∀ i, IsClosed (F i) ∧ F i ⊆ U i) ∧ ⋃ i, F i = univ) →
    ∀ (ι : Type) (U : ι → Set (X × Y)), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
      ∃ F : ι → Set (X × Y), (∀ i, IsClosed (F i) ∧ F i ⊆ U i) ∧ ⋃ i, F i = univ

/-- M. E. Rudin's Problem (B) on shrinking under perfect preimages
[van-mill-reed-1990-open-problems, Ch. 10, (B), p. 190]: if `Y` is a normal `T₁` space admitting a
perfect map onto a shrinking `T₁` space `X`, must `Y` also be a shrinking space? -/
def RudinShrinkingPerfectPreimage : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    T1Space X → NormalSpace Y → T1Space Y →
    (∀ (ι : Type) (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
      ∃ F : ι → Set X, (∀ i, IsClosed (F i) ∧ F i ⊆ U i) ∧ ⋃ i, F i = univ) →
    (∃ f : Y → X, Continuous f ∧ Surjective f ∧
      (∀ C : Set Y, IsClosed C → IsClosed (f '' C)) ∧ ∀ x : X, IsCompact (f ⁻¹' {x})) →
    ∀ (ι : Type) (U : ι → Set Y), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
      ∃ F : ι → Set Y, (∀ i, IsClosed (F i) ∧ F i ⊆ U i) ∧ ⋃ i, F i = univ

/-- M. E. Rudin's Problem (C) on collectionwise normal perfect images
[van-mill-reed-1990-open-problems, Ch. 10, (C), p. 190]: if `X` is a normal `T₁` space admitting a
perfect map onto a collectionwise normal `T₁` space `Y`, must `X` be collectionwise normal? -/
def RudinCwnPerfectPreimage : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    NormalSpace X → T1Space X → T1Space Y → IsCollectionwiseNormal Y →
    (∃ f : X → Y, Continuous f ∧ Surjective f ∧
      (∀ C : Set X, IsClosed C → IsClosed (f '' C)) ∧ ∀ y : Y, IsCompact (f ⁻¹' {y})) →
    IsCollectionwiseNormal X

/-- M. E. Rudin's Conjecture 17 on the box product `□(ω+1)^ω` [van-mill-reed-1990-open-problems,
Ch. 10, Conjecture 17, p. 191]: is the countable box product of copies of `ω + 1` paracompact
(and hence normal) in ZFC? -/
def BoxOmegaPlusOneOmegaParacompact : Prop :=
  @ParacompactSpace (ℕ → OnePoint ℕ)
    (generateFrom {S : Set (ℕ → OnePoint ℕ) |
      ∃ U : ℕ → Set (OnePoint ℕ), (∀ n, IsOpen (U n)) ∧ S = Set.pi univ U})

/-- M. E. Rudin's Conjecture 16 on the box product `□(ω+1)^{ω₁}` [van-mill-reed-1990-open-problems,
Ch. 10, Conjecture 16, p. 191]: is the box product of `ω₁` many copies of `ω + 1` normal in
ZFC? -/
def BoxOmegaPlusOneOmegaOneNormal : Prop :=
  @NormalSpace (TopologyByExample.OmegaOne → OnePoint ℕ)
    (generateFrom {S : Set (TopologyByExample.OmegaOne → OnePoint ℕ) |
      ∃ U : TopologyByExample.OmegaOne → Set (OnePoint ℕ),
        (∀ α, IsOpen (U α)) ∧ S = Set.pi univ U})

/-! ### 3. Linearly Lindelöf Problems (OPIT II, Ch. 26) -/

/-- Arhangel'skii–Buzyakova problem on locally compact linearly Lindelöf spaces
[pearl-2007-open-problems-ii, Ch. 26, p. 226]: is every locally compact Hausdorff linearly
Lindelöf space Lindelöf? -/
def ArhangelskiiBuzyakovaLocallyCompactLinearlyLindelof : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → LocallyCompactSpace X →
    LinearlyLindelofSpace X → LindelofSpace X

/-- Linearly Lindelöf co-diagonal of a compactum [pearl-2007-open-problems-ii, Ch. 26,
Question 9, p. 229]: if `X` is a compact Hausdorff space whose off-diagonal `(X × X) \ Δ` is
linearly Lindelöf, must `X` be metrizable? -/
def LinearlyLindelofCodiagonalCompactum : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X →
    LinearlyLindelofSpace {p : X × X // p.1 ≠ p.2} → MetrizableSpace X

/-- Realcompact linearly Lindelöf non-Lindelöf space in ZFC [pearl-2007-open-problems-ii,
Ch. 26, Question 10, p. 229]: does there exist in ZFC a realcompact Tychonoff linearly Lindelöf
space that is not Lindelöf? -/
def RealcompactLinearlyLindelofZfc : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    T2Space X ∧ CompletelyRegularSpace X ∧ RealcompactSpace X ∧
    LinearlyLindelofSpace X ∧ ¬ LindelofSpace X

/-- Pseudocompact first-countable linearly Lindelöf noncompact space [pearl-2007-open-problems-ii,
Ch. 26, Question 13, p. 230]: does there exist in ZFC a pseudocompact, first-countable Tychonoff
linearly Lindelöf space that is not compact? -/
def PseudocompactFirstCountableLinearlyLindelof : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    T2Space X ∧ CompletelyRegularSpace X ∧ PseudocompactSpace X ∧
    FirstCountableTopology X ∧ LinearlyLindelofSpace X ∧ ¬ CompactSpace X

/-- Product of two Lindelöf spaces that is linearly Lindelöf yet not Lindelöf
[pearl-2007-open-problems-ii, Ch. 26, Question 17, p. 230]: do there exist two regular `T₁`
Lindelöf spaces whose product is linearly Lindelöf yet fails to be Lindelöf? -/
def LinearlyLindelofProductOfLindelof : Prop :=
  ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
    RegularSpace X ∧ T1Space X ∧ LindelofSpace X ∧
    RegularSpace Y ∧ T1Space Y ∧ LindelofSpace Y ∧
    LinearlyLindelofSpace (X × Y) ∧ ¬ LindelofSpace (X × Y)

/-! ### 4. Small Dowker Spaces (OPIT II, Ch. 27; OPIT I, Ch. 4) -/

/-- First-countable Dowker space in ZFC [pearl-2007-open-problems-ii, Ch. 27, Problem 2, p. 234;
van-mill-reed-1990-open-problems, Ch. 4, Problem 49, p. 55]: does there exist in ZFC a
first-countable Dowker space? -/
def FirstCountableDowkerSpaceZfc : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ FirstCountableTopology X

/-- Separable Dowker space in ZFC [pearl-2007-open-problems-ii, Ch. 27, Problem 3, p. 234;
van-mill-reed-1990-open-problems, Ch. 4, Problem 50, p. 55]: does there exist in ZFC a separable
Dowker space? -/
def SeparableDowkerSpaceZfc : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ SeparableSpace X

/-- Locally compact Dowker space in ZFC [pearl-2007-open-problems-ii, Ch. 27, Problem 4,
p. 234]: does there exist in ZFC a locally compact Dowker space? -/
def LocallyCompactDowkerSpaceZfc : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ LocallyCompactSpace X

/-- Submetrizable Dowker space [pearl-2007-open-problems-ii, Ch. 27, Problem 6, p. 235]: does
there exist in ZFC a submetrizable Dowker space? -/
def SubmetrizableDowkerSpace : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ SubmetrizableSpace X

/-- `MA + ¬CH` versus Dowker spaces of size `ℵ₁` [pearl-2007-open-problems-ii, Ch. 27,
Problem 10, p. 235]: does Martin's Axiom together with the negation of CH imply that no Dowker
space has cardinality `ℵ₁`? -/
def MaNotChNoAlephOneDowker : Prop :=
  MartinsAxiom ∧ Cardinal.continuum.{0} ≠ Cardinal.aleph 1 →
    ∀ (X : Type) [TopologicalSpace X], IsDowkerSpace X → #X ≠ Cardinal.aleph 1

/-- Dowker space of cardinality at most `𝔭` [pearl-2007-open-problems-ii, Ch. 27, Problem 12,
p. 236]: does there exist in ZFC a Dowker space of cardinality at most `𝔭`? -/
def DowkerSpaceCardAtMostP : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    IsDowkerSpace X ∧ #X ≤ CardinalCharacteristics.pseudoIntersectionNumber

/-- CH and locally compact Dowker spaces [pearl-2007-open-problems-ii, Ch. 27, Problem 13,
p. 236]: does the Continuum Hypothesis imply the existence of a locally compact Dowker space? -/
def ChImpliesLocallyCompactDowker : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph 1 →
    ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ LocallyCompactSpace X

/-- Para-Lindelöf Dowker space [pearl-2007-open-problems-ii, Ch. 27, Problem 16, p. 237;
van-mill-reed-1990-open-problems, Ch. 4, Problem 40, p. 53]: does there exist a para-Lindelöf
Dowker space? -/
def ParalindelofDowkerSpace : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ IsParaLindelof X

/-- Hereditarily normal Dowker space in ZFC [van-mill-reed-1990-open-problems, Ch. 4, Problem 45,
p. 54]: does there exist in ZFC a completely (hereditarily) normal Dowker space? -/
def HereditarilyNormalDowkerSpaceZfc : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), IsDowkerSpace X ∧ CompletelyNormalSpace X

/-- Kemoto's problem on Dowker subspaces of `ω₁^ω` [pearl-2007-open-problems-ii, Ch. 27,
Problem 17, p. 237]: does the countable product `ω₁^ω` contain a Dowker subspace? -/
def DowkerSubspaceOmegaOneOmega : Prop :=
  ∃ S : Set (ℕ → TopologyByExample.OmegaOne), IsDowkerSpace S

/-! ### 5. Reflection of Topological Properties to `ℵ₁` (OPIT II, Ch. 28) -/

/-- Fleissner's reflection problem for `ℵ₁`-collectionwise Hausdorff first-countable spaces
[pearl-2007-open-problems-ii, Ch. 28, Problem 1, p. 241; van-mill-reed-1990-open-problems, Ch. 3,
Question C1, p. 25; Ch. 4, Problem 7, p. 41]: is every first-countable Hausdorff
`ℵ₁`-collectionwise Hausdorff space collectionwise Hausdorff? (Consistency with large cardinals
versus ZFC counterexample is open.) -/
def FleissnerAlephOneCwhReflection : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → FirstCountableTopology X →
    (∀ D : Set X, IsClosed D → IsDiscrete D → #D ≤ Cardinal.aleph 1 →
      ∃ U : D → Set X, (∀ x : D, IsOpen (U x) ∧ x.val ∈ U x) ∧
        Pairwise (fun x y => Disjoint (U x) (U y))) →
    IsCollectionwiseHausdorff X

/-- Hamburger's metrizability reflection problem [pearl-2007-open-problems-ii, Ch. 28,
Problem 2, p. 241; van-mill-reed-1990-open-problems, Ch. 3, Question F1, p. 28]: if every subspace
of cardinality at most `ℵ₁` of a first-countable Hausdorff space `X` is metrizable, must `X` be
metrizable? (Consistency with large cardinals is open.) -/
def HamburgerMetrizabilityReflection : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → FirstCountableTopology X →
    (∀ S : Set X, #S ≤ Cardinal.aleph 1 → MetrizableSpace S) → MetrizableSpace X

/-- Balogh–Tall reflection of point-countable bases [pearl-2007-open-problems-ii, Ch. 28,
Problem 5, p. 244; van-mill-reed-1990-open-problems, Ch. 9, p. 174]: if every subspace of
cardinality at most `ℵ₁` of a first-countable regular `T₁` space `X` has a point-countable base,
must `X` have a point-countable base? (Consistency with ZFC is open.) -/
def BaloghPointCountableBaseReflection : Prop :=
  ∀ (X : Type) [TopologicalSpace X], RegularSpace X → T1Space X → FirstCountableTopology X →
    (∀ S : Set X, #S ≤ Cardinal.aleph 1 → HasPointCountableBase S) → HasPointCountableBase X

/-- Arhangel'skii's problem on Lindelöf `T₂` spaces with `G_δ`-points
[pearl-2007-open-problems-ii, Ch. 28, Problem 6, p. 244]: does every Lindelöf Hausdorff space in
which every singleton is a `G_δ`-set have cardinality at most `𝔠`? (Refuted consistently by
Shelah/Gorelic; consistency with ZFC is open.) -/
def ArhangelskiiLindelofGdeltaPointsCard : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → LindelofSpace X →
    (∀ x : X, IsGδ ({x} : Set X)) → #X ≤ Cardinal.continuum.{0}

/-- Arhangel'skii's problem on Lindelöf first-countable `T₁` spaces [pearl-2007-open-problems-ii,
Ch. 28, Problem 8, p. 245]: does every Lindelöf first-countable `T₁` space have cardinality at
most `𝔠`? -/
def ArhangelskiiLindelofFirstCountableT1Card : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T1Space X → LindelofSpace X → FirstCountableTopology X →
    #X ≤ Cardinal.continuum.{0}

/-- Hajnal–Juhász problem on Lindelöf subspaces of size `ℵ₁` [pearl-2007-open-problems-ii,
Ch. 28, Problem 9, p. 245]: does every uncountable regular `T₁` Lindelöf space contain a Lindelöf
subspace of cardinality `ℵ₁`? -/
def HajnalJuhaszLindelofSubspaceAlephOne : Prop :=
  ∀ (X : Type) [TopologicalSpace X], RegularSpace X → T1Space X → LindelofSpace X →
    ¬ Countable X → ∃ S : Set X, #S = Cardinal.aleph 1 ∧ LindelofSpace S

/-! ### 6. Scarborough–Stone, Good/Splendid/Jakovlev, and Countably Compact Spaces -/

/-- Scarborough–Stone problem for topological groups [pearl-2007-open-problems-ii, Ch. 29,
Problem 6.1, p. 255]: is every product of sequentially compact Hausdorff topological groups
countably compact? -/
def ScarboroughStoneTopologicalGroups : Prop :=
  ∀ (ι : Type) (G : ι → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)],
    (∀ i, IsTopologicalGroup (G i) ∧ T2Space (G i) ∧ SeqCompactSpace (G i)) →
    CountablyCompactSpace (∀ i, G i)

/-- Good spaces of cardinality `𝔠` [pearl-2007-open-problems-ii, Ch. 20, Problem 1, p. 185]: does
there exist in ZFC a good space (countably compact, locally countable, regular `T₁`) of
cardinality `𝔠`? -/
def GoodSpaceContinuumSize : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    RegularSpace X ∧ T1Space X ∧ CountablyCompactSpace X ∧
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧
    #X = Cardinal.continuum.{0}

/-- Good non-splendid space in ZFC [pearl-2007-open-problems-ii, Ch. 20, Problem 3, p. 186]: does
there exist in ZFC a good space (countably compact, locally countable, regular `T₁`) that is not
splendid (i.e., contains a countable subset with uncountable closure)? -/
def GoodNotSplendidSpaceZfc : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    RegularSpace X ∧ T1Space X ∧ CountablyCompactSpace X ∧
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧
    ∃ C : Set X, C.Countable ∧ ¬ (closure C).Countable

/-- Jakovlev space of size `𝔠` in ZFC [pearl-2007-open-problems-ii, Ch. 20, Problem 5, p. 188]:
does there exist in ZFC a Jakovlev space of cardinality `𝔠` (a regular `T₁` space partitioned
into `⋃ n, L n` where each `x ∈ L n` has a countable neighborhood in `⋃ k ≤ n, L k` and every
infinite subset of `L n` has a limit point)? -/
def JakovlevSpaceContinuumZfc : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    RegularSpace X ∧ T1Space X ∧ #X = Cardinal.continuum.{0} ∧
    ∃ L : ℕ → Set X, Pairwise (fun m n => Disjoint (L m) (L n)) ∧
      (⋃ n, L n = univ) ∧
      (∀ n, ∀ x ∈ L n, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable ∧ U ⊆ ⋃ k ≤ n, L k) ∧
      (∀ n, ∀ S : Set X, S ⊆ L n → S.Infinite → ∃ x : X, AccPt x (𝓟 S))

/-- Nyikos's Problem 4 on CH and Ostaszewski spaces [van-mill-reed-1990-open-problems, Ch. 8,
Problem 4, p. 130]: does the Continuum Hypothesis alone imply the existence of an Ostaszewski
space (a locally compact, locally countable, countably compact, noncompact Hausdorff space in
which every open set is countable or co-countable)? -/
def NyikosChOstaszewskiSpace : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph 1 →
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ LocallyCompactSpace X ∧ CountablyCompactSpace X ∧ ¬ CompactSpace X ∧
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧
      (∀ U : Set X, IsOpen U → U.Countable ∨ Uᶜ.Countable)

/-- Nyikos's Problem 5 on CH and perfectly normal countably compact spaces
[van-mill-reed-1990-open-problems, Ch. 8, Problem 5, p. 130]: is CH consistent with every
perfectly normal, countably compact Hausdorff space being compact? -/
def NyikosChPerfectlyNormalCountablyCompact : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph 1 ∧
    ∀ (X : Type) [TopologicalSpace X], T2Space X → PerfectlyNormalSpace X →
      CountablyCompactSpace X → CompactSpace X

/-- Nyikos's Problem 8 on `𝔟 = 𝔡` and separable first-countable countably compact spaces
[van-mill-reed-1990-open-problems, Ch. 8, Problem 8, p. 144]: does `𝔟 = 𝔡` imply the existence of
a separable, first-countable, countably compact, noncompact regular `T₁` space? -/
def NyikosBEqDSeparableFcCcNoncompact : Prop :=
  CardinalCharacteristics.boundingNumber = CardinalCharacteristics.dominatingNumber →
    ∃ (X : Type) (_ : TopologicalSpace X),
      RegularSpace X ∧ T1Space X ∧ SeparableSpace X ∧ FirstCountableTopology X ∧
      CountablyCompactSpace X ∧ ¬ CompactSpace X

/-! ### 7. Normal Moore Spaces, Collectionwise Normality, Para-Lindelöf, and Complements -/

/-- Normal Moore Space Conjecture with `𝔠 = ℵ₂` [van-mill-reed-1990-open-problems, Ch. 3,
Question A1, p. 23; Ch. 4, Problem 11, p. 43; pearl-2007-open-problems-ii, Ch. 28, Problem 3,
p. 241]: is `𝔠 = ℵ₂` consistent with every normal Moore space being metrizable? -/
def TallNmscContinuumAlephTwo : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph 2 ∧
    ∀ (X : Type) [TopologicalSpace X], IsMooreSpace X → NormalSpace X → MetrizableSpace X

/-- Metacompact reduction for normal non-metrizable Moore spaces [van-mill-reed-1990-open-problems,
Ch. 3, Question A3, p. 23; Ch. 4, Problem 12, p. 43]: does the existence of a normal
non-metrizable Moore space imply the existence of a metacompact normal non-metrizable Moore
space? -/
def TallNormalMooreMetacompactReduction : Prop :=
  (∃ (X : Type) (_ : TopologicalSpace X),
    IsMooreSpace X ∧ NormalSpace X ∧ ¬ MetrizableSpace X) →
  (∃ (Y : Type) (_ : TopologicalSpace Y),
    IsMooreSpace Y ∧ NormalSpace Y ∧ MetacompactSpace Y ∧ ¬ MetrizableSpace Y)

/-- Screenable normal non-collectionwise-normal space in ZFC [van-mill-reed-1990-open-problems,
Ch. 3, Question E1, p. 28]: does there exist in ZFC a screenable normal `T₁` space that is not
collectionwise normal? -/
def TallScreenableNormalNonCwn : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    NormalSpace X ∧ T1Space X ∧ IsScreenable X ∧ ¬ IsCollectionwiseNormal X

/-- Watson's Problem 39 on para-Lindelöf regular spaces [van-mill-reed-1990-open-problems,
Ch. 4, Problem 39, p. 52]: is every para-Lindelöf regular `T₁` space countably paracompact? -/
def WatsonParalindelofRegularCountablyParacompact : Prop :=
  ∀ (X : Type) [TopologicalSpace X], RegularSpace X → T1Space X → IsParaLindelof X →
    CountablyParacompactSpace X

/-- Watson's Problem 17 on locally compact normal metacompact spaces
[van-mill-reed-1990-open-problems, Ch. 4, Problem 17, p. 44; Ch. 3, Question B2, p. 25]: is every
locally compact, normal, metacompact Hausdorff space paracompact? -/
def WatsonLocallyCompactNormalMetacompactParacompact : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → LocallyCompactSpace X → NormalSpace X →
    MetacompactSpace X → ParacompactSpace X

/-- Nyikos–Tall–Watson problem on locally compact locally connected normal spaces
[van-mill-reed-1990-open-problems, Ch. 3, Question B3, p. 25; Ch. 4, Problem 24, p. 47]: is every
locally compact, locally connected, normal Hausdorff space collectionwise normal? -/
def WatsonLocallyCompactLocallyConnectedNormalCwn : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → LocallyCompactSpace X →
    LocallyConnectedSpace X → NormalSpace X → IsCollectionwiseNormal X

/-- Watson's Problem 20 on perfectly normal locally compact spaces
[van-mill-reed-1990-open-problems, Ch. 4, Problem 20, p. 45]: does there exist in ZFC a perfectly
normal, locally compact Hausdorff space that is not paracompact? -/
def WatsonPerfectlyNormalLocallyCompactNonparacompact : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    T2Space X ∧ PerfectlyNormalSpace X ∧ LocallyCompactSpace X ∧ ¬ ParacompactSpace X

/-- Watson's Problem 94 on `T₁`-complements of Hausdorff topologies
[van-mill-reed-1990-open-problems, Ch. 4, Problem 94, p. 65]: does every Hausdorff topology `t` on
a set `X` admit a `T₁`-complement `t'` (a `T₁` topology whose supremum `t ⊓ t'` is discrete and
whose intersection `t ⊔ t'` is the cofinite topology)? -/
def WatsonT1ComplementHausdorff : Prop :=
  ∀ (X : Type) (t : TopologicalSpace X), @T2Space X t →
    ∃ t' : TopologicalSpace X, @T1Space X t' ∧ @DiscreteTopology X (t ⊓ t') ∧
      ∀ U : Set X, (@IsOpen X t U ∧ @IsOpen X t' U) ↔ (U = ∅ ∨ Uᶜ.Finite)

/-- Reed's Problem 2.1 on submetrizability of normal Moore spaces
[van-mill-reed-1990-open-problems, Ch. 9, Problem 2.1, p. 166; Ch. 4, Problem 16, p. 44]: is every
normal Moore space submetrizable? -/
def ReedNormalMooreSubmetrizable : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsMooreSpace X → NormalSpace X → SubmetrizableSpace X

/-- Reed's Problem 3.1 on star-compact Moore spaces [van-mill-reed-1990-open-problems, Ch. 9,
Problem 3.1, p. 169]: is every star-compact Moore space compact? -/
def ReedStarcompactMooreCompact : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsMooreSpace X → StarCompactSpace X → CompactSpace X

/-- Reed's Problem 7.1 on locally compact locally connected pseudocompact Moore spaces
[van-mill-reed-1990-open-problems, Ch. 9, Problem 7.1, p. 174]: is every locally compact, locally
connected, pseudocompact Moore space metrizable? -/
def ReedLocallyCompactLocallyConnectedPseudocompactMoore : Prop :=
  ∀ (X : Type) [TopologicalSpace X], IsMooreSpace X → LocallyCompactSpace X →
    LocallyConnectedSpace X → PseudocompactSpace X → MetrizableSpace X

/-- Reed's problem on normal countable unions of open metrizable subspaces
[pearl-2007-open-problems-ii, Ch. 27, Problem 15, p. 237]: must every normal `T₁` space that is a
countable union of open metrizable subspaces be metrizable? -/
def ReedNormalCountableUnionOpenMetrizable : Prop :=
  ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X →
    (∃ U : ℕ → Set X, (∀ n, IsOpen (U n) ∧ MetrizableSpace (U n)) ∧ ⋃ n, U n = univ) →
    MetrizableSpace X

end TopologyByExample.OpenProblems.SetTheoreticFlagship
