/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.OpenProblems.Definitions
public import LeanPool.TopologyByExample.OpenProblems.Opit2Ch38To55
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import LeanPool.TopologyByExample.Spaces.SorgenfreyLine

/-!
# Open Problems in Topological Groups and Topological Algebra

This module formalizes 74 genuine, non-vacuous open problems in topological groups and related
topological-algebraic structures, drawn from *Open Problems in Topology* (Ch. 21, Comfort),
*Open Problems in Topology II* (Ch. 40, Comfort; Ch. 41, Dikranjan–Shakhmatov; Ch. 44, Pestov;
Ch. 66, Moscow questions), *Topological Groups and Related Structures* (Arhangel'skii–Tkachenko),
and recent problem surveys (Banakh–Choban–Guran–Protasov, Leiderman–Morris–Tkachenko,
Hrušák–Shibakov, Dikranjan–He–Peng).

All problems are curated with status hygiene through 2026: resolved problems (including
Malykhin's problem, van Douwen's countably compact group without convergent sequences, Comfort's
two-group product problem, Markov's connected group topology problem, Protasov–Comfort's
minimally almost periodic problem, Itzkowitz's FSIN problem, Wallace's semigroup problem,
Peng–Wu's Lindelöf square problem, Megrelishvili's minimal quotient theorem, Klyachko–Olshanskii–
Osin's discrete c-compact counterexample, Shakhmatov–Yañez's free-group Markov–Zariski theorem,
and Xie–Yang's resolutions of Leiderman–Morris–Tkachenko precompact problems) are excluded.
Arhangel'skii's general extremally disconnected group question is housed in
`SetTheoreticFlagship.lean` and is not duplicated here.

Every entry is stated purely definitionally as a Lean 4 `Prop` with explicit Hausdorff and
topological-group standing assumptions.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function
open TopologyByExample.CardinalCharacteristics TopologyByExample.SetTheory
open TopologyByExample.SelectionPrinciples TopologyByExample.OpenProblems
open scoped Cardinal

namespace TopologyByExample.OpenProblems.TopologicalGroups

/-! ### 1. `p`-Compactness, `p`-Sequentiality, and Countable Compactness in Groups -/

/-- Comfort's Question 1A.3: spectrum of countably compact powers of topological groups
[van-mill-reed-1990-open-problems, Ch. 21, Question 1A.3, p. 317; Type A (ZFC)].
For every infinite cardinal `α ≤ 2^𝔠`, does there exist a Hausdorff topological group `G` such
that `G^J` is countably compact whenever `#J < α`, yet `G^I` is not countably compact for
`#I = α`? -/
def ComfortCountablyCompactPowersSpectrum : Prop :=
  ∀ α : Cardinal.{0}, ℵ₀ ≤ α → α ≤ (2 : Cardinal.{0}) ^ 𝔠 →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧
      (∀ J : Type, #J < α → CountablyCompactSpace (J → G)) ∧
      ∃ I : Type, #I = α ∧ ¬ CountablyCompactSpace (I → G)

/-- Comfort's Question 1A.4: equality of the Comfort space preorder and group preorder on `ω*`
[van-mill-reed-1990-open-problems, Ch. 21, Question 1A.4, p. 318; Type A (ZFC)].
For all free ultrafilters `p, q` on `ℕ`, if every `q`-compact Hausdorff topological group is
`p`-compact, must every `q`-compact Tychonoff space be `p`-compact? -/
def ComfortSpaceOrderEqualsGroupOrder : Prop :=
  ∀ p q : BetaNatRemainder,
    (∀ (G : Type) [Group G] [TopologicalSpace G],
      IsTopologicalGroup G → T2Space G →
      (∀ s : ℕ → G, ∃ y : G, Tendsto s (q.val : Filter ℕ) (𝓝 y)) →
      ∀ s : ℕ → G, ∃ y : G, Tendsto s (p.val : Filter ℕ) (𝓝 y)) →
    ∀ (X : Type) [TopologicalSpace X], T35Space X →
      (∀ s : ℕ → X, ∃ y : X, Tendsto s (q.val : Filter ℕ) (𝓝 y)) →
      ∀ s : ℕ → X, ∃ y : X, Tendsto s (p.val : Filter ℕ) (𝓝 y)

/-- Comfort's Question 1A.5: closed embedding of `q`-compact spaces into `q`-compact groups
[van-mill-reed-1990-open-problems, Ch. 21, Question 1A.5, p. 318; Type A (ZFC)].
For every free ultrafilter `q` on `ℕ` and every `q`-compact Tychonoff space `X`, does `X` embed
as a closed subspace of some `q`-compact Hausdorff topological group? -/
def ComfortClosedEmbeddingIntoQCompactGroup : Prop :=
  ∀ (q : BetaNatRemainder) (X : Type) [TopologicalSpace X], T35Space X →
    (∀ s : ℕ → X, ∃ y : X, Tendsto s (q.val : Filter ℕ) (𝓝 y)) →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧
      (∀ s : ℕ → G, ∃ y : G, Tendsto s (q.val : Filter ℕ) (𝓝 y)) ∧
      ∃ f : X → G, IsClosedEmbedding f

/-- Comfort's Question 1A.9: equality of the `p`-sequential space and group preorders on `ω*`
[van-mill-reed-1990-open-problems, Ch. 21, Question 1A.9, p. 319; Type A (ZFC)].
For all free ultrafilters `p, q` on `ℕ`, if every `q`-sequential Hausdorff topological group is
`p`-sequential, must every `q`-sequential Tychonoff space be `p`-sequential? -/
def ComfortSequentialSpaceOrderEqualsGroupOrder : Prop :=
  ∀ p q : BetaNatRemainder,
    (∀ (G : Type) [Group G] [TopologicalSpace G],
      IsTopologicalGroup G → T2Space G →
      (∀ F : Set G, (∀ s : ℕ → G, ∀ y : G,
        (∀ n, s n ∈ F) → Tendsto s (q.val : Filter ℕ) (𝓝 y) → y ∈ F) → IsClosed F) →
      ∀ F : Set G, (∀ s : ℕ → G, ∀ y : G,
        (∀ n, s n ∈ F) → Tendsto s (p.val : Filter ℕ) (𝓝 y) → y ∈ F) → IsClosed F) →
    ∀ (X : Type) [TopologicalSpace X], T35Space X →
      (∀ F : Set X, (∀ s : ℕ → X, ∀ y : X,
        (∀ n, s n ∈ F) → Tendsto s (q.val : Filter ℕ) (𝓝 y) → y ∈ F) → IsClosed F) →
      ∀ F : Set X, (∀ s : ℕ → X, ∀ y : X,
        (∀ n, s n ∈ F) → Tendsto s (p.val : Filter ℕ) (𝓝 y) → y ∈ F) → IsClosed F

/-- Comfort's Question 1A.12: `p`-sequentiality of countably tight topological groups
[van-mill-reed-1990-open-problems, Ch. 21, Question 1A.12, p. 320; Type A (ZFC)].
Must every Hausdorff topological group of countable tightness be `p`-sequential for some free
ultrafilter `p` on `ℕ`? -/
def ComfortCountablyTightGroupIsPSequential : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → CountablyTightSpace G →
    ∃ p : BetaNatRemainder, ∀ F : Set G,
      (∀ s : ℕ → G, ∀ y : G,
        (∀ n, s n ∈ F) → Tendsto s (p.val : Filter ℕ) (𝓝 y) → y ∈ F) → IsClosed F

/-- Comfort's Question 1A.14: closed embedding preserving tightness
[van-mill-reed-1990-open-problems, Ch. 21, Question 1A.14, p. 321; Type A (ZFC)].
Can every infinite Tychonoff space `X` with infinite tightness be embedded as a closed subspace
of a Hausdorff topological group `G` having the same tightness `t(G) = t(X)`? -/
def ComfortClosedEmbeddingPreservingTightness : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T35Space X → Infinite X → ℵ₀ ≤ topTightness X →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ topTightness G = topTightness X ∧
      ∃ f : X → G, IsClosedEmbedding f

/-- Comfort's Question 1A.15: countably tight group with non-countably-tight square in ZFC
[van-mill-reed-1990-open-problems, Ch. 21, Question 1A.15, p. 321; Type A (ZFC)].
Does there exist in ZFC a Hausdorff topological group `G` of countable tightness whose square
`G × G` fails to have countable tightness? -/
def ComfortCountablyTightGroupNonCountablyTightSquare : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ CountablyTightSpace G ∧ ¬ CountablyTightSpace (G × G)

/-! ### 2. Algebraic Structure of Countably Compact and Pseudocompact Groups -/

/-- Single countably compact group with non-countably-compact square in ZFC
[van-mill-reed-1990-open-problems, Ch. 21, p. 317; pearl-2007-open-problems-ii, Ch. 41;
Type A (ZFC)]. Distinct from the two-group product problem (solved in ZFC by
Hrušák–van Mill–Ramos-García–Shelah 2021), does there exist in ZFC a single countably compact
Hausdorff topological group `G` whose square `G × G` is not countably compact? -/
def HartVanMillSingleCountablyCompactGroupNonCCSquare : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧
    CountablyCompactSpace G ∧ ¬ CountablyCompactSpace (G × G)

/-- Dikranjan–Shakhmatov Question 13: closure of class `𝒞` under binary direct products
[pearl-2007-open-problems-ii, Ch. 41, Question 13, p. 391; Type A (ZFC)].
If two abelian groups `G` and `H` each admit a Hausdorff countably compact group topology, must
their direct product `G × H` admit some Hausdorff countably compact group topology? -/
def DikranjanShakhmatovClassCClosedUnderBinaryProducts : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H],
    (∃ tG : TopologicalSpace G,
      @IsTopologicalGroup G tG _ ∧ @T2Space G tG ∧ @CountablyCompactSpace G tG) →
    (∃ tH : TopologicalSpace H,
      @IsTopologicalGroup H tH _ ∧ @T2Space H tH ∧ @CountablyCompactSpace H tH) →
    ∃ t : TopologicalSpace (G × H),
      @IsTopologicalGroup (G × H) t _ ∧ @T2Space (G × H) t ∧ @CountablyCompactSpace (G × H) t

/-- Dikranjan–Shakhmatov Question 16: embedding every abelian group as a direct factor in `𝒞`
[pearl-2007-open-problems-ii, Ch. 41, Question 16, p. 392; Type A (ZFC)].
For every abelian group `G`, does there exist an abelian group `H` such that `G × H` admits a
Hausdorff countably compact group topology? -/
def DikranjanShakhmatovAbelianComplementInClassC : Prop :=
  ∀ (G : Type) [CommGroup G],
    ∃ (H : Type) (_ : CommGroup H) (t : TopologicalSpace (G × H)),
      @IsTopologicalGroup (G × H) t _ ∧ @T2Space (G × H) t ∧ @CountablyCompactSpace (G × H) t

/-- Dikranjan–Shakhmatov Question 19: torsion abelian group in `𝒫 \ 𝒞`
[pearl-2007-open-problems-ii, Ch. 41, Question 19, p. 393; Type A (ZFC)].
Does there exist a torsion abelian group that admits a Hausdorff pseudocompact group topology
but admits no Hausdorff countably compact group topology? -/
def DikranjanShakhmatovTorsionAbelianPseudocompactNotCC : Prop :=
  ∃ (G : Type) (_ : CommGroup G),
    (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) ∧
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @PseudocompactSpace G t) ∧
    ¬ ∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t

/-- Dikranjan–Shakhmatov Question 20: torsion-free abelian group in `𝒫 \ 𝒞`
[pearl-2007-open-problems-ii, Ch. 41, Question 20, p. 393; Type A (ZFC)].
Does there exist a torsion-free abelian group that admits a Hausdorff pseudocompact group
topology but admits no Hausdorff countably compact group topology? -/
def DikranjanShakhmatovTorsionFreeAbelianPseudocompactNotCC : Prop :=
  ∃ (G : Type) (_ : CommGroup G),
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) ∧
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @PseudocompactSpace G t) ∧
    ¬ ∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t

/-- Dikranjan–Shakhmatov Question 24: countably compact topology with a convergent sequence
[pearl-2007-open-problems-ii, Ch. 41, Question 24, p. 393; Type A (ZFC)].
If an infinite group `G` admits a Hausdorff countably compact group topology, must `G` also
admit a Hausdorff countably compact group topology containing a nontrivial convergent sequence? -/
def DikranjanShakhmatovCCGroupHasTopologyWithConvSeq : Prop :=
  ∀ (G : Type) [Group G], Infinite G →
    (∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t) →
    ∃ t : TopologicalSpace G,
      @IsTopologicalGroup G t _ ∧ @T2Space G t ∧ @CountablyCompactSpace G t ∧
      @HasNontrivialConvergentSequence G t

/-- Dikranjan–Shakhmatov Question 27: dense subgroups without convergent sequences vs. compact sets
[pearl-2007-open-problems-ii, Ch. 41, Question 27, p. 394; Type A (ZFC)].
If a compact Hausdorff abelian group `K` has a proper dense countably compact subgroup without
nontrivial convergent sequences, must `K` also have a proper dense countably compact subgroup
all of whose compact subsets are finite? -/
def DikranjanShakhmatovCompactAbelianDenseNoConvSeqVsNoInfCompact : Prop :=
  ∀ (K : Type) [CommGroup K] [TopologicalSpace K],
    IsTopologicalGroup K → T2Space K → CompactSpace K →
    (∃ H : Subgroup K, (H : Set K) ≠ univ ∧ Dense (H : Set K) ∧
      CountablyCompactSpace (H : Set K) ∧ ¬ HasNontrivialConvergentSequence (H : Set K)) →
    ∃ H : Subgroup K, (H : Set K) ≠ univ ∧ Dense (H : Set K) ∧
      CountablyCompactSpace (H : Set K) ∧
      ∀ C : Set (H : Set K), IsCompact C → C.Finite

/-! ### 3. Dense Subgroups, Homogeneous Squares, and Lindelöf Groups -/

/-- Comfort's Question 2B.1 (non-abelian case): proper dense pseudocompact subgroup
[van-mill-reed-1990-open-problems, Ch. 21, Question 2B.1, p. 327;
pearl-2007-open-problems-ii, Ch. 40, Question 4.1, p. 382; Type A (ZFC)].
Does every (not necessarily abelian) pseudocompact Hausdorff topological group of uncountable
weight contain a proper dense pseudocompact subgroup? (Solved affirmatively for abelian groups
by Comfort–van Mill 2007; open in general.) -/
def ComfortNonAbelianPseudocompactProperDenseSubgroup : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → PseudocompactSpace G → ℵ₀ < topWeight G →
    ∃ H : Subgroup G, (H : Set G) ≠ univ ∧ Dense (H : Set G) ∧ PseudocompactSpace (H : Set G)

/-- Comfort's Question 2B.4: dense countably compact subgroup of a compact group
[van-mill-reed-1990-open-problems, Ch. 21, Question 2B.4, p. 328; Type A (ZFC)].
If a compact Hausdorff topological group `K` contains a dense pseudocompact subgroup `G`, must
`K` contain a dense countably compact subgroup `C` with `#C ≤ #G`? -/
def ComfortDensePseudocompactToDenseCCSubgroup : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K],
    IsTopologicalGroup K → T2Space K → CompactSpace K →
    ∀ G : Subgroup K, Dense (G : Set K) → PseudocompactSpace (G : Set K) →
    ∃ C : Subgroup K, Dense (C : Set K) ∧ CountablyCompactSpace (C : Set K) ∧
      #(C : Set K) ≤ #(G : Set K)

/-- Comfort's Question 1B.3: pseudocompact homogeneous space with non-pseudocompact square
[van-mill-reed-1990-open-problems, Ch. 21, Question 1B.3, p. 323; Type A (ZFC)].
Does there exist in ZFC a pseudocompact homogeneous Tychonoff space `X` whose square `X × X`
is not pseudocompact? -/
def ComfortPseudocompactHomogeneousNonPseudocompactSquare : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    T35Space X ∧ IsHomogeneousSpace X ∧ PseudocompactSpace X ∧ ¬ PseudocompactSpace (X × X)

/-- Comfort's Question 1B.6: countably compact spaces as retracts of homogeneous ones
[van-mill-reed-1990-open-problems, Ch. 21, Question 1B.6, p. 324; Type A (ZFC)].
Is every countably compact Tychonoff space a continuous retract of some countably compact
homogeneous Tychonoff space? -/
def ComfortCountablyCompactRetractOfHomogeneous : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T35Space X → CountablyCompactSpace X →
    ∃ (Y : Type) (_ : TopologicalSpace Y),
      T35Space Y ∧ IsHomogeneousSpace Y ∧ CountablyCompactSpace Y ∧
      ∃ (i : X → Y) (r : Y → X), Continuous i ∧ Continuous r ∧ ∀ x : X, r (i x) = x

/-- Comfort's Question 1B.1(b): closed embedding of the Sorgenfrey line in a Lindelöf group
[van-mill-reed-1990-open-problems, Ch. 21, Question 1B.1(b), p. 323; Type A (ZFC)].
Does the Sorgenfrey line embed as a closed subspace of some Lindelöf Hausdorff topological
group? -/
def ComfortSorgenfreyLineClosedInLindelofGroup : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ LindelofSpace G ∧
    ∃ f : TopologyByExample.SorgenfreyLine → G, IsClosedEmbedding f

/-- Comfort's Question 1B.2(b): Sorgenfrey line as a continuous image of a Lindelöf group
[van-mill-reed-1990-open-problems, Ch. 21, Question 1B.2(b), p. 323; Type A (ZFC)].
Is the Sorgenfrey line a continuous image of some Lindelöf Hausdorff topological group? -/
def ComfortSorgenfreyLineContinuousImageOfLindelofGroup : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ LindelofSpace G ∧
    ∃ f : G → TopologyByExample.SorgenfreyLine, Continuous f ∧ Surjective f

/-- Comfort's Question 1B.5: compact homogeneous space of cellularity above the continuum
[van-mill-reed-1990-open-problems, Ch. 21, Question 1B.5, p. 324; Type A (ZFC)].
Does there exist a compact Hausdorff homogeneous space whose cellularity is strictly greater
than the continuum `𝔠`? -/
def ComfortCompactHomogeneousCellularityAboveContinuum : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    CompactSpace X ∧ T2Space X ∧ IsHomogeneousSpace X ∧ 𝔠 < topCellularity X

/-! ### 4. Dimension Theory of Topological Groups -/

/-- Arhangel'skii's Question / Dikranjan–Shakhmatov Problem 1: `ind = dim` for cosmic groups
[pearl-2007-open-problems-ii, Ch. 41, Problem 1, p. 389; Ch. 66, Question 1.9, p. 713;
Type A (ZFC)]. For every Hausdorff topological group `G` with a countable network and every
`n : ℕ`, do `ind(G) ≤ n` and `dim(G) ≤ n` coincide? -/
def ArhangelskiiCountableNetworkGroupIndEqDim : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G →
    (∃ 𝒩 : Set (Set G), 𝒩.Countable ∧ IsNetwork 𝒩) →
    ∀ n : ℕ, SmallInductiveDimLe n G ↔ CoveringDimLe n G

/-- Dikranjan–Shakhmatov Question 4: `ind = Ind` for Lindelöf topological groups
[pearl-2007-open-problems-ii, Ch. 41, Question 4, p. 389; Type A (ZFC)].
For every Lindelöf Hausdorff topological group `G` and every `n : ℕ`, do `ind(G) ≤ n` and
`Ind(G) ≤ n` coincide? -/
def DikranjanShakhmatovLindelofGroupIndEqLargeInd : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → LindelofSpace G →
    ∀ n : ℕ, SmallInductiveDimLe n G ↔ LargeInductiveDimLe n G

/-- Dikranjan–Shakhmatov Problem 5: subgroup monotonicity of covering dimension
[pearl-2007-open-problems-ii, Ch. 41, Problem 5, p. 390; Type A (ZFC)].
For every Hausdorff topological group `G`, every subgroup `H` of `G`, and every `n : ℕ`, does
`dim(G) ≤ n` imply `dim(H) ≤ n`? -/
def DikranjanShakhmatovSubgroupDimMonotonicity : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G →
    ∀ (H : Subgroup G) (n : ℕ), CozeroCoveringDimLe n G → CozeroCoveringDimLe n (H : Set G)

/-- Dikranjan–Shakhmatov Question 6: closed embedding of metric spaces into groups of dim `≤ 2n+1`
[pearl-2007-open-problems-ii, Ch. 41, Question 6, p. 390; Type A (ZFC)].
For every separable metrizable space `X` with `dim(X) ≤ n`, does there exist a separable
metrizable Hausdorff topological group `G` with `dim(G) ≤ 2n + 1` containing `X` as a closed
subspace? -/
def DikranjanShakhmatovSeparableMetricClosedEmbedDim2nPlus1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X],
    SeparableSpace X → MetrizableSpace X → CoveringDimLe n X →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ SeparableSpace G ∧ MetrizableSpace G ∧
      CoveringDimLe (2 * n + 1) G ∧ ∃ f : X → G, IsClosedEmbedding f

/-- Arhangel'skii / Dikranjan–Shakhmatov Question 7: universal `n`-dim separable metric abelian
group [pearl-2007-open-problems-ii, Ch. 41, Question 7, p. 390; Type A (ZFC)].
For every `n : ℕ`, does there exist a separable metrizable abelian Hausdorff topological group
`G` with `dim(G) ≤ n` into which every separable metrizable abelian Hausdorff topological group
of covering dimension `≤ n` embeds as a topological subgroup? -/
def ArhangelskiiUniversalSeparableMetricAbelianGroupDimN : Prop :=
  ∀ n : ℕ, ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ SeparableSpace G ∧ MetrizableSpace G ∧
    CoveringDimLe n G ∧
    ∀ (H : Type) [CommGroup H] [TopologicalSpace H],
      IsTopologicalGroup H → T2Space H → SeparableSpace H → MetrizableSpace H →
      CoveringDimLe n H → ∃ φ : H →* G, IsEmbedding (φ : H → G)

/-- Moscow Question 1.5: completely metrizable group with `ind(G) = 0` and `dim(G) > 0`
[pearl-2007-open-problems-ii, Ch. 66, Question 1.5, p. 713; Type A (ZFC)].
Does there exist a completely metrizable Hausdorff topological group `G` having small inductive
dimension `0` yet failing to have covering dimension `0`? -/
def MoscowCompleteMetricGroupIndNeqDim : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ IsCompletelyMetrizableSpace G ∧
    SmallInductiveDimLe 0 G ∧ ¬ CoveringDimLe 0 G

/-- Moscow Question 1.7 (Mishchenko's problem): dimension-preserving embedding in complete metric
groups [pearl-2007-open-problems-ii, Ch. 66, Question 1.7, p. 713; Type A (ZFC)].
Does every completely metrizable space `X` with `dim(X) ≤ n` embed into a completely metrizable
Hausdorff topological group `G` with `dim(G) ≤ n`? -/
def MoscowMishchenkoCompleteMetricEmbedPreservingDim : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X],
    IsCompletelyMetrizableSpace X → CoveringDimLe n X →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ IsCompletelyMetrizableSpace G ∧
      CoveringDimLe n G ∧ ∃ f : X → G, IsEmbedding f

/-- Moscow Question 1.11: product dimension formula for Lindelöf topological groups
[pearl-2007-open-problems-ii, Ch. 66, Question 1.11, p. 714; Type A (ZFC)].
For all Lindelöf Hausdorff topological groups `G` and `H` and all `m, n : ℕ`, does
`dim(G) ≤ m` and `dim(H) ≤ n` imply `dim(G × H) ≤ m + n`? -/
def MoscowLindelofGroupProductDimFormula : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H],
    IsTopologicalGroup G → T2Space G → LindelofSpace G →
    IsTopologicalGroup H → T2Space H → LindelofSpace H →
    ∀ m n : ℕ, CozeroCoveringDimLe m G → CozeroCoveringDimLe n H →
      CozeroCoveringDimLe (m + n) (G × H)

/-- Moscow Question 1.15 (Pasynkov): product dimension with a pseudocompact group factor
[pearl-2007-open-problems-ii, Ch. 66, Question 1.15, p. 714; Type A (ZFC)].
For every pseudocompact Hausdorff topological group `G` and pseudocompact Tychonoff space `X`
with `dim(G) ≤ m` and `dim(X) ≤ n`, does `dim(G × X) ≤ m + n` hold? -/
def MoscowPasynkovPseudocompactGroupProductDimFormula : Prop :=
  ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X],
    IsTopologicalGroup G → T2Space G → PseudocompactSpace G →
    T35Space X → PseudocompactSpace X →
    ∀ m n : ℕ, CozeroCoveringDimLe m G → CozeroCoveringDimLe n X →
      CozeroCoveringDimLe (m + n) (G × X)

/-! ### 5. Minimal Groups, Products of Minimal Groups, and Nondiscrete `c`-Compact Groups -/

/-- Dikranjan–Shakhmatov Problem 23: convergent sequences in countably compact minimal groups
[pearl-2007-open-problems-ii, Ch. 41, Problem 23, p. 393; Type A (ZFC)].
Must every infinite countably compact minimal Hausdorff topological group contain a nontrivial
convergent sequence? (Known for abelian and nilpotent groups; open in general.) -/
def DikranjanShakhmatovCountablyCompactMinimalHasConvSeq : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    Infinite G → IsMinimalGroup G → CountablyCompactSpace G →
    HasNontrivialConvergentSequence G

/-- Dikranjan–He–Peng: minimality of the square of a countably compact minimal group
[qagt-v42n2-p75-dikranjan, 2024; Type A (ZFC)].
Must the square `G × G` of every countably compact minimal Hausdorff topological group `G` be
minimal? -/
def DikranjanHePengMinimalCountablyCompactSquareMinimal : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsMinimalGroup G → CountablyCompactSpace G → IsMinimalGroup (G × G)

/-- Dikranjan–He–Peng / Dikranjan–Uspenskij: minimality of the countable power of a countably
compact minimal abelian group [qagt-v42n2-p75-dikranjan, 2024; Type C (Independence /
Cardinal-Sensitive)]. Must the countable power `ℕ → G` of every countably compact minimal
abelian Hausdorff topological group `G` be minimal? (Sensitive to measurable cardinals.) -/
def DikranjanHePengMinimalCountablyCompactOmegaPowerMinimal : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsMinimalGroup G → CountablyCompactSpace G → IsMinimalGroup (ℕ → G)

/-- Dikranjan–He–Peng: product of two pseudocompact minimal groups
[qagt-v42n2-p75-dikranjan, 2024; Type A (ZFC)].
Must the direct product `G × H` of any two pseudocompact minimal Hausdorff topological groups
be minimal? -/
def DikranjanHePengProductOfTwoPseudocompactMinimalGroups : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H],
    IsMinimalGroup G → PseudocompactSpace G →
    IsMinimalGroup H → PseudocompactSpace H →
    IsMinimalGroup (G × H)

/-- Dikranjan–He–Peng: square of a totally minimal topological group
[qagt-v42n2-p75-dikranjan, 2024; Type A (ZFC)].
Must the square `G × G` of every totally minimal Hausdorff topological group (every continuous
surjective homomorphism onto a Hausdorff topological group is open) be totally minimal? -/
def DikranjanHePengTotallyMinimalSquareTotallyMinimal : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G →
    (∀ (Q : Type) [Group Q] [TopologicalSpace Q], IsTopologicalGroup Q → T2Space Q →
      ∀ φ : G →* Q, Continuous φ → Surjective φ → IsOpenMap φ) →
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q], IsTopologicalGroup Q → T2Space Q →
      ∀ φ : G × G →* Q, Continuous φ → Surjective φ → IsOpenMap φ

/-- Dikranjan–Shakhmatov Problem 31 (nondiscrete case): are nondiscrete `c`-compact groups
compact? [pearl-2007-open-problems-ii, Ch. 41, Problem 31, p. 395; Type A (ZFC)].
While Klyachko–Olshanskii–Osin (2012) constructed infinite discrete `c`-compact groups, it
remains open whether every nondiscrete categorically compact (`c`-compact) Hausdorff
topological group is compact. -/
def DikranjanShakhmatovNondiscreteCCompactIsCompact : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → ¬ DiscreteTopology G →
    (∀ (H : Type) [Group H] [TopologicalSpace H], IsTopologicalGroup H → T2Space H →
      ∀ S : Subgroup (G × H), IsClosed (S : Set (G × H)) →
        IsClosed (Prod.snd '' (S : Set (G × H)))) →
    CompactSpace G

/-- Dikranjan–Shakhmatov Question 32: are nondiscrete `c`-compact groups minimal?
[pearl-2007-open-problems-ii, Ch. 41, Question 32, p. 395; Type A (ZFC)].
Is every nondiscrete categorically compact (`c`-compact) Hausdorff topological group minimal? -/
def DikranjanShakhmatovNondiscreteCCompactIsMinimal : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → ¬ DiscreteTopology G →
    (∀ (H : Type) [Group H] [TopologicalSpace H], IsTopologicalGroup H → T2Space H →
      ∀ S : Subgroup (G × H), IsClosed (S : Set (G × H)) →
        IsClosed (Prod.snd '' (S : Set (G × H)))) →
    IsMinimalGroup G

/-- Dikranjan–Shakhmatov Question 35: three-space property for `c`-compactness
[pearl-2007-open-problems-ii, Ch. 41, Question 35, p. 396; Type A (ZFC)].
If a Hausdorff topological group `G` has a closed normal `c`-compact subgroup `K` whose quotient
`Q` is `c`-compact, must `G` itself be `c`-compact? -/
def DikranjanShakhmatovCCompactThreeSpaceProperty : Prop :=
  ∀ (G Q : Type) [Group G] [Group Q] [TopologicalSpace G] [TopologicalSpace Q],
    IsTopologicalGroup G → T2Space G → IsTopologicalGroup Q → T2Space Q →
    ∀ (φ : G →* Q) (K : Subgroup G),
      Continuous φ → IsOpenMap φ → Surjective φ → (K : Set G) = {g : G | φ g = 1} →
      (∀ (H : Type) [Group H] [TopologicalSpace H], IsTopologicalGroup H → T2Space H →
        ∀ S : Subgroup (K × H), IsClosed (S : Set (K × H)) →
          IsClosed (Prod.snd '' (S : Set (K × H)))) →
      (∀ (H : Type) [Group H] [TopologicalSpace H], IsTopologicalGroup H → T2Space H →
        ∀ S : Subgroup (Q × H), IsClosed (S : Set (Q × H)) →
          IsClosed (Prod.snd '' (S : Set (Q × H)))) →
      ∀ (H : Type) [Group H] [TopologicalSpace H], IsTopologicalGroup H → T2Space H →
        ∀ S : Subgroup (G × H), IsClosed (S : Set (G × H)) →
          IsClosed (Prod.snd '' (S : Set (G × H)))

/-! ### 6. Extremally Disconnected, Irresolvable, Fréchet, and Homogeneous Convergence Problems -/

/-- Extremally disconnected Boolean topological group of cardinality `ℵ₁` in ZFC
[arhangelskii-tkachenko-2008-topological-groups; Type A (ZFC)].
Distinct from the general extremally disconnected group question in `SetTheoreticFlagship.lean`,
does there exist in ZFC a nondiscrete Hausdorff extremally disconnected Boolean topological
group of cardinality `ℵ₁`? -/
def ArhangelskiiBooleanExtremallyDisconnectedSizeAlephOne : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G ∧
    (∀ g : G, g * g = 1) ∧ ExtremallyDisconnected G ∧ #G = Cardinal.aleph 1

/-- Protasov–Zelenyuk: countable extremally disconnected subgroup of an extremally disconnected
group [arhangelskii-tkachenko-2008-topological-groups; Type A (ZFC)].
Does every nondiscrete Hausdorff extremally disconnected topological group contain a countable
nondiscrete extremally disconnected subgroup? -/
def ProtasovExtremallyDisconnectedContainsCountableEDSubgroup : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → ¬ DiscreteTopology G → ExtremallyDisconnected G →
    ∃ H : Subgroup G, Countable (H : Set G) ∧ ¬ DiscreteTopology (H : Set G) ∧
      ExtremallyDisconnected (H : Set G)

/-- Zelenyuk / Protasov: ZFC nondiscrete irresolvable Boolean topological group
[arhangelskii-tkachenko-2008-topological-groups; Type A (ZFC)].
Does there exist in ZFC a nondiscrete Hausdorff Boolean topological group that is irresolvable
(has no two disjoint dense subsets)? -/
def ZelenyukIrresolvableBooleanGroupZFC : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G ∧
    (∀ g : G, g * g = 1) ∧ ¬ IsResolvableSpace G

/-- Protasov: resolvability of nondiscrete countable groups without elements of order `2`
[arhangelskii-tkachenko-2008-topological-groups; Type A (ZFC)].
Must every nondiscrete countable Hausdorff topological group having no elements of order `2` be
resolvable? -/
def ProtasovNoInvolutionCountableGroupResolvable : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → Countable G → ¬ DiscreteTopology G →
    (∀ g : G, g * g = 1 → g = 1) → IsResolvableSpace G

/-- Arhangel'skii / Nyikos / Hrušák–Shibakov: Fréchet-Urysohn group with non-Fréchet square
[arhangelskii-tkachenko-2008-topological-groups; qagt-v41n1-p29-hrusak, 2023; Type A (ZFC)].
Does there exist in ZFC a Fréchet-Urysohn Hausdorff topological group `G` whose square `G × G`
is not Fréchet-Urysohn? -/
def ArhangelskiiFrechetGroupNonFrechetSquareZFC : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ FrechetUrysohnSpace G ∧ ¬ FrechetUrysohnSpace (G × G)

/-- Nyikos / Hrušák–Shibakov: ZFC topological group of exact sequential order `2`
[qagt-v41n1-p29-hrusak, 2023; Type A (ZFC)].
Does there exist in ZFC a (not necessarily countable) sequential Hausdorff topological group of
sequential order `2` (`HasFiniteSequentialOrderLe G 2` yet not Fréchet-Urysohn)? -/
def ShibakovZfcGroupSequentialOrderTwo : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ SequentialSpace G ∧
    HasFiniteSequentialOrderLe G 2 ∧ ¬ FrechetUrysohnSpace G

/-- Arhangel'skii's cardinality conjecture for compact homogeneous spaces of countable tightness
[van-mill-reed-1990-open-problems, Ch. 21, p. 320; Type A (ZFC)].
Does every compact Hausdorff homogeneous space of countable tightness have cardinality at most
the continuum `𝔠`? -/
def ArhangelskiiCompactHomogeneousCountablyTightCardLeC : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    CompactSpace X → T2Space X → IsHomogeneousSpace X → CountablyTightSpace X →
    #X ≤ 𝔠

/-! ### 7. Separable Quotients, Universal Groups, Compact Torsion, and Determined Groups -/

/-- Uspenskij / Comfort Question 3D.1: universal topological group of weight `ℵ₁`
[van-mill-reed-1990-open-problems, Ch. 21, Question 3D.1, p. 330;
pearl-2007-open-problems-ii, Pestov Questions 31–32, p. 446; Type A (ZFC)].
Does there exist a Hausdorff topological group `G` of weight `ℵ₁` into which every Hausdorff
topological group of weight at most `ℵ₁` embeds as a topological subgroup? -/
def UspenskijUniversalTopologicalGroupWeightAlephOne : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ topWeight G = Cardinal.aleph 1 ∧
    ∀ (H : Type) [Group H] [TopologicalSpace H],
      IsTopologicalGroup H → T2Space H → topWeight H ≤ Cardinal.aleph 1 →
      ∃ φ : H →* G, IsEmbedding (φ : H → G)

/-- Comfort Question 3D.2: universal abelian topological group of weight `ℵ₁` in ZFC
[van-mill-reed-1990-open-problems, Ch. 21, Question 3D.2, p. 330; Type C (Independence /
Cardinal-Sensitive)]. Shkarin solved the weight `ℵ₀` case in ZFC and weight `ℵ₁` under CH;
does there exist in ZFC a Hausdorff abelian topological group of weight `ℵ₁` containing every
Hausdorff abelian topological group of weight at most `ℵ₁` as a topological subgroup? -/
def ArhangelskiiUniversalAbelianGroupWeightAlephOne : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ topWeight G = Cardinal.aleph 1 ∧
    ∀ (H : Type) [CommGroup H] [TopologicalSpace H],
      IsTopologicalGroup H → T2Space H → topWeight H ≤ Cardinal.aleph 1 →
      ∃ φ : H →* G, IsEmbedding (φ : H → G)

/-- Pestov Question 33 (Kechris): projectively universal Polish topological group
[pearl-2007-open-problems-ii, Pestov Question 33, p. 446; Type A (ZFC)].
Does there exist a Polish topological group `G` such that every Polish topological group is a
topological quotient (continuous open homomorphic image) of `G`? -/
def PestovProjectivelyUniversalPolishGroup : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ PolishSpace G ∧
    ∀ (H : Type) [Group H] [TopologicalSpace H],
      IsTopologicalGroup H → T2Space H → PolishSpace H →
      ∃ φ : G →* H, Continuous φ ∧ IsOpenMap φ ∧ Surjective φ

/-- Leiderman–Morris–Tkachenko: separable metrizable quotient of non-totally-disconnected locally
compact groups [leiderman-morris-2017-separable-quotient-groups; Type A (ZFC)].
Does every non-totally-disconnected locally compact Hausdorff topological group admit an
infinite separable metrizable topological quotient group? -/
def LeidermanMorrisTkachenkoSeparableQuotientLocallyCompact : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → LocallyCompactSpace G → ¬ TotallyDisconnectedSpace G →
    HasInfiniteSeparableMetrizableQuotient G

/-- Leiderman–Morris–Tkachenko: separable metrizable quotient of non-totally-disconnected
Lindelöf groups [leiderman-morris-2017-separable-quotient-groups; Type A (ZFC)].
Does every non-totally-disconnected Lindelöf Hausdorff topological group admit an infinite
separable metrizable topological quotient group? -/
def LeidermanMorrisTkachenkoSeparableQuotientLindelof : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → LindelofSpace G → ¬ TotallyDisconnectedSpace G →
    HasInfiniteSeparableMetrizableQuotient G

/-- Banakh–Choban Problem 1: every Hausdorff group as a quotient of a zero-dimensional group of
the same weight [banakh-choban-2012-topological-algebra-problems, Problem 1; Type A (ZFC)].
Is every infinite Hausdorff topological group `G` a topological quotient of a zero-dimensional
Hausdorff topological group `H` with `w(H) = w(G)`? -/
def BanakhChobanQuotientOfZeroDimSameWeight : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → Infinite G →
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H),
      IsTopologicalGroup H ∧ T2Space H ∧ ZeroDimensionalSpace H ∧ topWeight H = topWeight G ∧
      ∃ φ : H →* G, Continuous φ ∧ IsOpenMap φ ∧ Surjective φ

/-- Comfort's Question 3B.2: bounded exponent of compact torsion groups
[van-mill-reed-1990-open-problems, Ch. 21, Question 3B.2, p. 329; Type A (ZFC)].
Must every compact Hausdorff topological group in which every element has finite order have
bounded exponent? (Open even after Zelmanov's theorem that compact torsion groups are locally
finite.) -/
def ComfortCompactTorsionGroupBoundedExponent : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → CompactSpace G →
    (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) →
    ∃ N : ℕ, 0 < N ∧ ∀ g : G, g ^ N = 1

/-- Comfort's Question 3H.1 (Tkachenko): density of compact continuous images of `σ`-compact
groups [van-mill-reed-1990-open-problems, Ch. 21, Question 3H.1, p. 333; Type A (ZFC)].
If a compact Hausdorff space `X` of weight at most `𝔠` is a continuous image of a `σ`-compact
Hausdorff topological group, must `X` be separable? -/
def TkachenkoCompactImageOfSigmaCompactGroupSeparable : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X → topWeight X ≤ 𝔠 →
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ SigmaCompactSpace G ∧
      ∃ f : G → X, Continuous f ∧ Surjective f) →
    SeparableSpace X

/-- Comfort's Question 5.3: square of a determined precompact abelian group
[pearl-2007-open-problems-ii, Ch. 40, Question 5.3, p. 383; Type A (ZFC)].
If `G` is a determined precompact Hausdorff abelian topological group (meaning restriction
`G^ → D^` of continuous characters with the compact-open topology is a homeomorphism for every
dense subgroup `D ≤ G`), must `G × G` also be determined? -/
def ComfortDeterminedGroupSquareDetermined : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → IsPrecompactGroup G →
    Opit2Ch38To55.IsDeterminedAbelianGroup G →
    Opit2Ch38To55.IsDeterminedAbelianGroup (G × G)

/-! ### 8. Zariski vs. Markov Topology, Bohr Topology, and Structural Invariants -/

/-- Dikranjan–Shakhmatov Problem 37 / Moscow Question 1.3: unconditionally closed non-algebraic
subset in ZFC [pearl-2007-open-problems-ii, Ch. 41, Problem 37, p. 397; Ch. 66, Question 1.3,
p. 712; Type A (ZFC)]. Does there exist in ZFC a group `G` having an unconditionally closed
subset (closed in every Hausdorff group topology on `G`) that is not algebraic (not closed in
the Zariski topology `Z_G`)? -/
def MoscowZfcUnconditionallyClosedNonAlgebraic : Prop :=
  ∃ (G : Type) (_ : Group G) (F : Set G),
    (∀ t : TopologicalSpace G, @IsTopologicalGroup G t _ → @T2Space G t → @IsClosed G t F) ∧
    ¬ ∃ ℱ : Set (Finset (List (G ⊕ Bool))),
      F = ⋂ S ∈ ℱ, ⋃ w ∈ S,
        {x : G | w.foldl (fun (acc : G) t =>
          acc * match t with | Sum.inl c => c | Sum.inr true => x | Sum.inr false => x⁻¹) 1 = 1}

/-- Dikranjan–Shakhmatov Question 38: `Z_G = M_G` for uncountable symmetric groups
[pearl-2007-open-problems-ii, Ch. 41, Question 38, p. 397; Type A (ZFC)].
For a set `X` of cardinality `ℵ₁`, does every unconditionally closed subset of the symmetric
group `Equiv.Perm X` belong to its Zariski topology? -/
def DikranjanShakhmatovSymmetricGroupUncountableZariskiEqMarkov : Prop :=
  ∀ X : Type, #X = Cardinal.aleph 1 →
    ∀ F : Set (Equiv.Perm X),
      (∀ t : TopologicalSpace (Equiv.Perm X),
        @IsTopologicalGroup (Equiv.Perm X) t _ → @T2Space (Equiv.Perm X) t →
        @IsClosed (Equiv.Perm X) t F) →
      ∃ ℱ : Set (Finset (List (Equiv.Perm X ⊕ Bool))),
        F = ⋂ S ∈ ℱ, ⋃ w ∈ S,
          {x : Equiv.Perm X | w.foldl (fun (acc : Equiv.Perm X) t =>
            acc * match t with
              | Sum.inl c => c
              | Sum.inr true => x
              | Sum.inr false => x⁻¹) 1 = 1}

/-- Dikranjan–Shakhmatov Question 40(a): heredity of class `ℳ` (`Z_G = M_G`) to subgroups
[pearl-2007-open-problems-ii, Ch. 41, Question 40, p. 397; Type A (ZFC)].
If every unconditionally closed subset of a group `G` is algebraic (`Z_G = M_G`), must every
subgroup `H` of `G` also satisfy `Z_H = M_H`? -/
def DikranjanShakhmatovClassMClosedUnderSubgroups : Prop :=
  ∀ (G : Type) [Group G],
    (∀ F : Set G,
      (∀ t : TopologicalSpace G, @IsTopologicalGroup G t _ → @T2Space G t → @IsClosed G t F) →
      ∃ ℱ : Set (Finset (List (G ⊕ Bool))),
        F = ⋂ S ∈ ℱ, ⋃ w ∈ S,
          {x : G | w.foldl (fun (acc : G) t =>
            acc * match t with
              | Sum.inl c => c
              | Sum.inr true => x
              | Sum.inr false => x⁻¹) 1 = 1}) →
    ∀ (H : Subgroup G) (F : Set H),
      (∀ t : TopologicalSpace H, @IsTopologicalGroup H t _ → @T2Space H t → @IsClosed H t F) →
      ∃ ℱ : Set (Finset (List (H ⊕ Bool))),
        F = ⋂ S ∈ ℱ, ⋃ w ∈ S,
          {x : H | w.foldl (fun (acc : H) t =>
            acc * match t with
              | Sum.inl c => c
              | Sum.inr true => x
              | Sum.inr false => x⁻¹) 1 = 1}

/-- Dikranjan–Shakhmatov Question 42: realising Markov closures of countable families
[pearl-2007-open-problems-ii, Ch. 41, Question 42, p. 397; Type A (ZFC)].
For every group `G` of cardinality at most `2^𝔠` and every countable family `ℱ` of subsets of
`G`, does there exist a single Hausdorff group topology `t` on `G` such that the `t`-closure of
every `A ∈ ℱ` coincides with its Markov closure? -/
def DikranjanShakhmatovRealisingMarkovClosuresCountableFamily : Prop :=
  ∀ (G : Type) [Group G], #G ≤ (2 : Cardinal.{0}) ^ 𝔠 →
    ∀ ℱ : Set (Set G), ℱ.Countable →
    ∃ t : TopologicalSpace G, @IsTopologicalGroup G t _ ∧ @T2Space G t ∧
      ∀ A ∈ ℱ, @closure G t A =
        ⋂₀ {F : Set G | A ⊆ F ∧
          ∀ t' : TopologicalSpace G, @IsTopologicalGroup G t' _ → @T2Space G t' →
            @IsClosed G t' F}

/-- Dikranjan–Shakhmatov Question 45 (Tkachenko–Yaschenko): potential density up to `2^(2^|S|)`
[pearl-2007-open-problems-ii, Ch. 41, Question 45, p. 399; Type A (ZFC)].
For every abelian group `G` and every infinite subset `S ⊆ G` with `#G ≤ 2^(2^#S)` that is
dense in the Zariski topology `Z_G`, does `G` admit a precompact Hausdorff group topology in
which `S` is dense? -/
def DikranjanShakhmatovPotentialDensityPrecompactAbelian : Prop :=
  ∀ (G : Type) [CommGroup G] (S : Set G), S.Infinite →
    #G ≤ (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ #S) →
    (∀ F : Finset (List (G ⊕ Bool)),
      S ⊆ ⋃ w ∈ F, {x : G | w.foldl (fun (acc : G) t =>
        acc * match t with
          | Sum.inl c => c
          | Sum.inr true => x
          | Sum.inr false => x⁻¹) 1 = 1} →
      ∀ x : G, x ∈ ⋃ w ∈ F, {y : G | w.foldl (fun (acc : G) t =>
        acc * match t with
          | Sum.inl c => c
          | Sum.inr true => y
          | Sum.inr false => y⁻¹) 1 = 1}) →
    ∃ t : TopologicalSpace G, @IsPrecompactGroup G _ t ∧ @T2Space G t ∧ @Dense G t S

/-- Dikranjan–Shakhmatov Question 51: Bohr-homeomorphic bounded abelian groups
[pearl-2007-open-problems-ii, Ch. 41, Question 51, p. 401; Type A (ZFC)].
If two abelian groups `G` and `H` of bounded exponent have homeomorphic Bohr topologies
(`G# ≃ₜ H#`), must `G` and `H` be almost isomorphic (admit isomorphic finite-index subgroups)? -/
def DikranjanShakhmatovBohrHomeomorphicBoundedAbelianAlmostIso : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H],
    (∃ m : ℕ, 0 < m ∧ ∀ g : G, g ^ m = 1) →
    (∃ n : ℕ, 0 < n ∧ ∀ h : H, h ^ n = 1) →
    let tG : TopologicalSpace G :=
      ⨅ χ : G →* Circle, TopologicalSpace.induced (χ : G → Circle) inferInstance
    let tH : TopologicalSpace H :=
      ⨅ χ : H →* Circle, TopologicalSpace.induced (χ : H → Circle) inferInstance
    Nonempty (@Homeomorph G H tG tH) →
    ∃ (K₁ : Subgroup G) (K₂ : Subgroup H),
      (∃ F₁ : Finset G, ⋃ g ∈ F₁, (fun x => g * x) '' (K₁ : Set G) = univ) ∧
      (∃ F₂ : Finset H, ⋃ h ∈ F₂, (fun x => h * x) '' (K₂ : Set H) = univ) ∧
      Nonempty (K₁ ≃* K₂)

/-- Dikranjan–Shakhmatov Question 54: countable subgroup as a Bohr-topology retract
[pearl-2007-open-problems-ii, Ch. 41, Question 54, p. 402; Type A (ZFC)].
For every abelian group `G` and every countable subgroup `H` of `G`, is `H#` a continuous
retract of `G#` in the Bohr topology? -/
def DikranjanShakhmatovBohrCountableSubgroupRetract : Prop :=
  ∀ (G : Type) [CommGroup G] (H : Subgroup G), Countable (H : Set G) →
    let tG : TopologicalSpace G :=
      ⨅ χ : G →* Circle, TopologicalSpace.induced (χ : G → Circle) inferInstance
    let tH : TopologicalSpace H :=
      ⨅ χ : H →* Circle, TopologicalSpace.induced (χ : H → Circle) inferInstance
    ∃ r : G → H, @Continuous G H tG tH r ∧ ∀ x : H, r x.val = x

/-- Dikranjan–Shakhmatov Question 57: minimal groups never admit a transversal group topology
[pearl-2007-open-problems-ii, Ch. 41, Question 57, p. 402; Type A (ZFC)].
Does there exist a nontrivial nondiscrete minimal Hausdorff topological group `(G, t)`
admitting a transversal nondiscrete Hausdorff group topology `t'` (whose union of open sets
with `t` generates the discrete topology, i.e., `t ⊓ t' = ⊥` in the topology lattice)? -/
def DikranjanShakhmatovMinimalGroupAdmitsTransversalTopology : Prop :=
  ∃ (G : Type) (_ : Group G) (t : TopologicalSpace G),
    Nontrivial G ∧ ¬ @DiscreteTopology G t ∧ @IsMinimalGroup G _ t ∧
    ∃ t' : TopologicalSpace G,
      @IsTopologicalGroup G t' _ ∧ @T2Space G t' ∧ ¬ @DiscreteTopology G t' ∧ t ⊓ t' = ⊥

/-- Dikranjan–Shakhmatov Problem 58: connected component vs. quasicomponent in pseudocompact groups
[pearl-2007-open-problems-ii, Ch. 41, Problem 58, p. 403; Type A (ZFC)].
In every (not necessarily abelian) pseudocompact Hausdorff topological group `G`, does the
connected component of `1` coincide with the quasicomponent of `1`? -/
def DikranjanShakhmatovPseudocompactComponentEqQuasicomponent : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G],
    IsTopologicalGroup G → T2Space G → PseudocompactSpace G →
    connectedComponent (1 : G) = ⋂₀ {C : Set G | IsClopen C ∧ (1 : G) ∈ C}

/-- Dikranjan–Shakhmatov Question 59: poset of Hausdorff group topologies determines abelian group
[pearl-2007-open-problems-ii, Ch. 41, Question 59, p. 403; Type A (ZFC)].
If two infinite abelian groups `G` and `H` have order-isomorphic posets of Hausdorff group
topologies, must `G` and `H` be algebraically isomorphic? -/
def DikranjanShakhmatovPosetOfGroupTopologiesDeterminesAbelian : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H], Infinite G → Infinite H →
    (∃ e : {t : TopologicalSpace G // @IsTopologicalGroup G t _ ∧ @T2Space G t} ≃
        {t : TopologicalSpace H // @IsTopologicalGroup H t _ ∧ @T2Space H t},
      ∀ t₁ t₂, t₁.val ≤ t₂.val ↔ (e t₁).val ≤ (e t₂).val) →
    Nonempty (G ≃* H)

/-! ### 9. Topological Fields, Mal'tsev Spaces, Essential Density, and Dynamics -/

/-- Shell / Comfort Question 3M.3: zero-dimensionality of totally disconnected topological fields
[van-mill-reed-1990-open-problems, Ch. 21, Question 3M.3, p. 337; Type A (ZFC)].
Is every totally disconnected Hausdorff topological field zero-dimensional? -/
def ShellTotallyDisconnectedTopologicalFieldZeroDim : Prop :=
  ∀ (K : Type) [Field K] [TopologicalSpace K], T2Space K →
    Continuous (fun p : K × K => p.1 + p.2) →
    Continuous (fun x : K => -x) →
    Continuous (fun p : K × K => p.1 * p.2) →
    ContinuousOn (fun x : K => x⁻¹) {x : K | x ≠ 0} →
    TotallyDisconnectedSpace K → ZeroDimensionalSpace K

/-- Shell / Comfort Question 3M.3 (ring variant): totally disconnected topological rings
[van-mill-reed-1990-open-problems, Ch. 21, Question 3M.3, p. 337; Type A (ZFC)].
Is every totally disconnected Hausdorff topological ring zero-dimensional? -/
def ShellTotallyDisconnectedTopologicalRingZeroDim : Prop :=
  ∀ (R : Type) [Ring R] [TopologicalSpace R], T2Space R →
    Continuous (fun p : R × R => p.1 + p.2) →
    Continuous (fun x : R => -x) →
    Continuous (fun p : R × R => p.1 * p.2) →
    TotallyDisconnectedSpace R → ZeroDimensionalSpace R

/-- Kowalsky / Comfort Question 3M.1: local boundedness of minimal field topologies on `ℚ`
[van-mill-reed-1990-open-problems, Ch. 21, Question 3M.1, p. 337; Type A (ZFC)].
Must every minimal nondiscrete Hausdorff field topology on the rational field `ℚ` be locally
bounded? -/
def KowalskyMinimalFieldTopologyRatLocallyBounded : Prop :=
  ∀ (K : Type) [Field K] [TopologicalSpace K],
    T2Space K → ¬ DiscreteTopology K →
    (∃ e : K ≃ ℚ, (∀ x y, e (x + y) = e x + e y) ∧ (∀ x y, e (x * y) = e x * e y)) →
    Continuous (fun p : K × K => p.1 + p.2) →
    Continuous (fun x : K => -x) →
    Continuous (fun p : K × K => p.1 * p.2) →
    ContinuousOn (fun x : K => x⁻¹) {x : K | x ≠ 0} →
    (∀ (K' : Type) [Field K'] [TopologicalSpace K'],
      T2Space K' →
      Continuous (fun p : K' × K' => p.1 + p.2) →
      Continuous (fun x : K' => -x) →
      Continuous (fun p : K' × K' => p.1 * p.2) →
      ContinuousOn (fun x : K' => x⁻¹) {x : K' | x ≠ 0} →
      ∀ f : K → K', Bijective f → Continuous f →
        (∀ x y, f (x + y) = f x + f y) → (∀ x y, f (x * y) = f x * f y) → IsOpenMap f) →
    ∃ B : Set K, IsOpen B ∧ (0 : K) ∈ B ∧
      ∀ U : Set K, IsOpen U → (0 : K) ∈ U →
        ∃ V : Set K, IsOpen V ∧ (0 : K) ∈ V ∧ ∀ v ∈ V, ∀ b ∈ B, v * b ∈ U

/-- Moscow Question 2.12: separately continuous Mal'tsev operation on a compactum
[pearl-2007-open-problems-ii, Ch. 66, Question 2.12, p. 721; Type A (ZFC)].
If a compact Hausdorff space `X` admits a separately continuous Mal'tsev operation, must `X`
admit a jointly continuous Mal'tsev operation? -/
def MoscowCompactSeparatelyContinuousMaltsevIsMaltsev : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T2Space X →
    (∃ m : X → X → X → X,
      (∀ x y, m x y y = x) ∧ (∀ x y, m x x y = y) ∧
      (∀ y z, Continuous (fun x => m x y z)) ∧
      (∀ x z, Continuous (fun y => m x y z)) ∧
      (∀ x y, Continuous (fun z => m x y z))) →
    ∃ m : X → X → X → X,
      (∀ x y, m x y y = x) ∧ (∀ x y, m x x y = y) ∧
      Continuous (fun p : X × X × X => m p.1 p.2.1 p.2.2)

/-- Moscow Question 2.13: compact Mal'tsev spaces as retracts of precompact groups
[pearl-2007-open-problems-ii, Ch. 66, Question 2.13, p. 721; Type A (ZFC)].
Is every compact Hausdorff Mal'tsev space a continuous retract of some precompact Hausdorff
topological group? -/
def MoscowCompactMaltsevRetractOfPrecompactGroup : Prop :=
  ∀ (X : Type) [TopologicalSpace X], Nonempty X → CompactSpace X → T2Space X →
    (∃ m : X → X → X → X,
      (∀ x y, m x y y = x) ∧ (∀ x y, m x x y = y) ∧
      Continuous (fun p : X × X × X => m p.1 p.2.1 p.2.2)) →
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ IsPrecompactGroup G ∧
      ∃ (i : X → G) (r : G → X), Continuous i ∧ Continuous r ∧ ∀ x : X, r (i x) = x

/-- Pestov Question 3 (Glasner): free compact action of a minimally almost periodic abelian group
[pearl-2007-open-problems-ii, Pestov Question 3, p. 440; Type A (ZFC)].
Does there exist a nontrivial minimally almost periodic abelian Hausdorff topological group
(admitting no nontrivial continuous character into `Circle`) that acts continuously and freely
on some nonempty compact Hausdorff space? -/
def PestovAbelianMinimallyAlmostPeriodicFreeCompactAction : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ Nontrivial G ∧
    (∀ χ : G →* Circle, Continuous χ → ∀ g : G, χ g = 1) ∧
    ∃ (X : Type) (_ : TopologicalSpace X),
      CompactSpace X ∧ T2Space X ∧ Nonempty X ∧
      ∃ act : G → X → X,
        Continuous (fun p : G × X => act p.1 p.2) ∧
        (∀ x, act 1 x = x) ∧
        (∀ g h x, act (g * h) x = act g (act h x)) ∧
        (∀ g x, act g x = x → g = 1)

/-- Comfort's Question 3F.4 (Trigos-Arrieta): homeomorphism of LCA groups vs. Bohr modifications
[van-mill-reed-1990-open-problems, Ch. 21, Question 3F.4, p. 333; Type A (ZFC)].
If two locally compact abelian Hausdorff topological groups `G` and `H` are homeomorphic as
topological spaces, must their Bohr-modified topologies (induced by all continuous characters
into `Circle`) also be homeomorphic? -/
def ComfortTrigosLcaHomeomorphicImpliesBohrHomeomorphic : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H] [TopologicalSpace G] [TopologicalSpace H],
    IsTopologicalGroup G → T2Space G → LocallyCompactSpace G →
    IsTopologicalGroup H → T2Space H → LocallyCompactSpace H →
    Nonempty (G ≃ₜ H) →
    let tG : TopologicalSpace G :=
      ⨅ χ : {f : G →* Circle // Continuous f},
        TopologicalSpace.induced (χ.val : G → Circle) inferInstance
    let tH : TopologicalSpace H :=
      ⨅ χ : {f : H →* Circle // Continuous f},
        TopologicalSpace.induced (χ.val : H → Circle) inferInstance
    Nonempty (@Homeomorph G H tG tH)

/-- Comfort's Question 2A.1: totally bounded abelian torsion group with no proper dense subgroup
[van-mill-reed-1990-open-problems, Ch. 21, Question 2A.1, p. 326; Type A (ZFC)].
Does there exist an infinite precompact (totally bounded) Hausdorff abelian torsion topological
group whose weight equals its cardinality and which has no proper dense subgroup? -/
def ComfortPrecompactAbelianTorsionNoProperDenseSubgroup : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ Infinite G ∧ IsPrecompactGroup G ∧
    (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) ∧
    topWeight G = #G ∧
    ∀ H : Subgroup G, Dense (H : Set G) → (H : Set G) = univ

/-- Comfort's Question 5.10: countably compact abelian group with `ed(G) < td(G)` in ZFC
[pearl-2007-open-problems-ii, Ch. 40, Question 5.10, p. 386; Type A (ZFC)].
Does there exist in ZFC a countably compact Hausdorff abelian topological group `G` whose
essential density `ed(G)` (least cardinality of a dense subgroup meeting every nontrivial
closed subgroup nontrivially) is strictly less than its total density `td(G)` (least
cardinality of a subgroup meeting every closed subgroup in a dense subset)? -/
def ComfortCountablyCompactAbelianEdLtTdZFC : Prop :=
  ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
    IsTopologicalGroup G ∧ T2Space G ∧ CountablyCompactSpace G ∧
    ∃ H₀ : Subgroup G, Dense (H₀ : Set G) ∧
      (∀ N : Subgroup G, IsClosed (N : Set G) → Nontrivial N →
        ∃ x : G, x ∈ (H₀ : Set G) ∧ x ∈ (N : Set G) ∧ x ≠ 1) ∧
      ∀ H₁ : Subgroup G,
        (∀ N : Subgroup G, IsClosed (N : Set G) →
          (N : Set G) ⊆ closure ((H₁ : Set G) ∩ (N : Set G))) →
        #(H₀ : Set G) < #(H₁ : Set G)

end TopologyByExample.OpenProblems.TopologicalGroups
