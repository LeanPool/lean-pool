/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/CliqueComplex.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.StanleyReisner
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

/-!
# One-Skeleta, Whitney Clique Complexes, and No-Square Flag Complexes

This module develops the graph–flag adjunction between `1`-skeleton simple graphs and Whitney
clique complexes over arbitrary vertex types `ι` without finiteness or decidability assumptions,
characterizes flag closures and two-dimensional flag complexes, and formalizes Gromov's chordal
four-cycle (no-square) condition and flag-no-square simplicial complexes.

## Main declarations

- `PreAbstractSimplicialComplex.oneSkeleton`, `AbstractSimplicialComplex.oneSkeleton`:
  the `1`-skeleton simple graph of a simplicial precomplex or abstract simplicial complex.
- `SimpleGraph.supportedCliqueComplex`, `SimpleGraph.cliqueComplex`:
  the supported clique precomplex on an active vertex subset and the Whitney clique complex.
- `AbstractSimplicialComplex.flagClosure`, `AbstractSimplicialComplex.giOneSkeletonCliqueComplex`:
  the flag closure of an abstract simplicial complex and the Galois insertion between
  `AbstractSimplicialComplex.oneSkeleton` and `SimpleGraph.cliqueComplex`.
- `SimpleGraph.HasChordalFourCycles`, `AbstractSimplicialComplex.IsFlagNoSquare`:
  graphs whose `4`-cycles all have a chord, and flag-no-square simplicial complexes.
- `SimpleGraph.cliqueComplexMap`, `SimpleGraph.Hom.cliqueComplexMap`,
  `SimpleGraph.restrict_cliqueComplex`: simplicial functoriality of `cliqueComplex` and
  compatibility with vertex restriction / induced subgraphs.
- `AbstractSimplicialComplex.isFlag_iff_cliqueFree_four_and_isNClique_three_mem`:
  sharp two-dimensional flag characterization via `K_4`-freeness and triangle completion.
- `AbstractSimplicialComplex.oneSkeleton_simplexBoundaryUniv_fin_three`,
  `AbstractSimplicialComplex.isFlagNoSquare_top`,
  `AbstractSimplicialComplex.not_isFlag_skeleton_two_top_fin_four`,
  `SimpleGraph.not_hasChordalFourCycles_cycleGraph_four`,
  `SimpleGraph.not_isFlagNoSquare_cliqueComplex_cycleGraph_four`:
  concrete `Fin 3` and `Fin 4` separation witnesses.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex
section OneSkeleton
variable {ι : Type*}

/-- The `1`-skeleton simple graph of a simplicial precomplex `K` on `ι`, in which `u` and `v` are
adjacent if and only if `u ≠ v` and `{u, v}` is the underlying vertex set of a face of `K`. -/
def oneSkeleton (K : PreAbstractSimplicialComplex ι) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ ∃ σ ∈ K, (σ : Set ι) = {u, v}
  symm := ⟨fun u v ⟨hne, σ, hσ, hset⟩ ↦ ⟨hne.symm, σ, hσ, hset.trans (Set.pair_comm u v)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `PreAbstractSimplicialComplex.oneSkeleton`. -/
lemma oneSkeleton_def (K : PreAbstractSimplicialComplex ι) :
    K.oneSkeleton =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ σ ∈ K, (σ : Set ι) = {u, v}
        symm := ⟨fun u v ⟨hne, σ, hσ, hset⟩ ↦
          ⟨hne.symm, σ, hσ, hset.trans (Set.pair_comm u v)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `K.oneSkeleton`: `u` and `v` are adjacent iff `u ≠ v` and
`{u, v}` is the underlying set of a face of `K`. -/
lemma oneSkeleton_adj_iff {K : PreAbstractSimplicialComplex ι} {u v : ι} :
    K.oneSkeleton.Adj u v ↔ u ≠ v ∧ ∃ σ ∈ K, (σ : Set ι) = {u, v} := Iff.rfl

/-- Over `[DecidableEq ι]`, `u` and `v` are adjacent in `K.oneSkeleton` iff `u ≠ v` and
`({u, v} : Finset ι) ∈ K`. -/
@[simp, grind =] theorem oneSkeleton_adj [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {u v : ι} :
    K.oneSkeleton.Adj u v ↔ u ≠ v ∧ ({u, v} : Finset ι) ∈ K := by
  rw [oneSkeleton_adj_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨{u, v}, h, by simp⟩⟩
  rintro ⟨σ, hσ, hset⟩
  have hcoe : (σ : Set ι) = (({u, v} : Finset ι) : Set ι) := by simpa using hset
  rwa [← Finset.coe_inj.mp hcoe]

/-- Taking the `1`-skeleton of a simplicial precomplex is monotone in the precomplex. -/
theorem oneSkeleton_mono {K L : PreAbstractSimplicialComplex ι} (hKL : K ≤ L) :
    K.oneSkeleton ≤ L.oneSkeleton :=
  fun _ _ ⟨hne, σ, hσ, hset⟩ ↦ ⟨hne, σ, hKL hσ, hset⟩

/-- The `1`-skeleton of the bottom precomplex `⊥` is the empty graph `⊥`. -/
@[simp] theorem oneSkeleton_bot : (⊥ : PreAbstractSimplicialComplex ι).oneSkeleton = ⊥ := by
  ext u v
  simp only [oneSkeleton_adj_iff, SimpleGraph.bot_adj, iff_false, not_and, not_exists]
  exact fun _ _ hσ ↦ False.elim hσ

/-- The `1`-skeleton of the top precomplex `⊤` is the complete graph `⊤`. -/
@[simp] theorem oneSkeleton_top : (⊤ : PreAbstractSimplicialComplex ι).oneSkeleton = ⊤ := by
  classical
  ext u v
  simp only [oneSkeleton_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  exact fun _ ↦ Finset.insert_nonempty u {v}

/-- For every `n ≥ 1`, the `n`-skeleton of a precomplex has the same `1`-skeleton as `K`. -/
theorem oneSkeleton_skeleton (K : PreAbstractSimplicialComplex ι) {n : ℕ} (hn : 1 ≤ n) :
    (K.skeleton n).oneSkeleton = K.oneSkeleton := by
  classical
  ext u v
  simp only [oneSkeleton_adj, mem_skeleton]
  refine and_congr_right fun hne ↦ and_iff_left ?_
  rw [Finset.card_pair hne]; omega

end OneSkeleton
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section OneSkeleton
variable {ι : Type*}

/-- The `1`-skeleton simple graph of an abstract simplicial complex `K` on `ι`. -/
def oneSkeleton (K : AbstractSimplicialComplex ι) : SimpleGraph ι :=
  K.toPreAbstractSimplicialComplex.oneSkeleton

/-- Definitional equation for `AbstractSimplicialComplex.oneSkeleton`. -/
lemma oneSkeleton_def (K : AbstractSimplicialComplex ι) :
    K.oneSkeleton = K.toPreAbstractSimplicialComplex.oneSkeleton := rfl

/-- The `1`-skeleton of `K.toPreAbstractSimplicialComplex` equals `K.oneSkeleton`. -/
lemma toPreAbstractSimplicialComplex_oneSkeleton (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.oneSkeleton = K.oneSkeleton := rfl

/-- Adjacency characterization for `K.oneSkeleton`: `u` and `v` are adjacent iff `u ≠ v` and
`{u, v}` is the underlying set of a face of `K`. -/
lemma oneSkeleton_adj_iff {K : AbstractSimplicialComplex ι} {u v : ι} :
    K.oneSkeleton.Adj u v ↔ u ≠ v ∧ ∃ σ ∈ K, (σ : Set ι) = {u, v} := Iff.rfl

/-- Over `[DecidableEq ι]`, `u` and `v` are adjacent in `K.oneSkeleton` iff `u ≠ v` and
`({u, v} : Finset ι) ∈ K`. -/
@[simp, grind =] theorem oneSkeleton_adj [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {u v : ι} :
    K.oneSkeleton.Adj u v ↔ u ≠ v ∧ ({u, v} : Finset ι) ∈ K :=
  K.toPreAbstractSimplicialComplex.oneSkeleton_adj

/-- Taking the `1`-skeleton of an abstract simplicial complex is monotone. -/
theorem oneSkeleton_mono {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    K.oneSkeleton ≤ L.oneSkeleton :=
  PreAbstractSimplicialComplex.oneSkeleton_mono hKL

/-- The `1`-skeleton of the discrete abstract simplicial complex `⊥` is the empty graph `⊥`. -/
@[simp] theorem oneSkeleton_bot : (⊥ : AbstractSimplicialComplex ι).oneSkeleton = ⊥ := by
  classical
  ext u v
  simp only [oneSkeleton_adj, SimpleGraph.bot_adj, TauCeti.AbstractSimplicialComplex.mem_bot,
    iff_false, not_and, not_exists]
  intro hne w hw
  have hc := congrArg Finset.card hw
  rw [Finset.card_pair hne, Finset.card_singleton] at hc; omega

/-- The `1`-skeleton of the full abstract simplicial complex `⊤` is the complete graph `⊤`. -/
@[simp] theorem oneSkeleton_top : (⊤ : AbstractSimplicialComplex ι).oneSkeleton = ⊤ :=
  PreAbstractSimplicialComplex.oneSkeleton_top

/-- For every `n ≥ 1`, the `n`-skeleton of `K` has the same `1`-skeleton as `K`. -/
theorem oneSkeleton_skeleton (K : AbstractSimplicialComplex ι) {n : ℕ} (hn : 1 ≤ n) :
    (K.skeleton n).oneSkeleton = K.oneSkeleton :=
  K.toPreAbstractSimplicialComplex.oneSkeleton_skeleton hn

end OneSkeleton
end AbstractSimplicialComplex

namespace SimpleGraph
section CliqueComplex
variable {ι κ μ : Type*}

/-- The supported clique precomplex `G.supportedCliqueComplex S` on `ι`, whose faces are the
nonempty finite subsets `σ ⊆ S` that form cliques in `G`. -/
def supportedCliqueComplex (G : SimpleGraph ι) (S : Set ι) :
    PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ (σ : Set ι) ⊆ S ∧ G.IsClique (σ : Set ι)}
  isRelLowerSet_faces := fun {_} ⟨hσne, hσS, hσcl⟩ ↦
    ⟨hσne, fun _ hτσ hτne ↦
      ⟨hτne, (Finset.coe_subset.mpr hτσ).trans hσS, hσcl.subset (Finset.coe_subset.mpr hτσ)⟩⟩

/-- Definitional equation for `SimpleGraph.supportedCliqueComplex`. -/
lemma supportedCliqueComplex_def (G : SimpleGraph ι) (S : Set ι) :
    G.supportedCliqueComplex S =
      { faces := {σ : Finset ι | σ.Nonempty ∧ (σ : Set ι) ⊆ S ∧ G.IsClique (σ : Set ι)}
        isRelLowerSet_faces := fun {_} ⟨hσne, hσS, hσcl⟩ ↦
          ⟨hσne, fun _ hτσ hτne ↦
            ⟨hτne, (Finset.coe_subset.mpr hτσ).trans hσS,
              hσcl.subset (Finset.coe_subset.mpr hτσ)⟩⟩ } := rfl

/-- Membership characterization for `G.supportedCliqueComplex S`: a finite set `σ` is a face iff it
is nonempty, contained in `S`, and forms a clique of `G`. -/
@[simp, grind =] lemma mem_supportedCliqueComplex_iff {G : SimpleGraph ι} {S : Set ι}
    {σ : Finset ι} :
    σ ∈ G.supportedCliqueComplex S ↔
      σ.Nonempty ∧ (σ : Set ι) ⊆ S ∧ G.IsClique (σ : Set ι) := Iff.rfl

/-- `supportedCliqueComplex` is monotone in both the graph `G` and the vertex support `S`. -/
theorem supportedCliqueComplex_mono {G₁ G₂ : SimpleGraph ι} {S₁ S₂ : Set ι}
    (hG : G₁ ≤ G₂) (hS : S₁ ⊆ S₂) :
    G₁.supportedCliqueComplex S₁ ≤ G₂.supportedCliqueComplex S₂ :=
  fun _ ⟨hσne, hσS, hσcl⟩ ↦ ⟨hσne, hσS.trans hS, hσcl.mono hG⟩

/-- The Whitney clique complex `G.cliqueComplex` of a simple graph `G` on `ι`, whose faces are all
nonempty finite cliques of `G`. -/
def cliqueComplex (G : SimpleGraph ι) : AbstractSimplicialComplex ι where
  toPreAbstractSimplicialComplex := G.supportedCliqueComplex Set.univ
  singleton_mem v := ⟨Finset.singleton_nonempty v, Set.subset_univ _, by simp⟩

/-- Definitional equation for `SimpleGraph.cliqueComplex`. -/
lemma cliqueComplex_def (G : SimpleGraph ι) :
    G.cliqueComplex =
      { toPreAbstractSimplicialComplex := G.supportedCliqueComplex Set.univ
        singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, Set.subset_univ _, by simp⟩ } := rfl

/-- The underlying precomplex of `G.cliqueComplex` is `G.supportedCliqueComplex Set.univ`. -/
lemma cliqueComplex_toPreAbstractSimplicialComplex (G : SimpleGraph ι) :
    G.cliqueComplex.toPreAbstractSimplicialComplex = G.supportedCliqueComplex Set.univ := rfl

/-- Membership characterization for `G.cliqueComplex`: a finite set `σ` is a face iff it is
nonempty and forms a clique of `G`. -/
@[simp, grind =] theorem mem_cliqueComplex_iff {G : SimpleGraph ι} {σ : Finset ι} :
    σ ∈ G.cliqueComplex ↔ σ.Nonempty ∧ G.IsClique (σ : Set ι) := by
  change σ ∈ G.supportedCliqueComplex Set.univ ↔ _
  simp [mem_supportedCliqueComplex_iff]

/-- Taking the Whitney clique complex is monotone in the simple graph `G`. -/
theorem cliqueComplex_mono {G₁ G₂ : SimpleGraph ι} (hG : G₁ ≤ G₂) :
    G₁.cliqueComplex ≤ G₂.cliqueComplex :=
  fun _ hσ ↦ mem_cliqueComplex_iff.mpr
    ⟨(mem_cliqueComplex_iff.mp hσ).1, (mem_cliqueComplex_iff.mp hσ).2.mono hG⟩

/-- The `1`-skeleton of the Whitney clique complex of `G` recovers `G`. -/
@[simp] theorem oneSkeleton_cliqueComplex (G : SimpleGraph ι) :
    G.cliqueComplex.oneSkeleton = G := by
  classical
  ext u v
  simp only [AbstractSimplicialComplex.oneSkeleton_adj, mem_cliqueComplex_iff,
    Finset.insert_nonempty, Finset.coe_insert, Finset.coe_singleton, isClique_pair, true_and]
  exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun hadj ↦ ⟨hadj.ne, fun _ ↦ hadj⟩⟩

/-- The Whitney clique complex of the empty graph `⊥` is the discrete complex `⊥`. -/
@[simp] theorem cliqueComplex_bot : (⊥ : SimpleGraph ι).cliqueComplex = ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_cliqueComplex_iff, isClique_bot_iff, ← Finset.card_le_one_iff_subsingleton,
    TauCeti.AbstractSimplicialComplex.mem_bot]
  refine ⟨fun ⟨hne, hle⟩ ↦ ?_, ?_⟩
  · have hpos : 0 < σ.card := Finset.card_pos.mpr hne
    exact Finset.card_eq_one.mp (by omega)
  · rintro ⟨v, rfl⟩; exact ⟨Finset.singleton_nonempty v, by simp⟩

/-- The Whitney clique complex of the complete graph `⊤` is the full complex `⊤`. -/
@[simp] theorem cliqueComplex_top : (⊤ : SimpleGraph ι).cliqueComplex = ⊤ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_cliqueComplex_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  exact and_iff_left (IsClique.top _)

/-- The Whitney clique complex preserves binary intersections (`⊓`) of simple graphs. -/
@[simp] theorem cliqueComplex_inf (G₁ G₂ : SimpleGraph ι) :
    (G₁ ⊓ G₂).cliqueComplex = G₁.cliqueComplex ⊓ G₂.cliqueComplex := by
  refine SetLike.ext fun σ ↦ ?_
  change σ ∈ (G₁ ⊓ G₂).cliqueComplex ↔ σ ∈ G₁.cliqueComplex ∧ σ ∈ G₂.cliqueComplex
  simp only [mem_cliqueComplex_iff, isClique_iff, Set.Pairwise, inf_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨⟨hne, fun u hu v hv hne' ↦ (h hu hv hne').1⟩,
      ⟨hne, fun u hu v hv hne' ↦ (h hu hv hne').2⟩⟩,
    fun ⟨⟨hne, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hne, fun u hu v hv hne' ↦ ⟨h₁ hu hv hne', h₂ hu hv hne'⟩⟩⟩

/-- Every Whitney clique complex `G.cliqueComplex` is a flag complex. -/
theorem isFlag_cliqueComplex (G : SimpleGraph ι) : G.cliqueComplex.IsFlag := by
  classical
  rw [AbstractSimplicialComplex.isFlag_iff]
  intro σ hσne h2
  refine mem_cliqueComplex_iff.mpr ⟨hσne, fun u hu v hv hne ↦ ?_⟩
  have hmem : ({u, v} : Finset ι) ∈ G.cliqueComplex :=
    h2 (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
      (Finset.card_pair hne)
  have hcl := (mem_cliqueComplex_iff.mp hmem).2
  rw [Finset.coe_insert, Finset.coe_singleton, isClique_pair] at hcl
  exact hcl hne

end CliqueComplex
end SimpleGraph

namespace AbstractSimplicialComplex
section FlagClosureAndGaloisInsertion
variable {ι : Type*}

/-- The `1`-skeleton of `K` is a subgraph of `G` if and only if `K ≤ G.cliqueComplex`. -/
theorem oneSkeleton_le_iff_le_cliqueComplex {K : AbstractSimplicialComplex ι}
    {G : SimpleGraph ι} :
    K.oneSkeleton ≤ G ↔ K ≤ G.cliqueComplex := by
  classical
  refine ⟨fun h σ hσ ↦ ?_, fun h u v hadj ↦ ?_⟩
  · refine SimpleGraph.mem_cliqueComplex_iff.mpr ⟨(K.isRelLowerSet_faces hσ).1, ?_⟩
    intro u hu v hv hne
    apply h
    rw [oneSkeleton_adj]
    refine ⟨hne, (K.isRelLowerSet_faces hσ).2 ?_ (Finset.insert_nonempty u {v})⟩
    exact Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
  · obtain ⟨hne, huv⟩ := oneSkeleton_adj.mp hadj
    have hcl := (SimpleGraph.mem_cliqueComplex_iff.mp (h huv)).2
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] at hcl
    exact hcl hne

/-- `AbstractSimplicialComplex.oneSkeleton` and `SimpleGraph.cliqueComplex` form a Galois
connection. -/
theorem gcOneSkeletonCliqueComplex :
    GaloisConnection (oneSkeleton (ι := ι)) (SimpleGraph.cliqueComplex (ι := ι)) :=
  fun _ _ ↦ oneSkeleton_le_iff_le_cliqueComplex

/-- The Galois insertion from `AbstractSimplicialComplex ι` to `SimpleGraph ι` given by
`oneSkeleton` and `SimpleGraph.cliqueComplex`. -/
def giOneSkeletonCliqueComplex :
    GaloisInsertion (oneSkeleton (ι := ι)) (SimpleGraph.cliqueComplex (ι := ι)) :=
  gcOneSkeletonCliqueComplex.toGaloisInsertion fun G ↦ (SimpleGraph.oneSkeleton_cliqueComplex G).ge

/-- Definitional equation for `AbstractSimplicialComplex.giOneSkeletonCliqueComplex`. -/
lemma giOneSkeletonCliqueComplex_def :
    giOneSkeletonCliqueComplex (ι := ι) =
      gcOneSkeletonCliqueComplex.toGaloisInsertion
        (fun G ↦ (SimpleGraph.oneSkeleton_cliqueComplex G).ge) := rfl

/-- The flag closure `K.flagClosure` of an abstract simplicial complex `K`, defined as the Whitney
clique complex of its `1`-skeleton `K.oneSkeleton.cliqueComplex`. -/
def flagClosure (K : AbstractSimplicialComplex ι) : AbstractSimplicialComplex ι :=
  K.oneSkeleton.cliqueComplex

/-- Definitional equation for `AbstractSimplicialComplex.flagClosure`. -/
lemma flagClosure_def (K : AbstractSimplicialComplex ι) :
    K.flagClosure = K.oneSkeleton.cliqueComplex := rfl

/-- Membership characterization for `K.flagClosure`: a finite set `σ` is a face iff it is nonempty
and forms a clique in `K.oneSkeleton`. -/
@[simp, grind =] theorem mem_flagClosure_iff {K : AbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ K.flagClosure ↔ σ.Nonempty ∧ K.oneSkeleton.IsClique (σ : Set ι) :=
  SimpleGraph.mem_cliqueComplex_iff

/-- Every abstract simplicial complex is contained in its flag closure. -/
theorem le_flagClosure (K : AbstractSimplicialComplex ι) : K ≤ K.flagClosure :=
  oneSkeleton_le_iff_le_cliqueComplex.mp le_rfl

/-- Taking the flag closure is monotone. -/
theorem flagClosure_mono {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    K.flagClosure ≤ L.flagClosure :=
  SimpleGraph.cliqueComplex_mono (oneSkeleton_mono hKL)

/-- The `1`-skeleton of the flag closure of `K` equals the `1`-skeleton of `K`. -/
@[simp] theorem oneSkeleton_flagClosure (K : AbstractSimplicialComplex ι) :
    K.flagClosure.oneSkeleton = K.oneSkeleton :=
  SimpleGraph.oneSkeleton_cliqueComplex K.oneSkeleton

/-- Taking the flag closure is idempotent. -/
@[simp] theorem flagClosure_flagClosure (K : AbstractSimplicialComplex ι) :
    K.flagClosure.flagClosure = K.flagClosure := by
  rw [flagClosure_def, oneSkeleton_flagClosure, ← flagClosure_def]

/-- The flag closure of any abstract simplicial complex is a flag complex. -/
theorem isFlag_flagClosure (K : AbstractSimplicialComplex ι) : K.flagClosure.IsFlag :=
  SimpleGraph.isFlag_cliqueComplex K.oneSkeleton

/-- Whitney's characterization: `K.flagClosure = K` if and only if `K` is a flag complex. -/
@[simp] theorem flagClosure_eq_self_iff {K : AbstractSimplicialComplex ι} :
    K.flagClosure = K ↔ K.IsFlag := by
  classical
  refine ⟨fun h ↦ h ▸ isFlag_flagClosure K, fun hflag ↦ le_antisymm ?_ (le_flagClosure K)⟩
  intro σ hσ
  obtain ⟨hσne, hcl⟩ := mem_flagClosure_iff.mp hσ
  refine isFlag_iff.mp hflag hσne fun τ hτσ hτcard ↦ ?_
  obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp hτcard
  have hu : u ∈ σ := hτσ (Finset.mem_insert_self u {v})
  have hv : v ∈ σ := hτσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  exact (oneSkeleton_adj.mp (hcl hu hv hne)).2

end FlagClosureAndGaloisInsertion
end AbstractSimplicialComplex

namespace SimpleGraph
section FunctorialityAndInduced
variable {ι κ μ : Type*} [DecidableEq κ] [DecidableEq μ]
variable {G : SimpleGraph ι} {H : SimpleGraph κ} {P : SimpleGraph μ}

/-- A vertex map `f : ι → κ` sending `G`-adjacent vertices to equal or `H`-adjacent vertices
induces a simplicial map between the Whitney clique complexes of `G` and `H`. -/
def cliqueComplexMap (f : ι → κ)
    (hf : ∀ ⦃u v : ι⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) :
    PreAbstractSimplicialComplex.SimplicialMap
      G.cliqueComplex.toPreAbstractSimplicialComplex
      H.cliqueComplex.toPreAbstractSimplicialComplex where
  toFun := f
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_cliqueComplex_iff]
      at hσ ⊢
    refine ⟨hσ.1.image f, fun y₁ hy₁ y₂ hy₂ hne ↦ ?_⟩
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    exact (hf (hσ.2 hx₁ hx₂ (fun h ↦ hne (congrArg f h)))).resolve_left hne

/-- Definitional equation for `SimpleGraph.cliqueComplexMap`. -/
lemma cliqueComplexMap_def (f : ι → κ)
    (hf : ∀ ⦃u v : ι⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) :
    cliqueComplexMap (G := G) (H := H) f hf =
      { toFun := f, map_face' := (cliqueComplexMap (G := G) (H := H) f hf).map_face' } := rfl

/-- Coercion of `SimpleGraph.cliqueComplexMap f hf` to a vertex function is `f`. -/
@[simp] lemma coe_cliqueComplexMap (f : ι → κ)
    (hf : ∀ ⦃u v : ι⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) :
    ⇑(cliqueComplexMap (G := G) (H := H) f hf) = f := rfl

/-- Evaluation of `SimpleGraph.cliqueComplexMap f hf` on a vertex `v` is `f v`. -/
@[simp, grind =] lemma cliqueComplexMap_apply (f : ι → κ)
    (hf : ∀ ⦃u v : ι⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) (v : ι) :
    cliqueComplexMap (G := G) (H := H) f hf v = f v := rfl

/-- `SimpleGraph.cliqueComplexMap` sends the identity vertex map to the identity simplicial map. -/
@[simp] theorem cliqueComplexMap_id [DecidableEq ι] (G : SimpleGraph ι) :
    cliqueComplexMap (G := G) (H := G) id (fun _ _ h ↦ Or.inr h) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        G.cliqueComplex.toPreAbstractSimplicialComplex := by apply DFunLike.ext; intro v; simp

/-- `SimpleGraph.cliqueComplexMap` is functorial with respect to composition of vertex maps. -/
@[simp] theorem cliqueComplexMap_comp
    (g : κ → μ) (hg : ∀ ⦃u v : κ⦄, H.Adj u v → g u = g v ∨ P.Adj (g u) (g v))
    (f : ι → κ) (hf : ∀ ⦃u v : ι⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) :
    (cliqueComplexMap (G := H) (H := P) g hg).comp (cliqueComplexMap (G := G) (H := H) f hf) =
      cliqueComplexMap (G := G) (H := P) (g ∘ f)
        (fun _ _ hadj ↦ (hf hadj).elim (fun h ↦ Or.inl (congrArg g h)) fun h ↦ hg h) := by
  apply DFunLike.ext; intro v; simp

namespace Hom

/-- Every graph homomorphism `f : G →g H` induces a simplicial map on Whitney clique complexes. -/
def cliqueComplexMap (f : G →g H) :
    PreAbstractSimplicialComplex.SimplicialMap
      G.cliqueComplex.toPreAbstractSimplicialComplex
      H.cliqueComplex.toPreAbstractSimplicialComplex :=
  SimpleGraph.cliqueComplexMap f fun _ _ hadj ↦ Or.inr (f.map_adj hadj)

/-- Definitional equation for `SimpleGraph.Hom.cliqueComplexMap`. -/
lemma cliqueComplexMap_def (f : G →g H) :
    f.cliqueComplexMap =
      SimpleGraph.cliqueComplexMap f (fun _ _ hadj ↦ Or.inr (f.map_adj hadj)) := rfl

/-- Coercion of `f.cliqueComplexMap` to a vertex function is `f`. -/
@[simp] lemma coe_cliqueComplexMap (f : G →g H) : ⇑f.cliqueComplexMap = f := rfl

/-- Evaluation of `f.cliqueComplexMap` on a vertex `v` is `f v`. -/
@[simp, grind =] lemma cliqueComplexMap_apply (f : G →g H) (v : ι) : f.cliqueComplexMap v = f v :=
  rfl

/-- `SimpleGraph.Hom.cliqueComplexMap` preserves the identity graph homomorphism. -/
@[simp] theorem cliqueComplexMap_id [DecidableEq ι] (G : SimpleGraph ι) :
    (Hom.id : G →g G).cliqueComplexMap =
      PreAbstractSimplicialComplex.SimplicialMap.id
        G.cliqueComplex.toPreAbstractSimplicialComplex := by apply DFunLike.ext; intro v; simp

/-- `SimpleGraph.Hom.cliqueComplexMap` preserves composition of graph homomorphisms. -/
@[simp] theorem cliqueComplexMap_comp (g : H →g P) (f : G →g H) :
    (g.comp f).cliqueComplexMap = g.cliqueComplexMap.comp f.cliqueComplexMap := by
  apply DFunLike.ext; intro v; simp

end Hom

/-- Restricting the Whitney clique complex `G.cliqueComplex` to a vertex subset `S ⊆ ι` coincides
with the Whitney clique complex of the induced subgraph `G.induce S`. -/
@[simp] theorem restrict_cliqueComplex {ι : Type*} (G : SimpleGraph ι) (S : Set ι) :
    G.cliqueComplex.restrict S = (G.induce S).cliqueComplex := by
  classical
  refine SetLike.ext fun σ ↦ ?_
  rw [AbstractSimplicialComplex.mem_restrict_iff, mem_cliqueComplex_iff, mem_cliqueComplex_iff,
    Finset.image_nonempty, isClique_induce_iff, Finset.coe_image]

end FunctorialityAndInduced

section ChordalFourCycles
variable {ι κ : Type*}

/-- A simple graph `G` has chordal four-cycles (satisfies the no-square condition) if for every
quadruple of pairwise distinct vertices `v₀, v₁, v₂, v₃` forming a `4`-cycle in `G`, at least one
of the diagonals `G.Adj v₀ v₂` or `G.Adj v₁ v₃` holds. -/
def HasChordalFourCycles (G : SimpleGraph ι) : Prop :=
  ∀ ⦃v₀ v₁ v₂ v₃ : ι⦄, v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
    G.Adj v₀ v₁ → G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₃ v₀ → G.Adj v₀ v₂ ∨ G.Adj v₁ v₃

/-- Definitional equation for `SimpleGraph.HasChordalFourCycles`. -/
lemma hasChordalFourCycles_def (G : SimpleGraph ι) :
    G.HasChordalFourCycles =
      (∀ ⦃v₀ v₁ v₂ v₃ : ι⦄, v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        G.Adj v₀ v₁ → G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₃ v₀ → G.Adj v₀ v₂ ∨ G.Adj v₁ v₃) := rfl

/-- Unfolding equivalence for `SimpleGraph.HasChordalFourCycles`. -/
lemma hasChordalFourCycles_iff {G : SimpleGraph ι} :
    G.HasChordalFourCycles ↔
      ∀ ⦃v₀ v₁ v₂ v₃ : ι⦄, v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        G.Adj v₀ v₁ → G.Adj v₁ v₂ → G.Adj v₂ v₃ → G.Adj v₃ v₀ → G.Adj v₀ v₂ ∨ G.Adj v₁ v₃ := Iff.rfl

/-- Having chordal four-cycles is hereditary along injective pullbacks `G.comap f`. -/
theorem HasChordalFourCycles.comap {G : SimpleGraph ι} (hG : G.HasChordalFourCycles)
    {f : κ → ι} (hf : Function.Injective f) : (G.comap f).HasChordalFourCycles :=
  fun _ _ _ _ h01 h02 h03 h12 h13 h23 a01 a12 a23 a30 ↦
    hG (hf.ne h01) (hf.ne h02) (hf.ne h03) (hf.ne h12) (hf.ne h13) (hf.ne h23) a01 a12 a23 a30

/-- Having chordal four-cycles passes to every induced subgraph `G.induce S`. -/
theorem HasChordalFourCycles.induce {G : SimpleGraph ι} (hG : G.HasChordalFourCycles)
    (S : Set ι) : (G.induce S).HasChordalFourCycles :=
  hG.comap Subtype.val_injective

/-- Graph isomorphisms preserve and reflect `HasChordalFourCycles`. -/
theorem Iso.hasChordalFourCycles_iff {G : SimpleGraph ι} {H : SimpleGraph κ} (e : G ≃g H) :
    G.HasChordalFourCycles ↔ H.HasChordalFourCycles := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have heq : G.comap e.symm = H := by ext u v; exact e.symm.map_adj_iff
    exact heq ▸ hG.comap e.symm.injective
  · have heq : H.comap e = G := by ext u v; exact e.map_adj_iff
    exact heq ▸ hH.comap e.injective

/-- Complete graphs `⊤` have chordal four-cycles. -/
@[simp] theorem hasChordalFourCycles_top : (⊤ : SimpleGraph ι).HasChordalFourCycles :=
  fun _ _ _ _ _ h02 _ _ _ _ _ _ _ _ ↦ Or.inl h02

/-- Edgeless graphs `⊥` vacuously have chordal four-cycles. -/
@[simp] theorem hasChordalFourCycles_bot : (⊥ : SimpleGraph ι).HasChordalFourCycles :=
  fun _ _ _ _ _ _ _ _ _ _ h01 ↦ False.elim h01

end ChordalFourCycles
end SimpleGraph

namespace AbstractSimplicialComplex
section TwoDimAndFlagNoSquare
variable {ι : Type*}

/-- An abstract simplicial complex `K` is flag-no-square if `K` is a flag complex and its
`1`-skeleton `K.oneSkeleton` has chordal four-cycles. -/
def IsFlagNoSquare (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsFlag ∧ K.oneSkeleton.HasChordalFourCycles

/-- Definitional equation for `AbstractSimplicialComplex.IsFlagNoSquare`. -/
lemma isFlagNoSquare_def (K : AbstractSimplicialComplex ι) :
    K.IsFlagNoSquare = (K.IsFlag ∧ K.oneSkeleton.HasChordalFourCycles) := rfl

/-- Characterization of `K.IsFlagNoSquare`: `K` is flag and `K.oneSkeleton` has chordal
four-cycles. -/
@[simp, grind =] lemma isFlagNoSquare_iff {K : AbstractSimplicialComplex ι} :
    K.IsFlagNoSquare ↔ K.IsFlag ∧ K.oneSkeleton.HasChordalFourCycles := Iff.rfl

/-- Every flag-no-square abstract simplicial complex is a flag complex. -/
theorem IsFlagNoSquare.isFlag {K : AbstractSimplicialComplex ι} (hK : K.IsFlagNoSquare) :
    K.IsFlag := hK.1

/-- The `1`-skeleton of a flag-no-square abstract simplicial complex has chordal four-cycles. -/
theorem IsFlagNoSquare.hasChordalFourCycles_oneSkeleton {K : AbstractSimplicialComplex ι}
    (hK : K.IsFlagNoSquare) : K.oneSkeleton.HasChordalFourCycles := hK.2

/-- For a simple graph `G`, `G.cliqueComplex` is flag-no-square iff `G` has chordal four-cycles. -/
theorem isFlagNoSquare_cliqueComplex_iff {G : SimpleGraph ι} :
    G.cliqueComplex.IsFlagNoSquare ↔ G.HasChordalFourCycles := by
  rw [isFlagNoSquare_iff, SimpleGraph.oneSkeleton_cliqueComplex,
    and_iff_right (SimpleGraph.isFlag_cliqueComplex G)]

/-- The discrete abstract simplicial complex `⊥` is flag-no-square. -/
theorem isFlagNoSquare_bot : (⊥ : AbstractSimplicialComplex ι).IsFlagNoSquare := by
  rw [← SimpleGraph.cliqueComplex_bot, isFlagNoSquare_cliqueComplex_iff]
  exact SimpleGraph.hasChordalFourCycles_bot

/-- The full abstract simplicial complex `⊤` is flag-no-square. -/
theorem isFlagNoSquare_top : (⊤ : AbstractSimplicialComplex ι).IsFlagNoSquare := by
  rw [← SimpleGraph.cliqueComplex_top, isFlagNoSquare_cliqueComplex_iff]
  exact SimpleGraph.hasChordalFourCycles_top

/-- Sharp two-dimensional flag criterion: if every face of `K : AbstractSimplicialComplex ι` has
cardinality at most `3` (dimension at most `2`), then `K` is a flag complex if and only if
`K.oneSkeleton` is `4`-clique-free and every `3`-clique of `K.oneSkeleton` is a face of `K`. -/
theorem isFlag_iff_cliqueFree_four_and_isNClique_three_mem {K : AbstractSimplicialComplex ι}
    (hdim : ∀ σ ∈ K, σ.card ≤ 3) :
    K.IsFlag ↔ K.oneSkeleton.CliqueFree 4 ∧
      ∀ ⦃τ : Finset ι⦄, K.oneSkeleton.IsNClique 3 τ → τ ∈ K := by
  classical
  rw [← flagClosure_eq_self_iff]
  refine ⟨fun hK ↦ ⟨?_, ?_⟩, fun ⟨hfree, htri⟩ ↦ le_antisymm ?_ (le_flagClosure K)⟩
  · intro τ hτ
    have hcard : τ.card = 4 := hτ.card_eq
    have hτne : τ.Nonempty := Finset.card_pos.mp (by omega : 0 < τ.card)
    have hle := hdim τ (hK ▸ mem_flagClosure_iff.mpr ⟨hτne, hτ.isClique⟩)
    omega
  · intro τ hτ
    have hcard : τ.card = 3 := hτ.card_eq
    have hτne : τ.Nonempty := Finset.card_pos.mp (by omega : 0 < τ.card)
    exact hK ▸ mem_flagClosure_iff.mpr ⟨hτne, hτ.isClique⟩
  · intro σ hσ
    obtain ⟨hσne, hσcl⟩ := mem_flagClosure_iff.mp hσ
    have hle3 : σ.card ≤ 3 := by
      by_contra! hgt
      obtain ⟨τ, hτσ, hτcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ σ.card)
      exact hfree τ ⟨hσcl.subset (Finset.coe_subset.mpr hτσ), hτcard⟩
    have hpos : 0 < σ.card := Finset.card_pos.mpr hσne
    rcases (by omega : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3) with h1 | h2 | h3
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1; exact K.singleton_mem v
    · obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp h2
      have hadj : K.oneSkeleton.Adj u v :=
        hσcl (Finset.mem_insert_self u {v})
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hne
      exact (oneSkeleton_adj.mp hadj).2
    · exact htri ⟨hσcl, h3⟩

end TwoDimAndFlagNoSquare

section Witnesses

/-- On `Fin 3`, the hollow triangle `simplexBoundaryUniv (Fin 3)` has complete `1`-skeleton `⊤`. -/
@[simp] theorem oneSkeleton_simplexBoundaryUniv_fin_three :
    (simplexBoundaryUniv (Fin 3)).oneSkeleton = ⊤ := by
  ext u v
  simp only [oneSkeleton_adj, SimpleGraph.top_adj, mem_simplexBoundaryUniv_iff,
    Finset.insert_nonempty, true_and, and_iff_left_iff_imp]
  intro hne
  rw [Finset.ssubset_univ_iff]
  intro hu
  have hc := congrArg Finset.card hu
  rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at hc; omega

/-- The hollow triangle `simplexBoundaryUniv (Fin 3)` is not flag-no-square. -/
theorem not_isFlagNoSquare_simplexBoundaryUniv_fin_three :
    ¬ (simplexBoundaryUniv (Fin 3)).IsFlagNoSquare :=
  fun h ↦ not_isFlag_simplexBoundaryUniv_fin_three h.isFlag

/-- The full `2`-simplex `⊤` on `Fin 3` is flag-no-square. -/
theorem isFlagNoSquare_top_fin_three :
    (⊤ : AbstractSimplicialComplex (Fin 3)).IsFlagNoSquare :=
  isFlagNoSquare_top

/-- Every face of the `2`-skeleton `K.skeleton 2` has cardinality at most `3`. -/
theorem card_le_three_of_mem_skeleton_two {ι : Type*} (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (hσ : σ ∈ K.skeleton 2) : σ.card ≤ 3 :=
  (mem_skeleton.mp hσ).2

/-- On `Fin 4`, the `2`-skeleton of `⊤` has complete `1`-skeleton `⊤` (`K_4`). -/
@[simp] theorem oneSkeleton_skeleton_two_top_fin_four :
    ((⊤ : AbstractSimplicialComplex (Fin 4)).skeleton 2).oneSkeleton = ⊤ := by
  rw [oneSkeleton_skeleton _ (by omega), oneSkeleton_top]

/-- Every `3`-clique of `((⊤ : AbstractSimplicialComplex ι).skeleton 2).oneSkeleton` belongs to
`(⊤ : AbstractSimplicialComplex ι).skeleton 2`. -/
theorem mem_skeleton_two_top_of_isNClique_three {ι : Type*} {τ : Finset ι}
    (hτ : ((⊤ : AbstractSimplicialComplex ι).skeleton 2).oneSkeleton.IsNClique 3 τ) :
    τ ∈ (⊤ : AbstractSimplicialComplex ι).skeleton 2 := by
  have hcard : τ.card = 3 := hτ.card_eq
  have hne : τ.Nonempty := Finset.card_pos.mp (by omega)
  exact mem_skeleton.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hne, by omega⟩

/-- On `Fin 4`, the `2`-skeleton `(⊤ : AbstractSimplicialComplex (Fin 4)).skeleton 2` is not a
flag complex, showing that `CliqueFree 4` cannot be omitted in the `2`-dimensional flag
characterization. -/
theorem not_isFlag_skeleton_two_top_fin_four :
    ¬ ((⊤ : AbstractSimplicialComplex (Fin 4)).skeleton 2).IsFlag := by
  rw [isFlag_iff_cliqueFree_four_and_isNClique_three_mem
    (fun _ hσ ↦ card_le_three_of_mem_skeleton_two ⊤ hσ)]
  rintro ⟨hfree, _⟩
  refine hfree Finset.univ ?_
  rw [oneSkeleton_skeleton_two_top_fin_four]
  exact ⟨SimpleGraph.IsClique.top _, by simp⟩

end Witnesses
end AbstractSimplicialComplex

namespace SimpleGraph
section CycleFourWitnesses

/-- The `4`-cycle graph `cycleGraph 4` on `Fin 4` does not have chordal four-cycles. -/
theorem not_hasChordalFourCycles_cycleGraph_four :
    ¬ (cycleGraph 4).HasChordalFourCycles := by
  intro h
  have hdiag := h (v₀ := (0 : Fin 4)) (v₁ := 1) (v₂ := 2) (v₃ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert hdiag; decide

/-- Every face of `(cycleGraph 4).cliqueComplex` has cardinality at most `2` (dimension at most
`1`), since `cycleGraph 4` is triangle-free. -/
theorem card_le_two_of_mem_cliqueComplex_cycleGraph_four {σ : Finset (Fin 4)}
    (hσ : σ ∈ (cycleGraph 4).cliqueComplex) : σ.card ≤ 2 := by
  rw [mem_cliqueComplex_iff] at hσ; revert σ hσ; decide

/-- The Whitney clique complex of `cycleGraph 4` is a flag complex. -/
theorem isFlag_cliqueComplex_cycleGraph_four : (cycleGraph 4).cliqueComplex.IsFlag :=
  isFlag_cliqueComplex (cycleGraph 4)

/-- The Whitney clique complex of `cycleGraph 4` is not flag-no-square. -/
theorem not_isFlagNoSquare_cliqueComplex_cycleGraph_four :
    ¬ (cycleGraph 4).cliqueComplex.IsFlagNoSquare := by
  rw [AbstractSimplicialComplex.isFlagNoSquare_cliqueComplex_iff]
  exact not_hasChordalFourCycles_cycleGraph_four

/-- Positive non-vacuity witness: there exists a simple graph on `Fin 4` with chordal
four-cycles. -/
theorem exists_hasChordalFourCycles_fin_four :
    ∃ G : SimpleGraph (Fin 4), G.HasChordalFourCycles := ⟨⊤, hasChordalFourCycles_top⟩

/-- Negative non-tautology witness: there exists a simple graph on `Fin 4` without chordal
four-cycles. -/
theorem exists_not_hasChordalFourCycles_fin_four :
    ∃ G : SimpleGraph (Fin 4), ¬ G.HasChordalFourCycles :=
  ⟨cycleGraph 4, not_hasChordalFourCycles_cycleGraph_four⟩

end CycleFourWitnesses
end SimpleGraph

namespace AbstractSimplicialComplex
section SeparationWitnesses

/-- Positive non-vacuity witness: there exists a flag-no-square abstract simplicial complex on
`Fin 4`. -/
theorem exists_isFlagNoSquare_fin_four :
    ∃ K : AbstractSimplicialComplex (Fin 4), K.IsFlagNoSquare := ⟨⊤, isFlagNoSquare_top⟩

/-- Separation witness: there exists an abstract simplicial complex on `Fin 4` that is a flag
complex but not flag-no-square. -/
theorem exists_isFlag_and_not_isFlagNoSquare_fin_four :
    ∃ K : AbstractSimplicialComplex (Fin 4), K.IsFlag ∧ ¬ K.IsFlagNoSquare :=
  ⟨(SimpleGraph.cycleGraph 4).cliqueComplex,
    SimpleGraph.isFlag_cliqueComplex_cycleGraph_four,
    SimpleGraph.not_isFlagNoSquare_cliqueComplex_cycleGraph_four⟩

end SeparationWitnesses
end AbstractSimplicialComplex
