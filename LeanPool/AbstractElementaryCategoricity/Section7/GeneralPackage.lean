/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.PackageClauses
public import LeanPool.AbstractElementaryCategoricity.Section7.Results
public import LeanPool.AbstractElementaryCategoricity.Section6.DescentRetractionTied
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralVocabulary
public import LeanPool.AbstractElementaryCategoricity.Section7.ClosureLevelT
public import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclass
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPresentationF
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPrimeness
public import LeanPool.AbstractElementaryCategoricity.Section6.FreshStripGeneral

/-!
# Sections 6.15–7.13: scope of the proved package (`fid_67_general_package`)

This board entry covers the twelve numbered declarations below and `general_levelClosure`,
each with its own hypotheses and tail. It is not a theorem giving all twelve paper results
for an arbitrary `W` on one common tail.

* **Arbitrary shape and working scheme.** Under `CategoricalUnbounded K` and Convention 5.3,
  `general_levelClosure` gives an unbounded closure tail inside the supplied subclass `T5`.
  Proposition 6.15 uses a natural presentation of `W.template` on admissible orders; 6.16
  gives approximate retractions, and 6.17 gives tied descent across levels. In Section 7,
  7.2 gives isolation through restriction, 7.3 uses an untied free marginal in its
  dichotomy, and 7.6 descends a fragment pushed from the smaller base, all with same-level
  hosts. These are not the stronger tied or arbitrary-fragment versions.
* **Path A only.** Propositions 7.5 and 7.8, Theorems 7.9 and 7.13, and Lemmas 7.11–7.12
  require `oneVertexShape` and `W = Cl.P.scheme`. The 7.5 wrapper uses ordinary schemes and
  same-level targets; 7.9 allows a realizing target at a larger eligible level. The list
  results use the single-model tied product, continuity and witnessing-chain proofs.

`General.LevelClosure W T5` supplies class-level data `Cl.P` and closure points, not an
identification of `W` with its single-model scheme. The unrestricted calculus and isolation
needed for the derived schemes in Section 8 remain unproved.
-/

@[expose] public section

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- The level closure of the Prop 5.6 scheme, for the eligible subclass `T = P.eligible`: the data
  `P`
itself, with the closure tail `infra78ClosedTail P` (`levelClosure_single_tail`). -/
def levelClosureSingle (P : SingleModelData K) : General.LevelClosure P.scheme P.eligible where
  P := P
  tail_unbounded := fun κ =>
    ⟨_, (infra_78_closedTower_sup_mem P κ).1, (infra_78_closedTower_sup_mem P κ).2.1⟩


/-- The K-level data of Proposition 4.2 (stable diagram `D`), Theorem 2.6 (order presentation `E`)
  and
Proposition 4.8 (placed-testing bound `g`) for a class categorical in unboundedly many cardinals, as
in the proof of Proposition 5.6. -/
noncomputable def singleModelDataOfCategorical (K : AbstractElementaryClass.{u})
    [CategoricalUnbounded K] : SingleModelData K :=
  let D : StableDiagram K := Classical.choice (proposition_4_2 K)
  let hEx := exists_orderPresentation_of_categoricalUnbounded K
  let E : OrderPresentation K := Classical.choose hEx
  let hE := (Classical.choose_spec hEx).1
  let hg := exists_placedTester E D
  ⟨D, Classical.choose hg, E, hE, (Classical.choose_spec hg).2.2⟩

/-- **Level closure from Convention 5.3 (`general_levelClosure`).** Paper (Section 7 preamble): "We
retain the eligible-subclass hypothesis of Convention 5.3; every larger auxiliary sufficiently
closed
level below is chosen in its unbounded refined subclass." Convention 5.3: "The input eligible class
S
must contain a fixed definable unbounded subclass T closed under suprema of strictly increasing
countable sequences. ... For a fixed definable bound function, choose successive members of T beyond
all its values on the ordinals below the previous member, and take their countable supremum. This
gives arbitrarily large members of T strictly closed under that bound. ... For a limit-point
refinement ... use {µ ∈ T: sup(T ∩ µ) = µ > 0}." Proof: the K-level data `D, g, E`
(`singleModelDataOfCategorical`) and the tower of `infra_78_closedTowerT_sup_mem`, whose
successive
members are chosen in `T`. No claim that all eligible levels are closure points is made. -/
theorem general_levelClosure [CategoricalUnbounded K] {S : SystemShape.{u}} (W : WorkingScheme K S)
    (_hW : IsWorkingPackage W) (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    Nonempty (General.LevelClosure W T5) :=
  ⟨⟨singleModelDataOfCategorical K, fun κ =>
    ⟨_, (infra_78_closedTowerT_sup_mem (singleModelDataOfCategorical K) T5 hT5.2.1 hT5.2.2 κ).1,
      (infra_78_closedTowerT_sup_mem (singleModelDataOfCategorical K) T5 hT5.2.1 hT5.2.2 κ).2⟩⟩⟩

/-- **General-scheme port (`fid_67_general_package`).** **Proposition 6.15** (Universality of a
  fresh strip),
for a presentation `G = W.template` with the paper's hypotheses (aec.tex 2761): "one may use a
presentation
`G` with the following properties: it has a fixed set of finite-support labels (`fs`); every
presentation
`G(J)` used below, for an order of size `µ`, is an object of `C` at level `µ`; order embeddings give
`C`-arrows; and the diagrams of its term lists are natural ... Assume also that these labels
represent every
element of `G(J)` (`fs.realize_surjective`). Require `µ` to exceed the cardinality of the label set
of `G`
(`hlab`) and to be closed under the bounds below ... Put `A = G(J)`. Insert into `J` a fresh convex
strip of
size `µ` with countably many disjoint convex substrips, each of size `µ`, and denote the resulting
object by
`A⁺`. Then every same-level extension of `A` embeds into `A⁺` over `A`." The object, arrow and
naturality
hypotheses are `General.NaturalPresentation W fs Adm` (`G`), one presentation across the eligible
levels,
natural also between levels as in Definition 5.2(3) (aec.tex 2387); a permitted layout is "a
natural layout
covered by Proposition 6.3" (aec.tex 4818), whose bound "is independent of the eligible level"
(aec.tex 2606),
and `T` is closed under `G`'s testing function ("For a different fixed natural layout, use its
testing
function in the same formula"); the extension is `f : A → B` permitted, and the
embedding `g : B → A⁺` is permitted with `g ∘ f = G(emb)` (through the identifications `G.e`).
Definition 5.2(2)
supplies these hypotheses only for well-orders (for `G = F` and padded orders by Lemma 5.4); the
Lean
`IsWorkingPackage` does not, so they are carried as `G`. "every presentation G(J) used below, for
an order
of size µ, is an object" is `G.Adm`: `G` is an object at the orders `J` with `Adm J`, a class
closed under
same-size enlargement (`adm_mono`: the enlargements `J*`, amalgams, tower stages and `J⁺ ⊇ J` used
below).
The orders used are `J` (`Fact (Adm J)`: "Put A = G(J)") and, in the proof (aec.tex 4828: "The
subpresentation
E(S ∪ V) is a strong submodel of E(J) and has cardinality µ ... Saturation for bounded K-diagrams
in E(S ∪ V)
therefore realizes the joint diagram"), `S ∪ V` for bounded `S` and each substrip `V` (`hVadm`).
For `G = F`,
`Adm` is padding (Lemma 5.4: "We call such an order padded"), and aec.tex 3345 constructs the
strips with padded
orders ("We may take J, Z, and a further order W, to be padded dense orders"). Proof: the `ω`-tower
`infra_615_stripTower_of_strip` and
`general_615_tower_exhaust` (steps `general_615_realize_in_substrip`, `general_615_tower_step`). -/
theorem general_proposition_6_15 {S : SystemShape.{u}} (W : WorkingScheme K S)
    (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (fs : W.template.FiniteSupport) {Adm : ∀ (J : Type u) [LinearOrder J], Prop}
    (G : General.NaturalPresentation W fs Adm) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), (∀ v, #(fs.Lab v) < μ) →
          ∀ (J : Type u) [LinearOrder J] [Nonempty J] [Fact (Adm J)] (hJ : #J = μ)
          (Jplus : Type u) [LinearOrder Jplus] [Nonempty Jplus] (hJplus : #Jplus = μ)
          (emb : J ↪o Jplus) (strip : Set Jplus) (V : ℕ → Set Jplus),
          IsConvexRegion strip → #strip = μ →
          (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip) →
          Pairwise (Function.onFun Disjoint V) →
          Set.range emb ∪ strip = Set.univ → Disjoint (Set.range emb) strip →
          (∀ n (S0 : Set Jplus), #S0 < μ → Adm ↥(S0 ∪ V n)) →
          haveI : Fact (Adm Jplus) := ⟨G.adm_mono J Jplus Fact.out emb (hJplus.trans hJ.symm)⟩
          ∀ (B : W.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K S (W.asSystem (Tail.mem hT hμ) (G.pres (Tail.mem hT hμ) J hJ))
              (W.asSystem (Tail.mem hT hμ) B)),
            W.permitted (X := G.pres (Tail.mem hT hμ) J hJ) (Y := B) f →
            ∃ g : SystemArrow K S (W.asSystem (Tail.mem hT hμ) B)
                (W.asSystem (Tail.mem hT hμ) (G.pres (Tail.mem hT hμ) Jplus hJplus)),
              W.permitted (X := B) (Y := G.pres (Tail.mem hT hμ) Jplus hJplus) g ∧
              ∀ v x, g.onVertex v (f.onVertex v (G.e (Tail.mem hT hμ) J hJ v x)) =
                G.e (Tail.mem hT hμ) Jplus hJplus v ((W.template.onOrder emb).onVertex v x) := by
  obtain ⟨C⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨g, hg⟩ := General.general_lemma_6_5_testing hW.core C fs G
  obtain ⟨T, hT, hTC, hTg⟩ := General.general_tail_closed_under hT5 C g
  refine ⟨T, hT, fun μ hμ => (hTC hμ).1, ?_⟩
  intro μ hμ hlab J _ _ _ hJ Jplus _ _ hJplus emb strip V hstrip hscard hV hVd hcover hdisj
    hVadm B f hf
  obtain ⟨Tw, hTw, hfr⟩ := infra_615_stripTower_of_strip J hJ Jplus emb strip V hJplus hstrip
    hscard hV
    hVd hcover hdisj
  subst hTw
  -- the tower stages contain `J` and have its cardinality
  have : ∀ n, Fact (Adm ↥(Tw.X n)) := fun n =>
    ⟨G.adm_mono J _ Fact.out (Tw.bse n) ((Tw.card n).trans Tw.card_base.symm)⟩
  -- each substrip `V n` is an order used: `G(∅ ∪ V n)` (aec.tex 4828) and `adm_mono`
  have hfresh : ∀ n, Adm ↥(Tw.X (n + 1) \ Tw.X n) := fun n => by
    rw [hfr n]
    refine G.adm_mono ↥(∅ ∪ V n) ↥(V n) (hVadm n ∅ (by
      rw [← hJ]; simpa using pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero J))) ?_ ?_
    · exact OrderEmbedding.ofStrictMono (fun x => ⟨x.val, by simpa using x.property⟩)
        (fun _ _ h => h)
    · simp
  have : Fact (Adm Jplus) := ⟨G.adm_mono J Jplus Fact.out Tw.emb (hJplus.trans hJ.symm)⟩
  exact General.general_615_tower_exhaust hW.core C (hTC hμ) (hTg μ hμ).1 hlab
    G (hg (Tail.mem hT hμ)) (hTg μ hμ).2 Tw hfresh hJplus f hf

/-- Embed a single fiber into its prescribed block of a lexicographic sum. -/
def retFiberIn {ι β : Type*} [LinearOrder ι] [LinearOrder β] (i : ι) :
    β ↪o (ι ×ₗ β) :=
  OrderEmbedding.ofStrictMono (fun b => toLex (i, b))
    (fun _ _ h => Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩))

theorem retFiberIn_convex {ι β : Type*} [LinearOrder ι] [LinearOrder β]
    (i : ι) {C : Set β} (hC : IsConvexRegion C) : IsConvexRegion (retFiberIn i '' C) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨j, c⟩ hac hcb
  have hij : i = j := le_antisymm (Prod.Lex.monotone_fst _ _ hac) (Prod.Lex.monotone_fst _ _ hcb)
  subst j
  exact ⟨c, hC a ha b hb c ((retFiberIn i).le_iff_le.mp hac) ((retFiberIn i).le_iff_le.mp hcb), rfl⟩

/-- In `RetWell μ`, deleting a single outer block leaves exactly the base of a fresh strip.
The countably many substrips are the inner fibers of that block. -/
theorem retWell_strips {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (i : lvlOrder μ) :
    ∃ (strip : Set (RetWell μ)) (V : ℕ → Set (RetWell μ)),
      IsConvexRegion strip ∧ #strip = μ ∧
      (∀ n, IsConvexRegion (V n) ∧ #(V n) = μ ∧ V n ⊆ strip) ∧
      Pairwise (Function.onFun Disjoint V) ∧
      Set.range (OrderEmbedding.subtype (· ∈ missedBlocks μ i)) ∪ strip = Set.univ ∧
      Disjoint (Set.range (OrderEmbedding.subtype (· ∈ missedBlocks μ i))) strip := by
  let e : RetFiber μ ↪o RetWell μ := retFiberIn i
  let d (n : ℕ) : lvlOrder μ ↪o RetFiber μ := retFiberIn n
  refine ⟨e '' Set.univ, fun n => e '' (d n '' Set.univ),
    retFiberIn_convex i (by simp [IsConvexRegion]),
    by rw [mk_image_eq e.injective, mk_univ, freshOrder_card hμ], ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨retFiberIn_convex i (retFiberIn_convex n (by simp [IsConvexRegion])), ?_,
      Set.image_mono (Set.subset_univ _)⟩
    rw [mk_image_eq e.injective, mk_image_eq (d n).injective, mk_univ, mk_lvlOrder hμ]
  · intro m n hmn
    apply (Set.disjoint_image_iff e.injective).mpr
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, hab⟩
    exact hmn (congrArg (fun x : RetFiber μ => (ofLex x).1) hab).symm
  · apply Set.eq_univ_of_forall
    rintro ⟨j, z⟩
    by_cases h : j = i
    · subst j
      exact Or.inr ⟨z, Set.mem_univ _, rfl⟩
    · exact Or.inl ⟨⟨_, h⟩, rfl⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨z, _, hz⟩
    exact x.property (congrArg blockOf hz).symm

theorem ret_padded (J : Type u) [LinearOrder J] [WellFoundedLT J] : IsPadded J :=
  ⟨⟨Set.univ, mk_univ, subtype_wf_of_isWF (Set.isWF_univ_iff.2 wellFounded_lt)⟩⟩

/-- The strip tail supplies both amalgamation and approximate retractions at the *same*
levels. Two arbitrary unbounded tails need not intersect. Public for Section 8 ports that
compose Galois types via `General.isolation_trans`. -/
theorem retAmalgamationTail {S : SystemShape.{u}} (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T), General.AmalgamationAt W (Tail.mem hT hμ) ∧
      ∀ (A B : W.Object μ (Tail.mem hT hμ))
        (incl : SystemArrow K S
          (W.asSystem (Tail.mem hT hμ) A)
          (W.asSystem (Tail.mem hT hμ) B)),
        W.permitted (X := A) (Y := B) incl →
        Nonempty (ApproximateRetraction K S W
          (Tail.mem hT hμ) A B incl) := by
  classical
  obtain ⟨fs, ⟨G⟩⟩ := General.general_presentationData_F W hW
  obtain ⟨T, hT, hT5', hstrip⟩ := general_proposition_6_15 W hW T5 hT5 fs G
  let T' : Set Cardinal.{u} := {μ | μ ∈ T ∧ General.labelSup fs < μ}
  have hT' : Tail W.eligible T' := by
    refine ⟨fun _ h => hT.mem h.1, fun κ => ?_⟩
    obtain ⟨μ, hle, hμ⟩ := hT.2 (max κ (Order.succ (General.labelSup fs)))
    exact ⟨μ, (le_max_left ..).trans hle, hμ,
      (Order.lt_succ _).trans_le ((le_max_right ..).trans hle)⟩
  refine ⟨T', hT', fun _ h => hT5' h.1, ?_⟩
  intro μ hμ
  have hel := hT'.mem hμ
  have hμinf := W.eligible_infinite μ hel
  have := S.vertexFinite
  have hlab (v : S.Vertex) : #(fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hμ.2
  have hR := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  let P := G.pres hel (RetWell μ) hR
  have h0 : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  -- The same strip is universal for every extension of its complement.
  let cut (i : lvlOrder μ) := missedBlocks μ i
  let inc (i : lvlOrder μ) := OrderEmbedding.subtype (· ∈ cut i)
  have hcut (i : lvlOrder μ) : #(cut i) = μ := compl_card hμinf i
  have ne (i : lvlOrder μ) : Nonempty ↥(cut i) :=
    mk_ne_zero_iff.mp (by rw [hcut]; exact (aleph0_pos.trans_le hμinf).ne')
  have pad (i : lvlOrder μ) : Fact (IsPadded ↥(cut i)) := ⟨ret_padded _⟩
  have embed (i : lvlOrder μ) :
    ∀ (B : W.Object μ hel) (f : SystemArrow K S (W.asSystem hel (G.pres hel ↥(cut i) (hcut i)))
        (W.asSystem hel B)), W.permitted _ _ f →
      ∃ g : SystemArrow K S (W.asSystem hel B) (W.asSystem hel P), W.permitted _ _ g ∧
        ∀ v x, g.onVertex v (f.onVertex v (G.e hel ↥(cut i) (hcut i) v x)) =
          G.e hel (RetWell μ) hR v ((W.template.onOrder (inc i)).onVertex v x) := by
    obtain ⟨strip, V, hs, hsc, hV, hd, hc, hds⟩ := retWell_strips hμinf i
    exact hstrip μ hμ.1 hlab ↥(cut i) (hcut i) (RetWell μ) hR (inc i) strip V hs hsc hV hd
      hc hds (fun _ _ _ => ret_padded _)
  constructor
  · intro A B D f g hf hg
    let i := Classical.arbitrary (lvlOrder μ)
    let U := G.pres hel ↥(cut i) (hcut i)
    obtain ⟨φ, hφ, -⟩ := (W.diagram_iso U A _ _ h0).1 (W.diagram_empty U A)
    have hp := W.structural_iso U A φ hφ
    obtain ⟨l, hl, hlf⟩ := embed i B (φ.comp f) (W.comp _ _ hp hf)
    obtain ⟨r, hr, hrg⟩ := embed i D (φ.comp g) (W.comp _ _ hp hg)
    refine ⟨P, l, r, hl, hr, SystemArrow.ext (fun v => ?_)⟩
    ext x
    obtain ⟨y, rfl⟩ := (W.isStructIso_bijective U A φ hφ v).surjective x
    obtain ⟨z, rfl⟩ := (G.e hel ↥(cut i) (hcut i) v).surjective y
    exact (hlf v z).trans (hrg v z).symm
  intro A B incl hincl
  obtain ⟨ψ, hψ, -⟩ := (W.diagram_iso P A _ _ h0).1 (W.diagram_empty P A)
  let val (v : S.Vertex) (t : SupportTerm (fs.Lab v) (fs.arity v) (RetWell μ)) :=
    ψ.onVertex v (G.e hel (RetWell μ) hR v (fs.realize v t))
  -- The retraction for `i` fixes the realization of every term supported off block `i`.
  have one (i : lvlOrder μ) : ∃ r : SystemArrow K S (W.asSystem hel B) (W.asSystem hel A),
      W.permitted (X := B) (Y := A) r ∧
      ∀ v t, termSupport t ⊆ missedBlocks μ i →
        r.onVertex v (incl.onVertex v (val v t)) = val v t := by
    let C := cut i
    let emb := inc i
    have hC := hcut i
    obtain ⟨j, hj, hjv⟩ := G.arrow hel hel ↥C (RetWell μ) emb hC hR
    let f := SystemArrow.comp j (SystemArrow.comp ψ incl)
    have hf := W.comp j (SystemArrow.comp ψ incl) hj
      (W.comp ψ incl (W.structural_iso P A ψ hψ) hincl)
    obtain ⟨g, hg, hfix⟩ := embed i B f hf
    refine ⟨SystemArrow.comp g ψ, W.comp g ψ hg (W.structural_iso P A ψ hψ), ?_⟩
    intro v t ht
    let y := fs.realize v (t.restrict C ht)
    have hy : (W.template.onOrder emb).onVertex v y = fs.realize v t := by
      rw [show y = fs.realize v (t.restrict C ht) from rfl, fs.realize_map]
      exact congrArg (fs.realize v) (t.along_restrict C ht)
    have hjy := hjv v y
    rw [hy] at hjy
    have h := hfix v y
    change g.onVertex v (incl.onVertex v (ψ.onVertex v (j.onVertex v (G.e hel ↥C hC v y)))) = _ at h
    rw [hjy, hy] at h
    exact congrArg (ψ.onVertex v) h
  choose r hr hfix using one
  refine ⟨⟨lvlOrder μ, mk_lvlOrder hμinf, r, hr, ?_⟩⟩
  intro a
  obtain ⟨x, hx⟩ := (W.isStructIso_bijective P A ψ hψ a.1).surjective a.2
  obtain ⟨t, ht⟩ := fs.realize_surjective a.1 ((G.e hel (RetWell μ) hR a.1).symm x)
  have hva : val a.1 t = a.2 := by simp [val, ht, hx]
  change Set.Finite {i | (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}
  apply (Set.finite_range (fun k => blockOf (t.pos k))).subset
  intro i hi
  by_contra hmiss
  have hs : termSupport t ⊆ missedBlocks μ i := by
    rintro _ ⟨k, rfl⟩ hk
    exact hmiss ⟨k, hk⟩
  exact hi (by simpa only [hva] using hfix i a.1 t hs)

/-- **Corollary 6.16** (Approximate retractions). At a closed level, for same-level
`A ≤ B` there is a family of permitted arrows `B → A`, indexed by the level, such that
each occurrence of `A` is moved only finitely often. Present `A` on `RetWell μ` and
apply Proposition 6.15 over the complement of each block. -/
theorem general_corollary_6_16 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (A B : W.Object μ (Tail.mem hT hμ))
        (incl : SystemArrow K S
          (W.asSystem (Tail.mem hT hμ) A)
          (W.asSystem (Tail.mem hT hμ) B)),
        W.permitted (X := A) (Y := B) incl →
          Nonempty (ApproximateRetraction K S W (Tail.mem hT hμ) A B incl) := by
  obtain ⟨T, hT, hsub, h⟩ := retAmalgamationTail W hW T5 hT5
  exact ⟨T, hT, hsub, fun μ hμ => (h μ hμ).2⟩

/-- Move a query over a bounded list in the smaller base. The same move works for
every row embedded in that list. -/
theorem retMoveRows {S : SystemShape.{u}} {W : WorkingScheme K S}
    (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}} (C : General.LevelClosure W T5)
    {ν μ : Cardinal.{u}} (hνC : ν ∈ C.tail) (hν0 : ℵ₀ < ν) (hνμ : ν ≤ μ)
    {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible} {A' : W.Object ν hν} {A : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A') (W.asSystem hμ A))
    (hf : W.permitted (X := A') (Y := A) f) {α β δ : Type u}
    (xs : α → Occurrence K S (W.asSystem hν A')) (Z : β → Occurrence K S (W.asSystem hμ A))
    (hx : #α < ν) (hZ : #β < ν) :
    ∃ Z1 : β → Occurrence K S (W.asSystem hν A'), ∀ row : δ ↪ α,
      W.DiagramEq (X := A') (Y := A) (seqJoint (fun j => xs (row j)) Z1)
        (seqJoint (fun j => f.mapOcc (xs (row j))) Z) := by
  let base := fun a => f.mapOcc (xs a)
  obtain ⟨zs, hleft, hdiag⟩ := General.general_615_saturated_in_object hW.core C hνC hν0 A' A
    xs base (seqJoint base Z) hx hZ (fun _ => rfl)
    (W.diagram_preserved A' A f hf xs hx (hx.trans_le hνμ))
  refine ⟨fun b => zs (.inr b), fun row => ?_⟩
  have h := W.diagramEq_precomp A' A _ _ (Sum.map row id)
    (Sum.map_injective.mpr ⟨row.injective, Function.injective_id⟩) hdiag
  convert h using 1
  · funext j; cases j with
    | inl a => exact (hleft (row a)).symm
    | inr b => rfl
  · funext j; cases j <;> rfl

/-- **Lemma 6.17 at one pair of levels.** The body of `general_lemma_6_17` for a fixed level
closure `C` and a lower level `ν` in `testingClosed C Order.succ` (the class of
`General.general_tail_closed_under`), so that callers can use it on an eligible subclass. -/
theorem general_lemma_6_17_at {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : General.LevelClosure W T5) {μ ν : Cardinal.{u}} {hμe : μ ∈ W.eligible}
    {hνe : ν ∈ W.eligible} (hνC : ν ∈ testingClosed C Order.succ)
    (A : W.Object μ hμe) (U : W.Object μ hμe) (A' : W.Object ν hνe) (U' : W.Object ν hνe)
    (toA : SystemArrow K S (W.asSystem _ A') (W.asSystem _ A))
    (toU : SystemArrow K S (W.asSystem _ U') (W.asSystem _ U))
    (incl : SystemArrow K S (W.asSystem _ A) (W.asSystem _ U))
    (incl' : SystemArrow K S (W.asSystem _ A') (W.asSystem _ U'))
    (hνμ : ν ≤ μ)
    (htoA : W.permitted (X := A') (Y := A) toA)
    (htoU : W.permitted (X := U') (Y := U) toU)
    (hincl : W.permitted (X := A) (Y := U) incl)
    (hincl' : W.permitted (X := A') (Y := U') incl')
    (hsq : ∀ v, (incl.onVertex v).comp (toA.onVertex v) =
      (toU.onVertex v).comp (incl'.onVertex v))
    {ι : Type u} (r : ι → SystemArrow K S (W.asSystem _ U) (W.asSystem _ A))
    (hι : #ι = ν) (hr : ∀ i, W.permitted (X := U) (Y := A) (r i))
    (halmost : ∀ a : Occurrence K S (W.asSystem _ A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2})
    (himg : ∀ v i (x : ((W.asSystem _ U').obj v).carrier),
      ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x))
    {dIdx : Type u} (d : dIdx → Occurrence K S (W.asSystem _ U')) (hd : #dIdx < ν) :
    General.IsTiedFreeMixed toA (asTuple incl' hincl' d)
      (asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩))
      (Equiv.refl dIdx) := by
  classical
  intro seq β Z Z0 hlong hβτ hβν hmove
  have hν0 := hνC.2.1
  let χ := #β + ℵ₀
  have hχ0 : ℵ₀ ≤ χ := le_add_self
  have hχν : χ < ν := add_lt_of_lt hν0.le hβν hν0
  have hκν := hνC.2.2 χ hχ0 hχν
  obtain ⟨κ, hκ, e, -⟩ := infra_617_pick_subindex hι hκν.le
  -- Pull the images of the short tuple back into A'; no restriction arrow on all of U' is needed.
  let I (k : κ) (j : dIdx) : Occurrence K S (W.asSystem _ A') :=
    ⟨(d j).1, (himg (d j).1 (e k) (d j).2).choose⟩
  have hI (k : κ) (j : dIdx) :
      toA.mapOcc (I k j) = (r (e k)).mapOcc (toU.mapOcc (d j)) :=
    congrArg (Sigma.mk (d j).1) (himg (d j).1 (e k) (d j).2).choose_spec
  let xs : (seq.κIndex × dIdx) ⊕ (κ × dIdx) → Occurrence K S (W.asSystem _ A') :=
    Sum.elim (fun p => seq.family p.1 p.2) (fun p => I p.1 p.2)
  have hxs : #((seq.κIndex × dIdx) ⊕ (κ × dIdx)) < ν := by
    rw [mk_sum, lift_id, lift_id]
    apply add_lt_of_lt hν0.le seq.concat_bounded
    rw [mk_prod, lift_id, lift_id, hκ]
    exact mul_lt_of_lt hν0.le hκν hd
  obtain ⟨Z1, hrows⟩ := retMoveRows (δ := dIdx) hW C hνC.1 hν0 hνμ toA htoA xs Z hxs hβν
  let p := asTuple incl' hincl' d
  -- A single approximation copy is good at both lower queries.
  let exc (Y : β → Occurrence K S (W.asSystem _ A')) : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := U') (Y := A') (typeJoint (p := p) Y) (seqJoint (seq.family i) Y)}
  obtain ⟨i, hi0, hi1⟩ := infra_78_exists_outside_two (exc Z0) (exc Z1) hχ0
    (seq.few_exceptions Z0 hβτ) (seq.few_exceptions Z1 hβτ) ((add_le_add hβτ le_rfl).trans_lt hlong)
  simp only [exc, Set.mem_ofPred_eq, not_not] at hi0 hi1
  have M := hrows ⟨fun j => .inl (i, j), by intro _ _ h; simpa using h⟩
  have lower := W.diagram_trans _ _ _ _ _ _ hi0 (hmove i)
  have lower := W.diagram_trans _ _ _ _ _ _ lower (W.diagram_symm _ _ _ _ M)
  have lower := W.diagram_trans _ _ _ _ _ _ lower (W.diagram_symm _ _ _ _ hi1)
  -- A single retraction fixes both Z and the push of Z1: each query has at most χ bad indices.
  let bad (Y : β → Occurrence K S (W.asSystem _ A)) : Set κ :=
    ⋃ b, {k | (r (e k)).onVertex (Y b).1 (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}
  have hbad (Y : β → Occurrence K S (W.asSystem _ A)) : #(bad Y) ≤ χ := by
    apply (mk_iUnion_le _).trans
    refine (mul_le_mul' (self_le_add_right _ _) (ciSup_le' fun b => ?_)).trans (mul_eq_self hχ0).le
    apply le_trans _ hχ0
    let F := {k : κ // (r (e k)).onVertex (Y b).1 (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}
    have := halmost (Y b)
    have : Finite F := Finite.of_injective
      (fun k : F => (⟨e k.val, k.property⟩ : {j : ι // (r j).onVertex (Y b).1
        (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
    exact (mk_lt_aleph0 F).le
  obtain ⟨k, hk, hk1⟩ := infra_78_exists_outside_two (bad Z) (bad (toA.mapOcc ∘ Z1))
    hχ0 (hbad _) (hbad _) (hκ ▸ Order.lt_succ χ)
  have fix {Y : β → Occurrence K S (W.asSystem _ A)} (hy : k ∉ bad Y) (b : β) :
      (r (e k)).mapOcc (incl.mapOcc (Y b)) = Y b := by
    apply congrArg (Sigma.mk (Y b).1)
    exact not_not.mp fun h => hy (Set.mem_iUnion.mpr ⟨b, h⟩)
  have sq (x : Occurrence K S (W.asSystem _ A')) :
      toU.mapOcc (incl'.mapOcc x) = incl.mapOcc (toA.mapOcc x) :=
    congrArg (Sigma.mk x.1) (DFunLike.congr_fun (hsq x.1) x.2).symm
  have hlen : #(dIdx ⊕ β) < ν := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hν0.le hd hβν
  have hlenμ := hlen.trans_le hνμ
  -- In A the retracted actual tuple is the push of I k, for either query.
  have L := W.diagram_preserved U' A (toU.comp (r (e k))) (W.comp _ _ htoU (hr _))
    (typeJoint (p := p) Z1) hlen hlenμ
  have P := W.diagram_preserved A' A toA htoA (seqJoint (I k) Z1) hlen hlenμ
  have E : W.DiagramEq (X := U') (Y := A') (typeJoint (p := p) Z1) (seqJoint (I k) Z1) := by
    have eqPush : (fun j : dIdx ⊕ β => (toU.comp (r (e k))).mapOcc (typeJoint (p := p) Z1 j)) =
        (fun j => toA.mapOcc (seqJoint (I k) Z1 j)) := by
      funext j; cases j with
      | inl j => exact (hI k j).symm
      | inr b => exact (congrArg (r (e k)).mapOcc (sq (Z1 b))).trans (fix hk1 b)
    exact W.diagram_trans _ _ _ _ _ _ L (W.diagram_symm _ _ _ _ (eqPush.symm ▸ P))
  let q := asTuple incl hincl (toU.mapOcc ∘ d)
  have R : W.DiagramEq (X := U) (Y := A) (typeJoint (p := q) Z)
      (seqJoint (toA.mapOcc ∘ I k) Z) := by
    have H := W.diagram_preserved U A (r (e k)) (hr _) (typeJoint (p := q) Z) hlenμ hlenμ
    convert H using 1
    funext j; cases j with
    | inl j => exact hI k j
    | inr b => exact (fix hk b).symm
  have N := hrows ⟨fun j => .inr (k, j), by intro _ _ h; simpa using h⟩
  have hanch : typeJoint (p := q) Z = General.infra612Anchored (Equiv.refl dIdx) q.incl q.val Z :=
    funext fun j => by cases j <;> rfl
  exact W.diagram_trans _ _ _ _ _ _ lower (W.diagram_trans _ _ _ _ _ _ E
    (W.diagram_trans _ _ _ _ _ _ N (W.diagram_symm _ _ _ _ (hanch ▸ R))))

/-- **General-scheme port (`fid_67_general_package`).** **Lemma 6.17** (Descent through approximate
  retractions). Let `A ≤ U` be objects at an
eligible level `μ` and `A' ≤ U'` objects at an eligible level `ν ≤ μ`, with compatible arrows
`A' ≤ A` and `U' ≤ U`. Suppose there are arrows `(rᵢ : U → A : i < ν)` such that every `a ∈ A`
is fixed for all but finitely many `i`, and `rᵢ[U'] ⊆ A'` for all `i`. Then for every tuple `d`
in `U'` of length less than `ν`, its actual type over `A` is the free lift of `tp(d/A'; U')`.

"Free lift" is tied freeness across levels (`IsTiedFreeMixed toA (tp(d/A'; U')) (tp(d/A; U))`):
on every long approximation sequence of `tp(d/A'; U')` and every bounded query of `A` with a
mixed sequence-move into `A'`, the actual type over `A` answers with the type over `A'`
(the untied `IsFreeLift` is vacuous, `AEC/Audit/FreeFromVacuous.lean`; the old wrapper is
`lemma_6_17_untied`). For each bounded query choose more retractions than its exception
bound, and use saturation to move the query over both the sequence and the retraction images. -/
theorem general_lemma_6_17 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) ν (hν : ν ∈ T)
        (A : W.Object μ (Tail.mem hT hμ)) (U : W.Object μ (Tail.mem hT hμ))
        (A' : W.Object ν (Tail.mem hT hν)) (U' : W.Object ν (Tail.mem hT hν))
        (toA : SystemArrow K S
          (W.asSystem _ A') (W.asSystem _ A))
        (toU : SystemArrow K S
          (W.asSystem _ U') (W.asSystem _ U))
        (incl : SystemArrow K S
          (W.asSystem _ A) (W.asSystem _ U))
        (incl' : SystemArrow K S
          (W.asSystem _ A') (W.asSystem _ U')),
        ν ≤ μ →
        (htoA : W.permitted (X := A') (Y := A) toA) →
        (htoU : W.permitted (X := U') (Y := U) toU) →
        (hincl : W.permitted (X := A) (Y := U) incl) →
        (hincl' : W.permitted (X := A') (Y := U') incl') →
        (∀ v, (incl.onVertex v).comp (toA.onVertex v) =
          (toU.onVertex v).comp (incl'.onVertex v)) →
        ∀ {ι : Type u}
          (r : ι → SystemArrow K S
            (W.asSystem _ U) (W.asSystem _ A)),
          #ι = ν →
          (∀ i, W.permitted (X := U) (Y := A) (r i)) →
          (∀ a : Occurrence K S (W.asSystem _ A),
            Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
          (∀ v i (x : ((W.asSystem _ U').obj v).carrier),
            ∃ y, toA.onVertex v y = (r i).onVertex v (toU.onVertex v x)) →
          ∀ {dIdx : Type u}
            (d : dIdx → Occurrence K S (W.asSystem _ U')),
            #dIdx < ν →
            General.IsTiedFreeMixed toA (asTuple incl' hincl' d)
              (asTuple incl hincl
                (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩))
              (Equiv.refl dIdx) := by
  classical
  obtain ⟨C⟩ := general_levelClosure W hW T5 hT5
  obtain ⟨T, hT, hTC, hclosed⟩ := General.general_tail_closed_under hT5 C Order.succ
  refine ⟨T, hT, fun _ h => (hTC h).1, ?_⟩
  intro μ hμ ν hν A U A' U' toA toU incl incl' hνμ htoA htoU hincl hincl' hsq
    ι r hι hr halmost himg dIdx d hd
  exact general_lemma_6_17_at hW C ⟨hTC hν, hclosed ν hν⟩ A U A' U' toA toU incl incl' hνμ
    htoA htoU hincl hincl' hsq r hι hr halmost himg d hd

/-- **General-scheme port (`fid_67_general_package`).** **Lemma 7.2.** A projection of a relatively
  isolated type is relatively isolated, and if
`q = tp(u,c/A)` is isolated relative to `u` and `q_B` is an extension of `q` over `B` with free
`u`-marginal, then the joint is the free lift of `q`. Competitors over `B` that match the
pushed isolating fragment have the same restriction Galois type as the lift (English uniqueness
through restrictions / Prop 7.3 “extension of `q`”).

Full `IsRelativelyIsolated qB` over `B` needs a tied-free `u`-marginal; see `lemma_7_2_tied`. -/
theorem general_lemma_7_2 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (σ : Cardinal.{u}) (hσ : aleph0 ≤ σ) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (A : W.Object μ (Tail.mem hT hμ))
        (q : TupleOver K S W (Tail.mem hT hμ) A)
        {uIdx c0Idx c1Idx : Type u}
        (e : q.idx ≃ uIdx ⊕ (c0Idx ⊕ c1Idx)),
        q.ν = μ → #q.idx ≤ σ → #q.idx < μ →
        IsRelativelyIsolated q e →
        IsRelativelyIsolated (q.projectUC0 e)
            (projectDecomp (uIdx := uIdx) (c0Idx := c0Idx)) ∧
          ∀ (B : W.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K S
              (W.asSystem (Tail.mem hT hμ) A)
              (W.asSystem (Tail.mem hT hμ) B))
            (hf : W.permitted (X := A) (Y := B) f)
            (qB : TupleOver K S W (Tail.mem hT hμ) B)
            (eB : q.idx ≃ qB.idx),
            qB.ν = μ →
            SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx) →
            IsFreeLift (q.marginal e) (qB.marginal (eB.symm.trans e)) f hf
              (Equiv.refl uIdx) →
            IsFreeLift q qB f hf eB ∧
              ∃ (ι : Type u)
                (Ziso : ι → Occurrence K S
                  (W.asSystem (Tail.mem hT hμ) A)),
                IsIsolatingFragment q e Ziso ∧
                  General.IsRestrictIsolatingFragment f hf qB (eB.symm.trans e)
                    (General.pushParams f Ziso) := by
  obtain ⟨T, hT, hsub, hlevel⟩ :=
    retAmalgamationTail W hW _ (hT5.tail (Order.succ (Order.succ σ)))
  refine ⟨T, hT, fun _ h => (hsub h).1, ?_⟩
  intro μ hμ A q uIdx c₀ c₁ e hq _ hlen hiso
  obtain ⟨β, Z, hZ⟩ := IsIsolatingFragment.of_relativelyIsolated hiso
  refine ⟨IsRelativelyIsolated.of_fragment (General.isolation_project q e Z hZ hq hlen), ?_⟩
  intro B f hf qB eB hB he hm
  obtain ⟨hap, hret⟩ := hlevel μ hμ
  have hσμ := (Order.lt_succ (Order.succ σ)).trans_le (hsub hμ).2
  exact ⟨General.isolation_free hW f hf eB hq hB he (hret A) hσ hσμ hlen, β, Z, hZ,
    General.isolation_restrict hW hap f hf e eB hq hB hlen Z hZ he hm⟩

/-- **General-scheme port (`fid_67_general_package`).** **Proposition 7.5** (Path-A packaging).

English Prop 7.5 on an ordinary scheme at `W = C.P.scheme` and levels in the closure tail
(same-level hosts). Assembly of `general_75_embed` / `general_75_iso` / `general_75_product_free`.
Mixed-level targets remain on `proposition_7_5` / future general leaves. -/
theorem general_proposition_7_5 {K : AbstractElementaryClass.{u}}
    {W : WorkingScheme K oneVertexShape} (hW : IsWorkingPackage W) (hord : IsOrdinaryScheme W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (C : General.LevelClosure W T5) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
    (hPack : W = C.P.scheme) :
    ∃ T, ∃ _hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (_hμT : μ ∈ T) (_hμC : μ ∈ C.tail) (_hμ0 : ℵ₀ < μ) (hμ : μ ∈ C.P.eligible)
        (X Y : C.P.scheme.Object μ hμ)
        (incl : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
          (C.P.scheme.asSystem hμ Y))
        (hincl : C.P.scheme.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
        (b : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y)),
        #bIdx ≤ σ → #bIdx < μ → AllDominated incl hincl bIdx b →
        (∀ (N : C.P.scheme.Object μ hμ)
          (f : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
            (C.P.scheme.asSystem hμ N))
          (hf : C.P.scheme.permitted (X := X) (Y := N) f)
          (b' : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N)),
          SameGaloisType (asTuple incl hincl b) (⟨μ, hμ, N, f, hf, bIdx, b'⟩ :
              TupleOver K oneVertexShape C.P.scheme hμ X)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ g : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ Y)
            (C.P.scheme.asSystem hμ N),
            C.P.scheme.permitted (X := Y) (Y := N) g ∧
            SystemArrow.comp incl g = f ∧
            ∀ i, g.mapOcc (b i) = b' i) ∧
        (∀ (Y₂ : C.P.scheme.Object μ hμ)
          (incl₂ : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
            (C.P.scheme.asSystem hμ Y₂))
          (hincl₂ : C.P.scheme.permitted (X := X) (Y := Y₂) incl₂)
          (b₂ : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y₂)),
          AllDominated incl₂ hincl₂ bIdx b₂ →
          SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ φ : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ Y)
            (C.P.scheme.asSystem hμ Y₂),
            C.P.scheme.IsStructIso (X := Y) (Y := Y₂) φ ∧
            SystemArrow.comp incl φ = incl₂ ∧
            ∀ i, φ.mapOcc (b i) = b₂ i) ∧
        (∀ (_hw : μ ∈ infra75TailSet C.P (infra75Wide C.P σ))
          (x : TupleOver K oneVertexShape C.P.scheme hμ Y), x.ν = μ → #x.idx ≤ σ →
          IsProductTied (x.restrict incl hincl) (infra75MarkOver incl hincl x b)
            (infra75JointOver incl hincl x b) (Equiv.refl _) →
          IsTiedFree incl (x.restrict incl hincl) x (Equiv.refl _)) ∧
        (∀ {xIdx : Type u} (x : xIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y)),
          #xIdx < μ →
          ∀ (N : C.P.scheme.Object μ hμ)
            (f : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
              (C.P.scheme.asSystem hμ N))
            (hf : C.P.scheme.permitted (X := X) (Y := N) f)
            (b' : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N))
            (x' : xIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ N)),
            SameGaloisType (asTuple incl hincl (seqJoint b x))
              (⟨μ, hμ, N, f, hf, bIdx ⊕ xIdx, seqJoint b' x'⟩ :
                TupleOver K oneVertexShape C.P.scheme hμ X)
              (Equiv.refl _) (Equiv.refl _) →
            ∃ g : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ Y)
              (C.P.scheme.asSystem hμ N),
              C.P.scheme.permitted (X := Y) (Y := N) g ∧
              SystemArrow.comp incl g = f ∧
              (∀ i, g.mapOcc (b i) = b' i) ∧
              ∀ j, g.mapOcc (x j) = x' j) ∧
        (∀ {xIdx : Type u} (x : xIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y)),
          #xIdx < μ →
          ∀ (Y₂ : C.P.scheme.Object μ hμ)
            (incl₂ : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ X)
              (C.P.scheme.asSystem hμ Y₂))
            (hincl₂ : C.P.scheme.permitted (X := X) (Y := Y₂) incl₂)
            (b₂ : bIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y₂))
            (x₂ : xIdx → Occurrence K oneVertexShape (C.P.scheme.asSystem hμ Y₂)),
            AllDominated incl₂ hincl₂ bIdx b₂ →
            SameGaloisType (asTuple incl hincl (seqJoint b x)) (asTuple incl₂ hincl₂ (seqJoint b₂
              x₂))
              (Equiv.refl _) (Equiv.refl _) →
            ∃ φ : SystemArrow K oneVertexShape (C.P.scheme.asSystem hμ Y)
              (C.P.scheme.asSystem hμ Y₂),
              C.P.scheme.IsStructIso (X := Y) (Y := Y₂) φ ∧
              SystemArrow.comp incl φ = incl₂ ∧
              (∀ i, φ.mapOcc (b i) = b₂ i) ∧
              ∀ j, φ.mapOcc (x j) = x₂ j) := by
  classical
  obtain ⟨T, hT, hsub⟩ := general_75_closed_tail W hW hord T5 hT5 σ hσ
  refine ⟨T, hT, hsub, ?_⟩
  intro μ hμT hμC hμ0 hμ X Y incl hincl bIdx b hbσ hbμ hAll
  have Hemb :=
    general_75_embed (W := W) hW hord (T5 := T5) (_hT5 := hT5) (C := C) (_hμC := hμC) (hμ0 := hμ0)
      (_hPack := hPack) (hμ := hμ) (X := X) (Y := Y) (incl := incl) hincl b hbμ hAll
  have Hiso :=
    general_75_iso (W := W) hW hord (T5 := T5) (_hT5 := hT5) (C := C) (_hμC := hμC) (hμ0 := hμ0)
      (_hPack := hPack) (hμ := hμ) (X := X) (Y := Y) (incl := incl) hincl b hbμ hAll
  refine ⟨Hemb.1, Hiso.1, ?_, Hemb.2, Hiso.2⟩
  intro hw x hxν hxσ hprod
  exact general_75_product_free (W := W) hW hord (T5 := T5) (_hT5 := hT5) (C := C)
    (_hμC := hμC) (_hμ0 := hμ0) σ hσ (_hPack := hPack) (hμ := hμ) hw
    (incl := incl) hincl b hbσ hbμ hAll x hxν hxσ hprod

/-- **General-scheme port (`fid_67_general_package`).** **Lemma 7.6.** If the free lift of `q_A` is
  isolated relative to `u` by the push of a
list from `A`, then `q_A` is isolated relative to `u` by that list.

For any working scheme and same-level hosts, `General.isolation_descend` identifies the
original list `Z` as the isolating fragment by amalgamating the shared `u`-marginal.
This pushed-fragment statement does not require `W = C.P.scheme`. The English form for
an arbitrary isolating fragment in `B` along a tied-free lift is `lemma_7_6_tied`
for single models (`AEC/Section7/TiedDescent.lean`). -/
theorem general_lemma_7_6 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K] (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (σ : Cardinal.{u}) (_hσ : ℵ₀ ≤ σ) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (A B : W.Object μ (Tail.mem hT hμ))
        (f : SystemArrow K S (W.asSystem _ A) (W.asSystem _ B))
        (hf : W.permitted (X := A) (Y := B) f)
        (qA : TupleOver K S W (Tail.mem hT hμ) A)
        (qB : TupleOver K S W (Tail.mem hT hμ) B)
        (e : qA.idx ≃ qB.idx) {uIdx cIdx : Type u}
        (eA : qA.idx ≃ uIdx ⊕ cIdx),
        qA.ν = μ → qB.ν = μ →
        #qA.idx ≤ σ → #qA.idx < μ →
        IsFreeLift qA qB f hf e →
        IsFreeLift (qA.marginal eA) (qB.marginal (e.symm.trans eA)) f hf
          (Equiv.refl uIdx) →
        (∃ (wIdx : Type u)
          (Z0 : wIdx → Occurrence K S (W.asSystem _ A)),
          IsIsolatingFragment qB (e.symm.trans eA) (General.pushParams f Z0)) →
        IsRelativelyIsolated qA eA := by
  obtain ⟨T, hT, hsub, hlevel⟩ := retAmalgamationTail W hW T5 hT5
  refine ⟨T, hT, hsub, ?_⟩
  rintro μ hμ A B f hf qA qB e uIdx cIdx eA hA hB _ hlen hfree hm ⟨β, Z, hZ⟩
  exact IsRelativelyIsolated.of_fragment
    (General.isolation_descend hW (hlevel μ hμ).1 f hf eA e hA hB hlen hfree.1 hm.1 Z hZ)

/-- A closure point inside an eligible subclass is a Path-A closure point: the same
smaller levels witness the limit-point condition in the larger eligible class. -/
theorem General.closureTail_subset_closedTail {P : SingleModelData K} {T5 : Set Cardinal.{u}}
    (hT5 : T5 ⊆ P.eligible) : General.closureTail P T5 ⊆ infra78ClosedTail P := by
  rintro μ ⟨hμ, hrec, hlim⟩
  refine ⟨hT5 hμ, hrec, fun θ hθ => ?_⟩
  obtain ⟨ℓ, hℓ, hθℓ, hℓμ⟩ := hlim θ hθ
  exact ⟨ℓ, hT5 hℓ, hθℓ, hℓμ⟩

/-- On the single-model scheme, general Definition 7.7 implies its Path-A form.
Use its original witness tail and apply its chain condition to the same stages and cocone. -/
theorem General.SatisfiesContinuityTied.toSingle {P : SingleModelData K} {T5 : Set Cardinal.{u}}
    {C : General.LevelClosure P.scheme T5}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ}
    {p : TupleOver K oneVertexShape P.scheme hμ A} (hp : General.SatisfiesContinuityTied C p)
    (hc : C.tail ⊆ infra78ClosedTail P) :
    AEC.SatisfiesContinuityTied p := by
  obtain ⟨T, hT, -, hsub, h⟩ := hp
  refine ⟨T, hT, hsub.trans hc, ?_⟩
  intro ν hν hμν D
  let D' : General.SameLevelChain P.scheme (hT.mem hν) :=
    ⟨D.δ, D.hlim, D.obj, D.le, D.le_arrow, D.le_comp, D.unionObj, D.toUnion,
      D.toUnion_arrow, D.toUnion_comp, D.joint⟩
  exact h ν hν hμν D'

/-- **Proposition 7.8 (Path-A packaging).** On the single-model scheme `W = Cl.P.scheme`,
the uniform tail is `Cl.tail ⊆ T5`, chosen before the mark and `θ`. For each infinite `θ < μ`
a finite mark, or a mark of size at most `θ` satisfying general Definition 7.7, is realized
in a same-level `U` where every joint with a tuple of length at most `θ` is isolated relative
to the mark. The input type may have a host at another level. Only the scheme is restricted:
the English assertion for arbitrary working schemes still needs the general matrix argument. -/
theorem general_proposition_7_8 {W : WorkingScheme K oneVertexShape} (hW : IsWorkingPackage W)
 (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) (hPack : W = Cl.P.scheme) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ))
        (p : TupleOver K oneVertexShape W (Tail.mem hT hμ) X) (θ : Cardinal.{u}),
        (Finite p.idx → aleph0 ≤ θ → θ < μ →
          ∃ (U : W.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ U))
            (hf : W.permitted (X := X) (Y := U) f)
            (b : p.idx → Occurrence K oneVertexShape (W.asSystem _ U)) (e : p.idx ≃ p.idx),
            SameGaloisType p (asTuple f hf b) e (Equiv.refl p.idx) ∧
            ∀ {cIdx : Type u} (c : cIdx → Occurrence K oneVertexShape (W.asSystem _ U)),
              #cIdx ≤ θ →
              IsRelativelyIsolated (uIdx := p.idx) (cIdx := cIdx)
                (asTuple f hf (seqJoint b c)) (Equiv.refl (p.idx ⊕ cIdx))) ∧
        -- "More generally the assertion holds for a bounded mark b satisfying Definition 7.7,
        -- with |b| ≤ θ."
        (#p.idx ≤ θ → General.SatisfiesContinuityTied Cl p → aleph0 ≤ θ → θ < μ →
          ∃ (U : W.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ U))
            (hf : W.permitted (X := X) (Y := U) f)
            (b : p.idx → Occurrence K oneVertexShape (W.asSystem _ U)),
            SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) ∧
            ∀ {cIdx : Type u} (c : cIdx → Occurrence K oneVertexShape (W.asSystem _ U)),
              #cIdx ≤ θ →
              IsRelativelyIsolated (uIdx := p.idx) (cIdx := cIdx)
                (asTuple f hf (seqJoint b c)) (Equiv.refl (p.idx ⊕ cIdx))) := by
  rcases Cl with ⟨P, hunb⟩
  change W = P.scheme at hPack
  subst W
  have hc := General.closureTail_subset_closedTail (P := P) hT5.1
  refine ⟨General.closureTail P T5, ⟨fun _ h => hT5.1 h.1, hunb⟩, fun _ h => h.1, ?_⟩
  intro μ hμ X p θ
  constructor
  · intro hfin hθ hθμ
    obtain ⟨U, f, hf, b, hb, hi⟩ :=
      infra_78_marginal_general_level P μ (hc hμ) X p θ hfin hθ hθμ
    exact ⟨U, f, hf, b, Equiv.refl _, hb, hi⟩
  · intro hidx hp hθ hθμ
    exact infra_78_general P μ (hc hμ) X p θ hidx (hp.toSingle hc) hθ hθμ

/-- **Theorem 7.9 (Path-A packaging).** On `W = Cl.P.scheme`, every finite marginal and
every bounded marginal satisfying general Definition 7.7 has an all-dominated realization
over its base at each level `μ ∈ Cl.tail`. Any such realization embeds over the base and
the mark into any actual ambient at an eligible `ν ≥ μ`. The input host need not be at `μ`.
The arbitrary-scheme version still needs the isolation, retraction-pair and primeness
arguments; `Cl.P` alone does not identify a working scheme with its single-model scheme. -/
theorem general_theorem_7_9 {W : WorkingScheme K oneVertexShape} (hW : IsWorkingPackage W)
 (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) (hPack : W = Cl.P.scheme) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ))
        (p : TupleOver K oneVertexShape W (Tail.mem hT hμ) X),
        (Finite p.idx →
        (∃ (Y : W.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K oneVertexShape (W.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx)) ∧
        ∀ (Y : W.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K oneVertexShape (W.asSystem _ Y)),
          AllDominated f hf p.idx b →
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) →
          ∀ ν (hν : ν ∈ W.eligible) (N : W.Object ν hν)
            (g : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem hν N))
            (hg : W.permitted (X := X) (Y := N) g)
            (b' : p.idx → Occurrence K oneVertexShape (W.asSystem hν N)),
            μ ≤ ν →
            SameGaloisType p (⟨ν, hν, N, g, hg, p.idx, b'⟩ :
              TupleOver K oneVertexShape W (Tail.mem hT hμ) X)
              (Equiv.refl p.idx) (Equiv.refl p.idx) →
            ∃ h : SystemArrow K oneVertexShape (W.asSystem _ Y) (W.asSystem hν N),
              W.permitted (X := Y) (Y := N) h ∧
              SystemArrow.comp f h = g ∧
              ∀ i, h.mapOcc (b i) = b' i) ∧
        -- "More generally this holds for a bounded marginal satisfying Definition 7.7."
        (#p.idx < μ → General.SatisfiesContinuityTied Cl p →
        (∃ (Y : W.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K oneVertexShape (W.asSystem _ Y)),
          AllDominated f hf p.idx b ∧
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx)) ∧
        ∀ (Y : W.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : p.idx → Occurrence K oneVertexShape (W.asSystem _ Y)),
          AllDominated f hf p.idx b →
          SameGaloisType p (asTuple f hf b) (Equiv.refl p.idx) (Equiv.refl p.idx) →
          ∀ ν (hν : ν ∈ W.eligible) (N : W.Object ν hν)
            (g : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem hν N))
            (hg : W.permitted (X := X) (Y := N) g)
            (b' : p.idx → Occurrence K oneVertexShape (W.asSystem hν N)),
            μ ≤ ν →
            SameGaloisType p (⟨ν, hν, N, g, hg, p.idx, b'⟩ :
              TupleOver K oneVertexShape W (Tail.mem hT hμ) X)
              (Equiv.refl p.idx) (Equiv.refl p.idx) →
            ∃ h : SystemArrow K oneVertexShape (W.asSystem _ Y) (W.asSystem hν N),
              W.permitted (X := Y) (Y := N) h ∧
              SystemArrow.comp f h = g ∧
              ∀ i, h.mapOcc (b i) = b' i) := by
  rcases Cl with ⟨P, hunb⟩
  change W = P.scheme at hPack
  subst W
  have hc := General.closureTail_subset_closedTail (P := P) hT5.1
  refine ⟨General.closureTail P T5, ⟨fun _ h => hT5.1 h.1, hunb⟩, fun _ h => h.1, ?_⟩
  intro μ hμ X p
  have h78 := hc hμ
  -- The recursion clause of 7.8 already gives 6.15 closure on this very tail.
  have h79 : μ ∈ infra78ClosedTail P ∩ infra615Closed P :=
    ⟨h78, h78.1, fun σ hσ hσμ => (h78.2.1 σ hσ hσμ).1.2⟩
  refine ⟨fun hfin => ⟨infra_79_existence_at P ⟨infra_79_tail P, infra_79_retraction_pair P⟩
    h79 X p hfin, ?_⟩, fun hidx hp => ⟨infra_79_existence_general P h79 X p hidx (hp.toSingle
      hc), ?_⟩⟩
  all_goals
    intro Y f hf b hAll hpg ν hν N g hg b' _hμν hN
    have hidx : #p.idx < μ := by
      first | assumption | exact (mk_lt_aleph0 p.idx).trans (P.aleph0_lt h78.1)
    obtain ⟨h, hh, hcomp, hb⟩ := infra_79_primeness_mixed_bounded P h78.1 X p
      (max #p.idx ℵ₀) (le_max_right ..) (max_lt hidx (P.aleph0_lt h78.1)) (le_max_left ..)
      Y f hf b hAll hpg ν hν N g hg b' hN
    exact ⟨h, hh, hcomp, fun i => Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (hb i))⟩

/-- On the single-model scheme the two Definition 7.10 records have the same fields.
In particular this preserves the original marks, coupling and tied free-lift witnesses. -/
def General.TiedListWitnessingChain.toSingle {P : SingleModelData K}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ}
    {L : TupleList P.scheme hμ A} [LinearOrder L.δ] (C : General.TiedListWitnessingChain L) :
    AEC.TiedListWitnessingChain L :=
  { C with }

/-- The reverse record conversion retains the Path-A chain's ambient coupling as well as
its stages, marks and tied free lifts. -/
def General.TiedListWitnessingChain.ofSingle {P : SingleModelData K}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ}
    {L : TupleList P.scheme hμ A} [LinearOrder L.δ] (C : AEC.TiedListWitnessingChain L) :
    General.TiedListWitnessingChain L :=
  { C with }

/-- Every closure point inside the supplied eligible subclass meets both the 7.9
closure requirement and the wider test bound used for the chain recursion. -/
theorem General.closureTail_subset_712_levels {P : SingleModelData K} {T5 : Set Cardinal.{u}}
    (hT5 : T5 ⊆ P.eligible) : General.closureTail P T5 ⊆ infra712Levels P := by
  intro μ hμ
  have h78 := General.closureTail_subset_closedTail hT5 hμ
  have h0 := P.aleph0_lt h78.1
  have hg := (h78.1.1.closed P.g (Set.mem_insert_of_mem _ rfl)).below ℵ₀ le_rfl h0
  exact ⟨h78, ⟨h78.1, fun σ hσ hσμ => (h78.2.1 σ hσ hσμ).1.2⟩,
    add_lt_of_lt h0.le h0 (add_lt_of_lt h0.le hg (P.ls_lt h78.1))⟩

/-- **Lemma 7.11 (Path-A packaging).** On `W = Cl.P.scheme`, let `C` be a tied witnessing
chain with all-dominated increments. At every level of `Cl.tail`, if a finite `x` in an actual
coupling has tied product over `A` with each finite injective selection of marks, then its type
over the terminal stage is tied-free from `A`. The Path-A induction uses tied continuity at
limits and the tied product calculus at successors; these steps are not ported to arbitrary
working schemes by `LevelClosure` alone. -/
theorem general_lemma_7_11 {W : WorkingScheme K oneVertexShape} (hW : IsWorkingPackage W)
 (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) (hPack : W = Cl.P.scheme) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (A : W.Object μ (Tail.mem hT hμ))
        (L : TupleList W (Tail.mem hT hμ) A) [LinearOrder L.δ] [L.FiniteEach] [WellFoundedLT L.δ]
        (C : General.TiedListWitnessingChain L),
        C.AllDominatedIncrement →
        ∀ (x : TupleOver K oneVertexShape W (Tail.mem hT hμ) (C.stage ⊤)),
          Finite x.idx → x.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            General.IsProductTied (x.restrict (C.into ⊤) (C.into_arrow ⊤)) (C.selectionOver x n ix)
              (C.jointWith x n ix) (Equiv.refl _)) →
          General.IsTiedFree (C.into ⊤) (x.restrict (C.into ⊤) (C.into_arrow ⊤)) x (Equiv.refl _)
            := by
  rcases Cl with ⟨P, hunb⟩
  change W = P.scheme at hPack
  subst W
  refine ⟨General.closureTail P T5, ⟨fun _ h => hT5.1 h.1, hunb⟩, fun _ h => h.1, ?_⟩
  intro μ hμ A L _ _ _ C hinc x hfin hxν hprod
  have hel : μ ∈ P.eligible := hT5.1 hμ.1
  have h0 := P.aleph0_lt hel
  have hw := (General.closureTail_subset_712_levels (P := P) hT5.1 hμ).2.2
  refine infra_711_at_level P (infra_711_successor P) hel (hμ.2.1 ℵ₀ le_rfl h0).1
    (Order.succ_le_of_lt h0) (hμ.2.1 _ le_self_add hw).1 (Order.succ_le_of_lt hw)
    A L C.toSingle hinc x hfin hxν ?_
  intro n ix hinj
  -- The two joints read the same occurrences on both sides of the sum index.
  have hval : (C.toSingle.jointWith x n ix).val = (C.jointWith x n ix).val := by
    funext k; cases k <;> rfl
  change IsProductTied _ _ { C.jointWith x n ix with val := (C.toSingle.jointWith x n ix).val } _
  rw [hval]
  exact hprod n ix hinj

/-- On the single-model scheme the two finite-product recursions use the same binary
product, joint witnesses and coordinate equivalences at each successor. -/
theorem General.isFiniteProductTied_iff_single {P : SingleModelData K}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ} (n : ℕ) :
    ∀ (b : Fin n → TupleOver K oneVertexShape P.scheme hμ A) joint E,
      General.IsFiniteProductTied n b joint E ↔ AEC.IsFiniteProductTied n b joint E := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intros
    simp only [General.IsFiniteProductTied, AEC.IsFiniteProductTied, ih]; rfl

/-- On the single-model scheme every finite selection retains its product witness. -/
theorem General.ProductIndependentTied.toSingle {P : SingleModelData K}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible} {A : P.scheme.Object μ hμ}
    {L : TupleList P.scheme hμ A} (h : General.ProductIndependentTied L) :
    AEC.ProductIndependentTied L := by
  intro n ix hi
  obtain ⟨joint, E, hj, he⟩ := h n ix hi
  exact ⟨joint, E, (General.isFiniteProductTied_iff_single n _ _ _).mp hj, he⟩

/-- **Lemma 7.12 (Path-A packaging).** On `W = Cl.P.scheme` use `Cl.tail ⊆ T5` for both
clauses. (1) Every product-independent well-ordered list of finite tuples with `|δ| ≤ μ`
has a tied chain with all-dominated increments, coupled to the given list in one ambient.
(2) For two witnessed lists of bounded individual tuples, each of total length `≤ μ`,
agreement of successive marginals gives a single amalgam of the whole lists over `A`.
This is uniqueness of the whole type, not of the chain; no index-length bound is needed
in (2). The chain construction and the recursion comparing two chains are Path-A proofs,
not consequences for arbitrary schemes of the closure data alone. -/
theorem general_lemma_7_12 {W : WorkingScheme K oneVertexShape} (hW : IsWorkingPackage W)
 (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) (hPack : W = Cl.P.scheme) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (A : W.Object μ (Tail.mem hT hμ)),
        (∀ (L : TupleList W (Tail.mem hT hμ) A) [LinearOrder L.δ] [L.FiniteEach]
          [WellFoundedLT L.δ],
          #L.δ ≤ μ → General.ProductIndependentTied L →
          ∃ C : General.TiedListWitnessingChain L, C.AllDominatedIncrement) ∧
        (∀ (L L' : TupleList W (Tail.mem hT hμ) A) [LinearOrder L.δ] [WellFoundedLT L.δ]
            [LinearOrder L'.δ] [WellFoundedLT L'.δ]
            (e : L.δ ≃o L'.δ) (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          (∀ i, #(L.indexAt i) < μ) →
          #(Σ i, L.indexAt i) ≤ μ → #(Σ i, L'.indexAt i) ≤ μ →
          Nonempty (General.TiedListWitnessingChain L) →
            Nonempty (General.TiedListWitnessingChain L') →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole
            (Equiv.sigmaCongr e.toEquiv ei) (Equiv.refl _)) := by
  rcases Cl with ⟨P, hunb⟩
  change W = P.scheme at hPack
  subst W
  refine ⟨General.closureTail P T5, ⟨fun _ h => hT5.1 h.1, hunb⟩, fun _ h => h.1, ?_⟩
  intro μ hμ A
  obtain ⟨ht, hc, hw⟩ := General.closureTail_subset_712_levels (P := P) hT5.1 hμ
  have h0 := P.aleph0_lt ht.1
  have hr := infra_712_recursionClosed_of_615 hc le_rfl h0
  constructor
  · intro L _ _ _ hδ hprod
    obtain ⟨C, hC⟩ := lemma_7_12_existence P _ ht hc hr (Order.succ_le_of_lt h0)
      (infra_712_recursionClosed_of_615 hc le_self_add hw) (Order.succ_le_of_lt hw) A L hδ
        hprod.toSingle
    exact ⟨General.TiedListWitnessingChain.ofSingle C, hC⟩
  · rintro L L' _ _ _ _ e ei hb hs hs' ⟨C⟩ ⟨C'⟩ hm
    have hM := infra_712u_marks P _ ⟨ht, hc, hw⟩ A L L' e ei hb hs hs' C.toSingle C'.toSingle hm
    let E := Equiv.sigmaCongr e.toEquiv ei
    have hA : SameGaloisType L.whole C.toSingle.marksWhole E E :=
      infra_612_sameGalois_trans_equiv C.toSingle.marksWhole_sameGalois.symm E
    have h1 := infra_712_trans_level P _ hr _ _ _ rfl rfl rfl hA hM
    exact infra_712_trans_level P _ hr _ _ _ rfl rfl rfl h1 C'.toSingle.marksWhole_sameGalois

/-- **Theorem 7.13 (Path-A packaging).** On `W = Cl.P.scheme` and the tail `Cl.tail ⊆ T5`,
let `L = (bᵢ)_{i<δ}` be a *bounded* (`#(Σ i, idx bᵢ) < μ`)
product-independent (`ProductIndependentTied`) well-ordered list of finite tuples
(`TupleList.FiniteEach`) over `X`.
(1a) Its whole type is determined by the product data on finite sublists: any other such list
with the same marginal types has the same whole type.
(1b) Its tied free lift `q` along `X → B` is product-independent (each finite sublist of `q` has
the tied finite product of the lifted marginals) and is the unique whole type over `B` with the
lifted finite data (any `q'` over `B` whose finite subtuples have the types of those of `q` has
the type of `q`).
The base arrow `f : X → B` in (1b) is assumed `permitted` (a class embedding): the English takes
`B ≥ X` in the class (ruling cycle 93; `IsTiedFree` alone does not imply it).
(2) The marked marginal `tp(b/X)` satisfies Definition 7.7 (`SatisfiesContinuityTied`).
(3) There is an all-dominated object `Y` over `X + b` realizing it, and `Y` embeds over these data
into an actual ambient containing the given list. Both objects and the common ambient are
at `μ`; continuity tests chains at every `ν ≥ μ` on `Cl.tail`, not just at `μ`.
The arbitrary-scheme versions of these statements do not follow from `LevelClosure` alone. -/
theorem general_theorem_7_13 {W : WorkingScheme K oneVertexShape} (hW : IsWorkingPackage W)
 (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (Cl : General.LevelClosure W T5) (hPack : W = Cl.P.scheme) :
    ∃ T, ∃ hT : Tail W.eligible T,
      T ⊆ T5 ∧
      ∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ))
        (L : TupleList W (Tail.mem hT hμ) X) [LinearOrder L.δ] [L.FiniteEach]
        [WellFoundedLT L.δ],
        General.ProductIndependentTied L → #(Σ i, L.indexAt i) < μ →
        -- (1a) uniqueness from finite product data
        (∀ (L' : TupleList W (Tail.mem hT hμ) X) [L'.FiniteEach] (e : L.δ ≃ L'.δ)
            (ei : ∀ i, L.indexAt i ≃ L'.indexAt (e i)),
          General.ProductIndependentTied L' →
          (∀ i, SameGaloisType (L.one i) (L'.one (e i)) (ei i) (Equiv.refl _)) →
          SameGaloisType L.whole L'.whole (Equiv.sigmaCongr e ei) (Equiv.refl _)) ∧
        -- (1b) the tied free lift is product-independent and determined by its finite data
        (∀ (B : W.Object μ (Tail.mem hT hμ))
            (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ B))
            (_hf : W.permitted (X := X) (Y := B) f)
            (q : TupleOver K oneVertexShape W (Tail.mem hT hμ) B)
            (eq : L.whole.idx ≃ q.idx),
          General.IsTiedFree f L.whole q eq → q.ν = μ →
          (∀ (n : ℕ) (ix : Fin n → L.δ), Function.Injective ix →
            ∃ (joint : TupleOver K oneVertexShape W (Tail.mem hT hμ) B)
              (E : (Σ s, ((q.reindex (fun a : L.indexAt (ix s) => eq ⟨ix s, a⟩))).idx) ≃
                joint.idx),
              General.IsFiniteProductTied n (fun s => q.reindex (fun a : L.indexAt (ix s) =>
                eq ⟨ix s, a⟩))
                joint E ∧
              SameGaloisType
                (q.reindex (fun p : Σ s : Fin n, L.indexAt (ix s) => eq ⟨ix p.1, p.2⟩)) joint E
                (Equiv.refl _)) ∧
          ∀ (q' : TupleOver K oneVertexShape W (Tail.mem hT hμ) B) (eq' : q.idx ≃ q'.idx),
            q'.ν = μ →
            (∀ (ι : Type u) [Finite ι] (ix : ι → q.idx), Function.Injective ix →
              SameGaloisType (q.reindex ix) (q'.reindex (fun s => eq' (ix s)))
                (Equiv.refl _) (Equiv.refl _)) →
            SameGaloisType q q' eq' (Equiv.refl _)) ∧
        -- (2) continuity (Definition 7.7, tied)
        General.SatisfiesContinuityTied Cl L.whole ∧
        -- (3) all-dominated realization, embedding into an ambient containing the list
        (∃ (Y : W.Object μ (Tail.mem hT hμ))
          (f : SystemArrow K oneVertexShape (W.asSystem _ X) (W.asSystem _ Y))
          (hf : W.permitted (X := X) (Y := Y) f)
          (b : L.whole.idx → Occurrence K oneVertexShape (W.asSystem _ Y)),
          AllDominated f hf L.whole.idx b ∧
          SameGaloisType L.whole (asTuple f hf b) (Equiv.refl _) (Equiv.refl _) ∧
          ∃ (N : W.Object μ (Tail.mem hT hμ))
            (h : SystemArrow K oneVertexShape (W.asSystem _ L.host)
              (W.asSystem _ N))
            (g : SystemArrow K oneVertexShape (W.asSystem _ Y) (W.asSystem _ N)),
            (∀ v, (g.onVertex v).comp (f.onVertex v) = (h.onVertex v).comp (L.incl.onVertex v)) ∧
            ∀ a, g.mapOcc (b a) = h.mapOcc (L.whole.val a)) := by
  rcases Cl with ⟨P, hunb⟩
  change W = P.scheme at hPack
  subst W
  have hTail : Tail P.eligible (General.closureTail P T5) := ⟨fun _ h => hT5.1 h.1, hunb⟩
  have hc := General.closureTail_subset_712_levels (P := P) hT5.1
  refine ⟨_, hTail, fun _ h => h.1, ?_⟩
  intro μ hμ X L _ _ _ hPI hS
  have hp := hPI.toSingle
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ e ei hPI' hm
    exact infra_713_unique P _ (hc hμ) X L L' e ei hS.le hp hPI'.toSingle hm
  · intro B f hf q e hfree hq
    obtain ⟨hprod, hdet⟩ := infra_713_lift P _ (hc hμ) X L hp hS B f hf q e hfree hq
    refine ⟨?_, hdet⟩
    intro n ix hinj
    obtain ⟨joint, E, hj, he⟩ := hprod n ix hinj
    exact ⟨joint, E, (General.isFiniteProductTied_iff_single n _ _ _).mpr hj, he⟩
  · -- Use the supplied tail for Definition 7.7 as well: an arbitrary witness tail
    -- for single-model continuity need not meet T5 unboundedly.
    -- Definition 7.7's class: the closure-tail levels above `ℵ₀` (a refined eligible subclass,
    -- Convention 5.3; as in `infra_713s_continuity`)
    have hCl : EligibleSubclass T5
        (testingClosed (⟨P, hunb⟩ : General.LevelClosure P.scheme T5) (fun _ => 0)) := by
      refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed _ hT5.2.2 _⟩
      obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under P T5 hT5.2.1 hT5.2.2 (fun _ => 0) κ
      exact ⟨μ, hκ, hcl, h0, hgμ⟩
    refine ⟨_, ⟨fun _ h => hT5.1 (hCl.1 h), hCl.2.1⟩, hCl, fun _ h => h.1, ?_⟩
    intro ν hν hμν D g hg b e hb hfree hst
    let C : SameLevelChain P (hTail.mem hν.1) := { D with }
    rcases eq_or_lt_of_le hμν with rfl | hlt
    · exact infra_713_continuity_same_level P _ (hc hμ) X L hp hS C g hg b e hb hfree hst
    · exact infra_713_continuity_up P _ (hc hμ) X L hp hS ν (hc hν.1) hlt C g hg b e hb hfree hst
  · obtain ⟨Y, f, b, hAll, htp, hcouple⟩ := infra_713_realize P _ (hc hμ) X L hp hS
    exact ⟨Y, f, trivial, b, hAll, htp, hcouple⟩

end AEC
