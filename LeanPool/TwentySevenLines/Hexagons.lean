/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.DoubleSixes
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The hexagons of skew triples

Two skew triples are *skew-joined* when they are disjoint and their union is a six (six pairwise
skew lines). They are *opposite* when every line of one meets every line of the other.

## Main results

* `component_iso_hexagon`, `card_hexagons`: the graph `tripleGraph` on the `720` skew triples, two
  triples adjacent when skew-joined, is a disjoint union of `120` hexagons (`6`-cycles);
* `opposite_iff_antipodal`: two skew triples are opposite if and only if they are antipodal
  vertices of a hexagon, and every skew triple has exactly one opposite;
* `skewMatched_iff_distance_two`: two skew triples are skew-matched (each line of one is skew to
  exactly one line of the other) if and only if they lie at distance two in a hexagon;
* `skewTo_eq_union_skewJoined`: the six lines skew to every line of a skew triple `τ` are the
  union of the two triples skew-joined to `τ`, and these are skew-matched;
* `matchedOrEq_triangles`: "equal or skew-matched" is an equivalence relation on the skew
  triples with classes of three elements, `240` of them, and a hexagon is the union of two
  opposite classes.

## Implementation notes

The automorphisms are transitive on skew triples, so every skew triple is the vertex `0` of the
image `hex h` of one explicit hexagon `hexT`, given by
`a₀a₁a₂, c₃₄c₃₅c₄₅, b₀b₁b₂, b₃b₄b₅, c₀₁c₀₂c₁₂, a₃a₄a₅`; the kernel checks the relations between
the vertices of `hexT`, and they are moved by automorphisms.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines


/-- Two sets of lines are skew-joined when they are disjoint and their union is
pairwise skew. -/
def SkewJoined (τ σ : Finset (Fin 27)) : Prop :=
  Disjoint τ σ ∧ ∀ x ∈ τ ∪ σ, ∀ y ∈ τ ∪ σ, ¬ meetGraph.Adj x y

/-- Two sets of lines are opposite when every line of one meets every line of the other. -/
def Opposite (τ σ : Finset (Fin 27)) : Prop := ∀ x ∈ τ, ∀ y ∈ σ, meetGraph.Adj x y

theorem SkewJoined.symm {τ σ : Finset (Fin 27)} (h : SkewJoined τ σ) : SkewJoined σ τ :=
  ⟨h.1.symm, by rw [Finset.union_comm]; exact h.2⟩

theorem SkewJoined.image {τ σ : Finset (Fin 27)} (h : SkewJoined τ σ) (f : meetGraph ≃g meetGraph) :
    SkewJoined (τ.image f) (σ.image f) := by
  refine ⟨(Finset.disjoint_image f.injective).2 h.1, ?_⟩
  rw [← Finset.image_union]
  simp only [Finset.forall_mem_image, f.map_adj_iff]
  exact h.2

theorem Opposite.image {τ σ : Finset (Fin 27)} (h : Opposite τ σ) (f : meetGraph ≃g meetGraph) :
    Opposite (τ.image f) (σ.image f) := by
  unfold Opposite
  simp only [Finset.forall_mem_image, f.map_adj_iff]
  exact h

/-- Two skew triples are skew-joined if and only if they are disjoint and their union is a
six. -/
theorem skewJoined_iff_six {τ σ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) (hσ : σ ∈ skewTriples) :
    SkewJoined τ σ ↔ Disjoint τ σ ∧ τ ∪ σ ∈ sixes := by
  rw [mem_skewTriples] at hτ hσ
  rw [mem_sixes]
  exact ⟨fun h => ⟨h.1, by rw [Finset.card_union_of_disjoint h.1, hτ.1, hσ.1], h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

/-- Six skew triples: `a₀a₁a₂`, `c₃₄c₃₅c₄₅`, `b₀b₁b₂`, `b₃b₄b₅`, `c₀₁c₀₂c₁₂`, `a₃a₄a₅`, in the order
of a hexagon. -/
def hexT : Fin 6 → Finset (Fin 27) :=
  ![{0, 1, 2}, {24, 25, 26}, {6, 7, 8}, {9, 10, 11}, {12, 13, 17}, {3, 4, 5}]

theorem hexT_mem : ∀ i, hexT i ∈ skewTriples := by
  simp only [mem_skewTriples]
  decide +kernel

theorem hexT_inj : Function.Injective hexT := by
  decide +kernel

theorem hexT_skewJoined : ∀ i, skewExtensions (hexT i) = {hexT (i + 1), hexT (i + 5)} := by
  decide +kernel

theorem hexT_opposite : ∀ i, levelSet 3 (hexT i) = hexT (i + 3) := by
  decide +kernel

theorem hexT_matched : ∀ i,
    (((levelSet 2 (hexT i)).powersetCard 3).filter fun σ => SkewMatchedB (hexT i) σ) =
    {hexT (i + 2), hexT (i + 4)} := by
  decide +kernel

/-- The hexagon `hexT` moved by an automorphism. -/
def hex (h : meetGraph ≃g meetGraph) (i : Fin 6) : Finset (Fin 27) := (hexT i).image h

theorem hex_mem (h : meetGraph ≃g meetGraph) (i : Fin 6) : hex h i ∈ skewTriples :=
  image_mem_skewTriples h (hexT_mem i)

theorem hex_inj (h : meetGraph ≃g meetGraph) : Function.Injective (hex h) := fun _ _ e =>
  hexT_inj (Finset.image_injective h.injective e)

theorem exists_hex {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) : ∃ h, τ = hex h 0 :=
  exists_iso_skewTriple hτ

theorem hexT_skewJoined_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ skewTriples) :
    SkewJoined (hexT i) σ ↔ σ = hexT (i + 1) ∨ σ = hexT (i + 5) := by
  have e : σ ∈ skewExtensions (hexT i) ↔ σ = hexT (i + 1) ∨ σ = hexT (i + 5) := by
    rw [hexT_skewJoined, Finset.mem_insert, Finset.mem_singleton]
  rw [← e]
  constructor
  · intro h
    rw [skewExtensions, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun x hx => ?_, (mem_skewTriples.1 hσ).1⟩, (mem_skewTriples.1 hσ).2⟩
    rw [skewTo, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun hx' => Finset.disjoint_left.1 h.1 hx' hx, fun y hy =>
      h.2 x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy)⟩
  · intro h
    obtain ⟨-, hdis, hst, hss⟩ := mem_skewExtensions h
    refine ⟨hdis, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact (mem_skewTriples.1 (hexT_mem i)).2 x hx y hy
    · exact fun h => hst y hy x hx h.symm
    · exact hst x hx y hy
    · exact hss x hx y hy

theorem opposite_iff {τ σ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) (hσ : σ ∈ skewTriples) (h3 :
    (levelSet 3 τ).card = 3) : Opposite τ σ ↔ σ = levelSet 3 τ := by
  constructor
  · intro h
    refine Finset.eq_of_subset_of_card_le (fun y hy => mem_levelSet.2 ⟨fun hy' =>
      meetGraph.irrefl (h y hy' y hy), ?_⟩) (by rw [h3, (mem_skewTriples.1 hσ).1])
    rw [Finset.filter_true_of_mem fun x hx => (h x hx y hy).symm, (mem_skewTriples.1 hτ).1]
  · rintro rfl x hx y hy
    have h := (mem_levelSet.1 hy).2
    rw [← (mem_skewTriples.1 hτ).1, Finset.card_filter_eq_iff] at h
    exact (h x hx).symm

theorem hexT_opposite_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ skewTriples) :
    Opposite (hexT i) σ ↔ σ = hexT (i + 3) := by
  rw [opposite_iff (hexT_mem i) hσ
    (by rw [hexT_opposite]; exact (mem_skewTriples.1 (hexT_mem _)).1), hexT_opposite]

theorem hexT_matched_iff (i : Fin 6) {σ : Finset (Fin 27)} (hσ : σ ∈ skewTriples) :
    SkewMatched meetGraph (hexT i) σ ↔ σ = hexT (i + 2) ∨ σ = hexT (i + 4) := by
  rw [← Finset.mem_singleton (a := hexT (i + 4)), ← Finset.mem_insert, ← hexT_matched,
    Finset.mem_filter, Finset.mem_powersetCard, skewMatched_iff]
  refine ⟨fun h => ⟨⟨fun y hy => mem_levelSet.2 ⟨fun hy' => Finset.disjoint_left.1 h.1 hy' hy, ?_⟩,
    (mem_skewTriples.1 hσ).1⟩, h⟩, fun h => h.2⟩
  have h1 := h.2.2.2.2 y hy
  have h2 := Finset.card_filter_add_card_filter_not (s := hexT i) (fun x => ¬ meetGraph.Adj x y)
  rw [h1, (mem_skewTriples.1 (hexT_mem i)).1] at h2
  simp only [not_not] at h2
  simp only [meetGraph.adj_comm y]
  omega

theorem hex_rel {R : Finset (Fin 27) → Finset (Fin 27) → Prop}
    (hR : ∀ (f : meetGraph ≃g meetGraph) τ σ, R τ σ → R (τ.image f) (σ.image f))
    {i j k : Fin 6}
    (h0 : ∀ {σ}, σ ∈ skewTriples → (R (hexT i) σ ↔ σ = hexT j ∨ σ = hexT k))
    (h : meetGraph ≃g meetGraph)
    {σ : Finset (Fin 27)} (hσ : σ ∈ skewTriples) :
    R (hex h i) σ ↔ σ = hex h j ∨ σ = hex h k := by
  have e : ∀ l, σ = hex h l ↔ σ.image h.symm = hexT l := fun l =>
    ⟨fun e => by rw [e, hex, image_symm], fun e => by rw [hex, ← e, symm_image]⟩
  rw [e, e, ← h0 (image_mem_skewTriples h.symm hσ)]
  constructor
  · intro hr
    have := hR h.symm _ _ hr
    rwa [hex, image_symm] at this
  · intro hr
    have := hR h _ _ hr
    rwa [symm_image] at this

theorem skewJoined_hex (h : meetGraph ≃g meetGraph) (i : Fin 6) {σ : Finset (Fin 27)}
    (hσ : σ ∈ skewTriples) :
    SkewJoined (hex h i) σ ↔ σ = hex h (i + 1) ∨ σ = hex h (i + 5) :=
  hex_rel (fun f _ _ hl => hl.image f) (hexT_skewJoined_iff i) h hσ

theorem opposite_hex (h : meetGraph ≃g meetGraph) (i : Fin 6) {σ : Finset (Fin 27)}
    (hσ : σ ∈ skewTriples) :
    Opposite (hex h i) σ ↔ σ = hex h (i + 3) :=
  (hex_rel (fun f _ _ hl => hl.image f)
    (fun {_} hs => (hexT_opposite_iff i hs).trans (or_self_iff).symm) h hσ).trans or_self_iff

theorem matched_hex (h : meetGraph ≃g meetGraph) (i : Fin 6) {σ : Finset (Fin 27)}
    (hσ : σ ∈ skewTriples) :
    SkewMatched meetGraph (hex h i) σ ↔ σ = hex h (i + 2) ∨ σ = hex h (i + 4) :=
  hex_rel (fun f _ _ hl => hl.image f) (hexT_matched_iff i) h hσ

/-- The graph on the skew triples, two triples adjacent when skew-joined. -/
def tripleGraph : SimpleGraph {τ // τ ∈ skewTriples} where
  Adj τ σ := SkewJoined τ.val σ.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun ⟨τ, hτ⟩ h => by
    have h0 : τ = ∅ := (Finset.disjoint_self_iff_empty _).1 h.1
    have := (mem_skewTriples.1 hτ).1
    rw [h0] at this
    exact absurd this (by decide)⟩

theorem cycle6_adj : ∀ i j : Fin 6, (SimpleGraph.cycleGraph 6).Adj i j ↔ j = i + 1 ∨ j = i + 5 := by
  decide

/-- The hexagon `hex h` as an embedding of the `6`-cycle in the graph of skew triples. -/
def hexE (h : meetGraph ≃g meetGraph) : SimpleGraph.cycleGraph 6 ↪g tripleGraph where
  toFun i := ⟨hex h i, hex_mem h i⟩
  inj' _ _ e := hex_inj h (Subtype.ext_iff.1 e)
  map_rel_iff' {i j} := by
    change SkewJoined (hex h i) (hex h j) ↔ _
    rw [skewJoined_hex h i (hex_mem h j), cycle6_adj, (hex_inj h).eq_iff, (hex_inj h).eq_iff]

theorem exists_hexE (τ : {τ // τ ∈ skewTriples}) : ∃ h, τ = hexE h 0 := by
  obtain ⟨τ, hτ⟩ := τ
  obtain ⟨h, hh⟩ := exists_hex hτ
  exact ⟨h, Subtype.ext hh⟩

theorem reachable_hex (h : meetGraph ≃g meetGraph) (i : Fin 6) (σ : {τ // τ ∈ skewTriples}) :
    tripleGraph.Reachable (hexE h i) σ ↔ ∃ j, σ = hexE h j := by
  constructor
  · rintro ⟨w⟩
    suffices H : ∀ {τ σ : {τ // τ ∈ skewTriples}}, tripleGraph.Walk τ σ → (∃ i, τ = hexE h i) →
        ∃ j, σ = hexE h j from H w ⟨i, rfl⟩
    intro τ σ w
    induction w with
    | nil => exact fun h => h
    | cons ha _ ih =>
      rintro ⟨k, rfl⟩
      refine ih ?_
      rcases (skewJoined_hex h k (Subtype.property _)).1 ha with e | e
      exacts [⟨_, Subtype.ext e⟩, ⟨_, Subtype.ext e⟩]
  · rintro ⟨j, rfl⟩
    exact (SimpleGraph.preconnected_cycleGraph i j).map (hexE h).toHom

/-- **The connected components of the graph of skew triples are hexagons.** -/
theorem component_iso_hexagon (c : tripleGraph.ConnectedComponent) :
    Nonempty (SimpleGraph.cycleGraph 6 ≃g tripleGraph.induce c.supp) := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ τ
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have hr : Set.range (hexE h) = (tripleGraph.connectedComponentMk (hexE h 0)).supp := by
    ext σ
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm, reachable_hex]
    exact ⟨fun ⟨j, e⟩ => ⟨j, e.symm⟩, fun ⟨j, e⟩ => ⟨j, e.symm⟩⟩
  rw [← hr]
  exact ⟨⟨Equiv.ofInjective _ (hexE h).injective, (hexE h).map_adj_iff⟩⟩

/-- **There are `120` hexagons of skew triples.** -/
theorem card_hexagons : Nat.card tripleGraph.ConnectedComponent = 120 := by
  have h : Nat.card {τ // τ ∈ skewTriples} = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_skewTriples]
  have : Fintype tripleGraph.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_congr tripleGraph.verticesEquivSigmaConnectedComponent, Nat.card_sigma,
    Finset.sum_congr rfl fun c _ => (show Nat.card c.supp = 6 from by
      obtain ⟨e⟩ := component_iso_hexagon c
      rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]),
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card]
  omega

theorem skewMatched_comm {τ σ : Finset (Fin 27)} :
    SkewMatched meetGraph τ σ ↔ SkewMatched meetGraph σ τ :=
  ⟨SkewMatched.symm, SkewMatched.symm⟩

/-- **Opposite skew triples.** Two skew triples are opposite if and only if they are
antipodal vertices of a hexagon of skew triples; every skew triple has exactly one opposite. -/
theorem opposite_iff_antipodal : (∀ τ σ : {τ // τ ∈ skewTriples}, Opposite τ.val σ.val ↔
      ∃ f : SimpleGraph.cycleGraph 6 ↪g tripleGraph, f 0 = τ ∧ f 3 = σ) ∧
    ∀ τ ∈ skewTriples, ∃! σ, σ ∈ skewTriples ∧ Opposite τ σ := by
  constructor
  · intro τ σ
    constructor
    · obtain ⟨h, rfl⟩ := exists_hexE τ
      exact fun ho => ⟨hexE h, rfl, Subtype.ext ((opposite_hex h 0 (Subtype.property _)).1 ho).symm⟩
    · rintro ⟨f, rfl, rfl⟩
      obtain ⟨h, hh⟩ := exists_hexE (f 0)
      have step : ∀ i k, f i = hexE h k → f (i + 1) = hexE h (k + 1) ∨ f (i + 1) = hexE h (k + 5) :=
        fun i k e => by
          have ha : tripleGraph.Adj (f i) (f (i + 1)) :=
            f.map_adj_iff.2 ((cycle6_adj _ _).2 (Or.inl rfl))
          rw [e] at ha
          exact ((skewJoined_hex h k (Subtype.property _)).1 ha).imp Subtype.ext Subtype.ext
      have ne : ∀ i j, i ≠ j → f i ≠ f j := fun i j h e => h (f.injective e)
      have goal : f 3 = hexE h 3 := by
        rcases step 0 0 hh with h1 | h1
        · have h2 := (step 1 1 h1).resolve_right fun e => ne 2 0 (by decide) (e.trans hh.symm)
          exact (step 2 2 h2).resolve_right fun e => ne 3 1 (by decide) (e.trans h1.symm)
        · have h2 := (step 1 5 h1).resolve_left fun e => ne 2 0 (by decide) (e.trans hh.symm)
          exact (step 2 4 h2).resolve_left fun e => ne 3 1 (by decide) (e.trans h1.symm)
      rw [hh, goal]
      exact (opposite_hex h 0 (hex_mem h 3)).2 rfl
  · intro τ hτ
    obtain ⟨h, rfl⟩ := exists_hex hτ
    exact ⟨hex h 3, ⟨hex_mem h 3, (opposite_hex h 0 (hex_mem h 3)).2 rfl⟩,
      fun σ hσ => (opposite_hex h 0 hσ.1).1 hσ.2⟩

theorem fin6_a : ∀ j : Fin 6, j = 2 ∨ j = 4 →
    ¬ 0 = j ∧ ¬ (j = 0 + 1 ∨ j = 0 + 5) ∧ ¬ j = 0 + 3 := by
  decide

theorem fin6_b : ∀ j : Fin 6, ¬ 0 = j ∧ ¬ (j = 0 + 1 ∨ j = 0 + 5) ∧ ¬ j = 0 + 3 →
    j = 0 + 2 ∨ j = 0 + 4 := by
  decide

/-- **Skew-matched triples.** Two skew triples are skew-matched if and only if they lie in one
hexagon and are neither equal, nor skew-joined, nor opposite; equivalently, if and only if they are
distinct and some skew triple is skew-joined to both. -/
theorem skewMatched_iff_distance_two (τ σ : {τ // τ ∈ skewTriples}) :
    (SkewMatched meetGraph τ.val σ.val ↔ tripleGraph.Reachable τ σ ∧ τ ≠ σ ∧
      ¬ SkewJoined τ.val σ.val ∧
      ¬ Opposite τ.val σ.val) ∧
    (SkewMatched meetGraph τ.val σ.val ↔
      τ ≠ σ ∧ ∃ ρ, tripleGraph.Adj ρ τ ∧ tripleGraph.Adj ρ σ) := by
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have hb := matched_hex h 0 σ.property
  have hl := skewJoined_hex h 0 σ.property
  have ho := opposite_hex h 0 σ.property
  change (SkewMatched meetGraph (hex h 0) σ.val ↔
      _ ∧ _ ∧ ¬ SkewJoined (hex h 0) σ.val ∧ ¬ Opposite (hex h 0) σ.val) ∧
    (SkewMatched meetGraph (hex h 0) σ.val ↔ _)
  have hE : ∀ {i j}, hexE h i = hexE h j ↔ i = j := (hexE h).injective.eq_iff
  constructor
  · rw [reachable_hex, hb, hl, ho]
    constructor
    · intro e
      have : ∃ j, σ = hexE h j ∧ (j = 2 ∨ j = 4) :=
        e.elim (fun e => ⟨_, Subtype.ext e, Or.inl rfl⟩) fun e => ⟨_, Subtype.ext e, Or.inr rfl⟩
      obtain ⟨j, rfl, hj⟩ := this
      refine ⟨⟨j, rfl⟩, ?_⟩
      change _ ≠ _ ∧ ¬ (hex h j = _ ∨ hex h j = _) ∧ ¬ hex h j = _
      rw [ne_eq, hE, (hex_inj h).eq_iff, (hex_inj h).eq_iff, (hex_inj h).eq_iff]
      exact fin6_a j hj
    · rintro ⟨⟨j, rfl⟩, hn⟩
      change _ ≠ _ ∧ ¬ (hex h j = _ ∨ hex h j = _) ∧ ¬ hex h j = _ at hn
      change hex h j = _ ∨ hex h j = _
      rw [ne_eq, hE, (hex_inj h).eq_iff, (hex_inj h).eq_iff, (hex_inj h).eq_iff] at hn
      rw [(hex_inj h).eq_iff, (hex_inj h).eq_iff]
      exact fin6_b j hn
  · rw [hb]
    constructor
    · rintro (e | e)
      · obtain rfl : σ = hexE h 2 := Subtype.ext e
        exact ⟨fun e => absurd (hE.1 e) (by decide), hexE h 1, (hexE h).map_adj_iff.2 (by decide),
          (hexE h).map_adj_iff.2 (by decide)⟩
      · obtain rfl : σ = hexE h 4 := Subtype.ext e
        exact ⟨fun e => absurd (hE.1 e) (by decide), hexE h 5, (hexE h).map_adj_iff.2 (by decide),
          (hexE h).map_adj_iff.2 (by decide)⟩
    · rintro ⟨hne, ρ, h1, h2⟩
      have key : ∀ j : Fin 6, tripleGraph.Adj (hexE h j) σ → j = 1 ∨ j = 5 →
          σ.val = hex h (0 + 2) ∨ σ.val = hex h (0 + 4) := by
        intro j hj hj'
        rcases (skewJoined_hex h j σ.property).1 hj with e | e
        · rcases hj' with rfl | rfl
          exacts [Or.inl e, (hne (Subtype.ext e).symm).elim]
        · rcases hj' with rfl | rfl
          exacts [(hne (Subtype.ext e).symm).elim, Or.inr e]
      rcases (skewJoined_hex h 0 ρ.property).1 h1.symm with e | e
      · obtain rfl : ρ = hexE h 1 := Subtype.ext e
        exact key 1 h2 (Or.inl rfl)
      · obtain rfl : ρ = hexE h 5 := Subtype.ext e
        exact key 5 h2 (Or.inr rfl)

theorem skewTo_eq (τ : Finset (Fin 27)) : skewTo τ = levelSet 0 τ := by
  refine Finset.filter_congr fun x _ => ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem skewTo_hex (h : meetGraph ≃g meetGraph) (i : Fin 6) :
    skewTo (hex h i) = hex h (i + 1) ∪ hex h (i + 5) := by
  have e : ∀ i, levelSet 0 (hexT i) = hexT (i + 1) ∪ hexT (i + 5) := by
    decide +kernel
  rw [skewTo_eq, hex, levelSet_image, e, Finset.image_union]
  rfl

theorem hex_disj (h : meetGraph ≃g meetGraph) {i j : Fin 6} (hij : i ≠ j) :
    Disjoint (hex h i) (hex h j) := by
  have e : ∀ i j : Fin 6, i ≠ j → Disjoint (hexT i) (hexT j) := by
    decide +kernel
  exact (Finset.disjoint_image h.injective).2 (e i j hij)

/-- **The lines skew to a skew triple.** Let `τ'` and `τ''` be the two skew triples
skew-joined to a skew triple `τ`. Then `skewTo τ = τ' ∪ τ''`, `τ'` and `τ''` are skew-matched, and
the two skew triples skew-matched to `τ` are `skewTo τ'' \ τ`, the opposite of `τ'`, and
`skewTo τ' \ τ`, the opposite of `τ''`. -/
theorem skewTo_eq_union_skewJoined {τ τ' τ'' : Finset (Fin 27)} (hτ : τ ∈ skewTriples)
    (hτ' : τ' ∈ skewTriples)
    (hτ'' : τ'' ∈ skewTriples) (h1 : SkewJoined τ τ') (h2 : SkewJoined τ τ'') (hne : τ' ≠ τ'') :
    skewTo τ = τ' ∪ τ'' ∧ SkewMatched meetGraph τ' τ'' ∧ Opposite τ' (skewTo τ'' \ τ) ∧
      Opposite τ'' (skewTo τ' \ τ) ∧
      ∀ σ ∈ skewTriples, SkewMatched meetGraph τ σ ↔ σ = skewTo τ'' \ τ ∨ σ = skewTo τ' \ τ := by
  obtain ⟨h, rfl⟩ := exists_hex hτ
  have e1 : skewTo (hex h 1) \ hex h 0 = hex h 2 := by
    rw [skewTo_hex, Finset.union_comm]
    exact Finset.union_sdiff_cancel_left (hex_disj h (by decide))
  have e5 : skewTo (hex h 5) \ hex h 0 = hex h 4 := by
    rw [skewTo_hex]
    exact Finset.union_sdiff_cancel_left (hex_disj h (by decide))
  have b15 : SkewMatched meetGraph (hex h 1) (hex h 5) :=
    (matched_hex h 1 (hex_mem h 5)).2 (Or.inr rfl)
  have o1 : Opposite (hex h 1) (hex h 4) := (opposite_hex h 1 (hex_mem h 4)).2 rfl
  have o5 : Opposite (hex h 5) (hex h 2) := (opposite_hex h 5 (hex_mem h 2)).2 rfl
  rcases (skewJoined_hex h 0 hτ').1 h1 with rfl | rfl <;>
    rcases (skewJoined_hex h 0 hτ'').1 h2 with rfl | rfl
  · exact (hne rfl).elim
  · change _ ∧ _ ∧ Opposite (hex h 1) (skewTo (hex h 5) \ hex h 0) ∧
      Opposite (hex h 5) (skewTo (hex h 1) \ hex h 0) ∧ ∀ σ ∈ skewTriples, _ ↔
        σ = skewTo (hex h 5) \ hex h 0 ∨ σ = skewTo (hex h 1) \ hex h 0
    rw [e1, e5]
    exact ⟨skewTo_hex h 0, b15, o1, o5, fun σ hσ => (matched_hex h 0 hσ).trans or_comm⟩
  · change _ ∧ _ ∧ Opposite (hex h 5) (skewTo (hex h 1) \ hex h 0) ∧
      Opposite (hex h 1) (skewTo (hex h 5) \ hex h 0) ∧ ∀ σ ∈ skewTriples, _ ↔
        σ = skewTo (hex h 1) \ hex h 0 ∨ σ = skewTo (hex h 5) \ hex h 0
    rw [e1, e5]
    exact ⟨(skewTo_hex h 0).trans (Finset.union_comm _ _), b15.symm, o5, o1,
      fun σ hσ => matched_hex h 0 hσ⟩
  · exact (hne rfl).elim

/-- "Equal or skew-matched", on the skew triples. -/
def matchedOrEq (τ σ : {τ // τ ∈ skewTriples}) : Prop := τ = σ ∨ SkewMatched meetGraph τ.val σ.val

theorem matchedOrEq_hex (h : meetGraph ≃g meetGraph) (i : Fin 6) (σ : {τ // τ ∈ skewTriples}) :
    matchedOrEq (hexE h i) σ ↔ ∃ j : Fin 6, σ = hexE h j ∧ j.val % 2 = i.val % 2 := by
  have fa : ∀ i j : Fin 6, j.val % 2 = i.val % 2 → i = j ∨ j = i + 2 ∨ j = i + 4 := by decide
  have fb : ∀ i : Fin 6, (i + 2).val % 2 = i.val % 2 ∧ (i + 4).val % 2 = i.val % 2 := by decide
  constructor
  · rintro (rfl | hb)
    · exact ⟨i, rfl, rfl⟩
    · rcases (matched_hex h i σ.property).1 hb with e | e
      exacts [⟨_, Subtype.ext e, (fb i).1⟩, ⟨_, Subtype.ext e, (fb i).2⟩]
  · rintro ⟨j, rfl, hj⟩
    rcases fa i j hj with rfl | hj
    · exact Or.inl rfl
    · exact Or.inr ((matched_hex h i (hex_mem h j)).2 (hj.imp (congrArg _) (congrArg _)))

theorem matchedOrEq_equivalence : Equivalence matchedOrEq where
  refl _ := Or.inl rfl
  symm h := h.imp Eq.symm SkewMatched.symm
  trans {τ σ ρ} h1 h2 := by
    obtain ⟨h, rfl⟩ := exists_hexE τ
    obtain ⟨j, rfl, hj⟩ := (matchedOrEq_hex h 0 σ).1 h1
    obtain ⟨k, rfl, hk⟩ := (matchedOrEq_hex h j ρ).1 h2
    exact (matchedOrEq_hex h 0 _).2 ⟨k, rfl, hk.trans hj⟩

/-- The setoid of "equal or skew-matched" skew triples. -/
def matchedSetoid : Setoid {τ // τ ∈ skewTriples} := ⟨matchedOrEq, matchedOrEq_equivalence⟩

theorem card_matchedOrEq (τ : {τ // τ ∈ skewTriples}) : Nat.card {σ // matchedOrEq τ σ} = 3 := by
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have e : {j : Fin 6 // j.val % 2 = (0 : Fin 6).val % 2} ≃ {σ // matchedOrEq (hexE h 0) σ} :=
    Equiv.ofBijective (fun j => ⟨hexE h j.val, (matchedOrEq_hex h 0 _).2 ⟨j.val, rfl, j.property⟩⟩)
      ⟨fun j k e => Subtype.ext ((hexE h).injective (Subtype.ext_iff.1 e)), fun ⟨σ, hσ⟩ => by
        obtain ⟨j, rfl, hj⟩ := (matchedOrEq_hex h 0 σ).1 hσ
        exact ⟨⟨j, hj⟩, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- **Triangles of skew-matched triples.** "Equal or skew-matched" is an equivalence relation
on the skew triples with classes of three elements, `240` in number. Passing to the opposite triples
carries skew-matched triples to skew-matched triples and no class to itself, and the hexagon of a
triple is the union of its class and of the class of its opposite. -/
theorem matchedOrEq_triangles : Equivalence matchedOrEq ∧
    (∀ τ, Nat.card {σ // matchedOrEq τ σ} = 3) ∧
    Nat.card (Quotient matchedSetoid) = 240 ∧
    ∀ τ τ' : {τ // τ ∈ skewTriples}, Opposite τ.val τ'.val → ¬ matchedOrEq τ τ' ∧
      (∀ σ σ' : {τ // τ ∈ skewTriples}, Opposite σ.val σ'.val → matchedOrEq τ σ →
        matchedOrEq τ' σ') ∧
      ∀ σ, tripleGraph.Reachable τ σ ↔ matchedOrEq τ σ ∨ matchedOrEq τ' σ := by
  refine ⟨matchedOrEq_equivalence, card_matchedOrEq, ?_, ?_⟩
  · have h : Nat.card {τ // τ ∈ skewTriples} = 720 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_skewTriples]
    have : Fintype (Quotient matchedSetoid) := Fintype.ofFinite _
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk matchedSetoid)), Nat.card_sigma,
      Finset.sum_congr rfl fun q _ =>
        (show Nat.card {τ // Quotient.mk matchedSetoid τ = q} = 3 from by
        induction q using Quotient.ind with | _ τ
        rw [← card_matchedOrEq τ]
        refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
        exact Quotient.eq.trans ⟨matchedOrEq_equivalence.symm, matchedOrEq_equivalence.symm⟩),
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    rw [Nat.card_eq_fintype_card]
    omega
  · intro τ τ' ho
    obtain ⟨h, rfl⟩ := exists_hexE τ
    obtain rfl : τ' = hexE h 3 := Subtype.ext ((opposite_hex h 0 τ'.property).1 ho)
    have inj : ∀ {i j}, hexE h i = hexE h j → i = j := fun e => (hexE h).injective e
    refine ⟨fun hb => ?_, fun σ σ' ho' hb => ?_, fun σ => ?_⟩
    · obtain ⟨j, hj, hj'⟩ := (matchedOrEq_hex h 0 _).1 hb
      rw [← inj hj] at hj'
      exact absurd hj' (by decide)
    · obtain ⟨j, rfl, hj⟩ := (matchedOrEq_hex h 0 σ).1 hb
      obtain rfl : σ' = hexE h (j + 3) := Subtype.ext ((opposite_hex h j σ'.property).1 ho')
      refine (matchedOrEq_hex h 3 _).2 ⟨j + 3, rfl, ?_⟩
      have : ∀ j : Fin 6, j.val % 2 = (0 : Fin 6).val % 2 →
          (j + 3).val % 2 = (3 : Fin 6).val % 2 := by decide
      exact this j hj
    · rw [reachable_hex, matchedOrEq_hex, matchedOrEq_hex]
      constructor
      · rintro ⟨j, rfl⟩
        have : ∀ j : Fin 6, j.val % 2 = (0 : Fin 6).val % 2 ∨ j.val % 2 = (3 : Fin 6).val % 2 := by
          decide
        exact (this j).imp (fun h => ⟨j, rfl, h⟩) fun h => ⟨j, rfl, h⟩
      · rintro (⟨j, rfl, -⟩ | ⟨j, rfl, -⟩) <;> exact ⟨j, rfl⟩

end LeanPool.TwentySevenLines
