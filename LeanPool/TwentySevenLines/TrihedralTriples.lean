/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.Hexagons

/-!
# Hexagons, trihedral pairs and their triples

The `120` hexagons of skew triples and the `120` Steiner trihedral pairs correspond to each other:
the nine lines lying in none of the six triples of a hexagon form a trihedral pair. The eighteen
lines outside a trihedral pair split into two more trihedral pairs, so the `120` trihedral pairs
fall into `40` triples of pairwise disjoint trihedral pairs, each a partition of the twenty-seven
lines.

## Main results

* `trihedralPair_of_matched_triangle`, `skewMatched_iff_subset_trihedralPair`: three pairwise
  skew-matched triples form a trihedral pair, and two skew triples are skew-matched exactly when
  they are disjoint and lie in one trihedral pair;
* `hexagon_trihedralPair_correspondence`: the bijection from the hexagons of skew triples to the
  trihedral pairs;
* `reachable_iff_levelSet_one_eq`: the six triples of a hexagon have the same lines meeting exactly
  one of their lines, and only they do;
* `complement_trihedralPair`: the complement of a trihedral pair is the disjoint union of exactly
  two trihedral pairs;
* `card_trihedralTriples`: there are `40` triples of pairwise disjoint trihedral pairs.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines


/-- Three pairwise skew-matched triples are `hex h 0, hex h 2, hex h 4`, for some `h`, in
one of the two orders. -/
theorem exists_hex_triangle {τ₁ τ₂ τ₃ : Finset (Fin 27)}
    (h1 : τ₁ ∈ skewTriples) (h2 : τ₂ ∈ skewTriples) (h3 : τ₃ ∈ skewTriples)
    (h12 : SkewMatched meetGraph τ₁ τ₂) (h13 : SkewMatched meetGraph τ₁ τ₃)
    (h23 : SkewMatched meetGraph τ₂ τ₃) :
    ∃ h, τ₁ = hex h 0 ∧ (τ₂ = hex h 2 ∧ τ₃ = hex h 4 ∨ τ₂ = hex h 4 ∧ τ₃ = hex h 2) := by
  obtain ⟨h, rfl⟩ := exists_hex h1
  have nb : ∀ i, ¬ SkewMatched meetGraph (hex h i) (hex h i) := fun i hb => by
    have ht := (matched_hex h i (hex_mem h i)).1 hb
    rw [(hex_inj h).eq_iff, (hex_inj h).eq_iff] at ht
    clear hb
    revert i
    decide
  refine ⟨h, rfl, ?_⟩
  rcases (matched_hex h 0 h2).1 h12 with rfl | rfl <;>
    rcases (matched_hex h 0 h3).1 h13 with rfl | rfl
  exacts [(nb _ h23).elim, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, (nb _ h23).elim]

theorem hexT_triangle_check : ∀ x ∈ hexT 0, ∀ y ∈ hexT 2, ∀ z ∈ hexT 4,
    ¬ meetGraph.Adj x y → ¬ meetGraph.Adj x z →
    ¬ meetGraph.Adj y z := by
  decide +kernel

/-- Let `τ₁, τ₂, τ₃` be pairwise skew-matched triples. If `y ∈ τ₂` and `z ∈ τ₃` are the lines
skew to `x ∈ τ₁`, then `y` and `z` are skew. -/
theorem not_adj_of_matched_triangle {τ₁ τ₂ τ₃ : Finset (Fin 27)}
    (h1 : τ₁ ∈ skewTriples) (h2 : τ₂ ∈ skewTriples) (h3 : τ₃ ∈ skewTriples)
    (h12 : SkewMatched meetGraph τ₁ τ₂) (h13 : SkewMatched meetGraph τ₁ τ₃)
    (h23 : SkewMatched meetGraph τ₂ τ₃) :
    ∀ x ∈ τ₁, ∀ y ∈ τ₂, ∀ z ∈ τ₃,
      ¬ meetGraph.Adj x y → ¬ meetGraph.Adj x z → ¬ meetGraph.Adj y z := by
  obtain ⟨h, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_hex_triangle h1 h2 h3 h12 h13 h23
  · simp only [hex, Finset.forall_mem_image, h.map_adj_iff]
    exact fun x hx y hy z hz => hexT_triangle_check x hx y hy z hz
  · simp only [hex, Finset.forall_mem_image, h.map_adj_iff]
    exact fun x hx y hy z hz hxy hxz hyz => hexT_triangle_check x hx z hz y hy hxz hxy hyz.symm

theorem trihedralPairOf_hex (h : meetGraph ≃g meetGraph) (i : Fin 6) :
    trihedralPairOf (hex h i) = hex h i ∪ hex h (i + 2) ∪ hex h (i + 4) := by
  have e : ∀ i, trihedralPairOf (hexT i) = hexT i ∪ hexT (i + 2) ∪ hexT (i + 4) := by
    decide +kernel
  rw [hex, trihedralPairOf_image, e, Finset.image_union, Finset.image_union]
  rfl

/-- **Three pairwise skew-matched triples form a trihedral pair.** The union of three pairwise
skew-matched triples is the only trihedral pair containing the first one. -/
theorem trihedralPair_of_matched_triangle {τ₁ τ₂ τ₃ : Finset (Fin 27)}
    (h1 : τ₁ ∈ skewTriples) (h2 : τ₂ ∈ skewTriples) (h3 : τ₃ ∈ skewTriples)
    (h12 : SkewMatched meetGraph τ₁ τ₂) (h13 : SkewMatched meetGraph τ₁ τ₃)
    (h23 : SkewMatched meetGraph τ₂ τ₃) :
    ∀ X, X ∈ trihedralPairs ∧ τ₁ ⊆ X ↔ X = τ₁ ∪ τ₂ ∪ τ₃ := by
  have e : trihedralPairOf τ₁ = τ₁ ∪ τ₂ ∪ τ₃ := by
    obtain ⟨h, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_hex_triangle h1 h2 h3 h12 h13 h23
    · exact trihedralPairOf_hex h 0
    · exact (trihedralPairOf_hex h 0).trans (Finset.union_right_comm _ _ _)
  rw [← e]
  exact subset_trihedralPair_iff τ₁ h1

/-- **Skew-matched triples.** Two skew triples are skew-matched if and only if they are disjoint
and contained in one trihedral pair. -/
theorem skewMatched_iff_subset_trihedralPair {τ σ : Finset (Fin 27)} (hτ : τ ∈ skewTriples)
    (hσ : σ ∈ skewTriples) :
    SkewMatched meetGraph τ σ ↔ Disjoint τ σ ∧ ∃ X ∈ trihedralPairs, τ ⊆ X ∧ σ ⊆ X := by
  constructor
  · intro hb
    refine ⟨hb.disj, trihedralPairOf τ, ((subset_trihedralPair_iff τ hτ _).2 rfl).1,
      ((subset_trihedralPair_iff τ hτ _).2 rfl).2, ?_⟩
    obtain ⟨h, rfl⟩ := exists_hex hτ
    rw [trihedralPairOf_hex]
    rcases (matched_hex h 0 hσ).1 hb with rfl | rfl
    exacts [Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right]
  · rintro ⟨hd, X, hX, hτX, hσX⟩
    obtain rfl := (subset_trihedralPair_iff τ hτ X).1 ⟨hX, hτX⟩
    obtain ⟨h, rfl⟩ := exists_hex hτ
    have hs : σ ⊆ levelSet 2 (hex h 0) := fun x hx =>
      (Finset.mem_union.1 (hσX hx)).resolve_left fun hx' => Finset.disjoint_left.1 hd hx' hx
    have ht : σ.image h.symm ∈ (levelSet 2 baseTriple).powersetCard 3 := by
      refine Finset.mem_powersetCard.2 ⟨?_, (mem_skewTriples.1 (image_mem_skewTriples h.symm hσ)).1⟩
      rw [← image_symm h (levelSet 2 baseTriple), ← levelSet_image]
      exact Finset.image_subset_image hs
    have key : ((levelSet 2 baseTriple).powersetCard 3).filter
        (fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ meetGraph.Adj x y) =
        {hexT 2, hexT 4} := by
      decide +kernel
    have hm : σ.image h.symm ∈ ((levelSet 2 baseTriple).powersetCard 3).filter
        (fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ meetGraph.Adj x y) :=
      Finset.mem_filter.2 ⟨ht, (mem_skewTriples.1 (image_mem_skewTriples h.symm hσ)).2⟩
    rw [key, Finset.mem_insert, Finset.mem_singleton] at hm
    refine (matched_hex h 0 hσ).2 (hm.imp (fun e => ?_) fun e => ?_)
    · rw [← symm_image h σ, e]
      rfl
    · rw [← symm_image h σ, e]
      rfl

/-- The lines lying in none of the skew triples of a hexagon of skew triples. -/
noncomputable def linesOutside (c : tripleGraph.ConnectedComponent) : Finset (Fin 27) := by
  classical exact Finset.univ.filter fun x => ∀ τ ∈ c.supp, x ∉ τ.val

theorem linesOutside_eq (τ : {τ // τ ∈ skewTriples}) :
    linesOutside (tripleGraph.connectedComponentMk τ) = levelSet 1 τ.val := by
  classical
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have e : ∀ x, x ∈ levelSet 1 (hexT 0) ↔ ∀ j, x ∉ hexT j := by
    decide +kernel
  ext x
  obtain ⟨y, rfl⟩ := h.surjective x
  rw [linesOutside, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change _ ↔ h y ∈ levelSet 1 ((hexT 0).image h)
  rw [levelSet_image, h.injective.mem_finset_image, e]
  constructor
  · intro H j hj
    refine H (hexE h j) ?_ (Finset.mem_image_of_mem h hj)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm, reachable_hex]
    exact ⟨j, rfl⟩
  · intro H τ hτ hx
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm, reachable_hex] at hτ
    obtain ⟨j, rfl⟩ := hτ
    exact H j (h.injective.mem_finset_image.1 hx)

/-- The nine lines `cᵢⱼ`, `i ≤ 2 < j`. -/
def pair₀ : Finset (Fin 27) := {14, 15, 16, 18, 19, 20, 21, 22, 23}

theorem pair₀_eq : levelSet 1 baseTriple = pair₀ := by
  decide +kernel

theorem pair₀_mem : pair₀ ∈ trihedralPairs := by
  refine mem_trihedralPairs.2 (isTrihedralPair_of_check ?_)
  decide +kernel

/-- Every trihedral pair contains a skew triple. -/
theorem exists_skewTriple_subset {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) :
    ∃ τ ∈ skewTriples, τ ⊆ X := by
  obtain ⟨e, hadj, rfl⟩ := mem_trihedralPairs.1 hX
  have h0 : ({0, 4, 8} : Finset (Fin 9)) ∈ gridTransversals := by
    decide +kernel
  have := Finset.mem_image_of_mem (Finset.map e) h0
  rw [← skewTriples_in_trihedralPair e hadj, Finset.mem_filter] at this
  exact ⟨_, this⟩

/-- **The automorphisms are transitive on the trihedral pairs.** -/
theorem exists_iso_trihedralPair {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) :
    ∃ h : meetGraph ≃g meetGraph, X = pair₀.image h := by
  have key : ∀ X ∈ trihedralPairs, ∃ h : meetGraph ≃g meetGraph,
      X = (trihedralPairOf baseTriple).image h := fun X hX => by
    obtain ⟨τ, hτ, hs⟩ := exists_skewTriple_subset hX
    obtain ⟨h, rfl⟩ := exists_iso_skewTriple hτ
    exact ⟨h, by rw [← trihedralPairOf_image]; exact (subset_trihedralPair_iff _ hτ X).1 ⟨hX, hs⟩⟩
  obtain ⟨f, hf⟩ := key pair₀ pair₀_mem
  obtain ⟨g, hg⟩ := key X hX
  refine ⟨f.symm.trans g, ?_⟩
  rw [hf, ← image_image', image_symm, hg]

/-- The nine lines meeting exactly one line of a skew triple form a trihedral pair. -/
theorem levelSet_one_mem {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) :
    levelSet 1 τ ∈ trihedralPairs := by
  obtain ⟨h, rfl⟩ := exists_iso_skewTriple hτ
  rw [levelSet_image, pair₀_eq]
  exact mem_trihedralPairs.2 (image_isTrihedralPair h (mem_trihedralPairs.1 pair₀_mem))

/-- **Hexagons and trihedral pairs.** The nine lines lying in none of the skew triples of a
hexagon of skew triples form a trihedral pair, and this is a bijection from the `120` hexagons to
the `120` trihedral pairs. -/
theorem hexagon_trihedralPair_correspondence : (∀ c, linesOutside c ∈ trihedralPairs) ∧
    ∀ X ∈ trihedralPairs, ∃! c, linesOutside c = X := by
  have h1 : ∀ c, linesOutside c ∈ trihedralPairs := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with | _ τ
    rw [linesOutside_eq]
    exact levelSet_one_mem τ.property
  have hs : Function.Surjective fun c => (⟨linesOutside c, h1 c⟩ : {X // X ∈ trihedralPairs}) := by
    rintro ⟨X, hX⟩
    obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
    refine ⟨tripleGraph.connectedComponentMk (hexE h 0), Subtype.ext ?_⟩
    change linesOutside _ = pair₀.image h
    rw [linesOutside_eq]
    change levelSet 1 ((hexT 0).image h) = _
    rw [levelSet_image]
    exact congrArg _ pair₀_eq
  have hb := hs.bijective_of_nat_card_le (by
    rw [card_hexagons, Nat.card_eq_fintype_card, Fintype.card_coe, card_trihedralPairs])
  refine ⟨h1, fun X hX => ?_⟩
  obtain ⟨c, hc⟩ := hs ⟨X, hX⟩
  exact ⟨c, Subtype.ext_iff.1 hc, fun d hd => hb.1 (Subtype.ext (hd.trans (Subtype.ext_iff.1
    hc).symm))⟩

/-- Two skew triples lie in one hexagon if and only if the same nine lines meet exactly one line
of each. -/
theorem reachable_iff_levelSet_one_eq (τ σ : {τ // τ ∈ skewTriples}) :
    tripleGraph.Reachable τ σ ↔ levelSet 1 τ.val = levelSet 1 σ.val := by
  rw [← linesOutside_eq, ← linesOutside_eq, ← SimpleGraph.ConnectedComponent.eq]
  refine ⟨congrArg linesOutside, fun h => ?_⟩
  exact (hexagon_trihedralPair_correspondence.2 _
    (hexagon_trihedralPair_correspondence.1 _)).unique h rfl

/-! ## Three pairwise disjoint trihedral pairs -/

/-- The nine lines `aᵢ, bᵢ, cᵢⱼ`, `i, j ≤ 2`. -/
def pair₁ : Finset (Fin 27) := {0, 1, 2, 6, 7, 8, 12, 13, 17}

/-- The nine lines `aᵢ, bᵢ, cᵢⱼ`, `i, j ≥ 3`. -/
def pair₂ : Finset (Fin 27) := {3, 4, 5, 9, 10, 11, 24, 25, 26}

/-- The number of lines among `a, b, c` that `x` meets. -/
def meetCount (a b c x : Fin 27) : ℕ := (meetB x a).toNat + (meetB x b).toNat + (meetB x c).toNat

theorem meetCount_eq {a b c : Fin 27} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 27) :
    (({a, b, c} : Finset (Fin 27)).filter (meetGraph.Adj x)).card = meetCount a b c x := by
  have e : ∀ y, (if meetGraph.Adj x y then 1 else 0) = (meetB x y).toNat := fun y => by
    by_cases h : meetB x y = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((adj_iff _ _).2 h)), h]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((adj_iff _ _).1 h')),
        Bool.eq_false_iff.2 h]
      rfl
  rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert
    (by simp [hbc]), Finset.sum_singleton, e, e, e, meetCount, add_assoc]

theorem partition_check : ∀ a ∈ pair₁ ∪ pair₂, ∀ b ∈ pair₁ ∪ pair₂, meetB a b = false → a ≠ b →
    ∀ c ∈ pair₁ ∪ pair₂, meetB a c = false → meetB b c = false → a ≠ c → b ≠ c →
      (∃ x ∈ pair₀, meetCount a b c x = 2) ∨ (a ∈ pair₁ ∧ b ∈ pair₁ ∧ c ∈ pair₁) ∨
        (a ∈ pair₂ ∧ b ∈ pair₂ ∧ c ∈ pair₂) := by
  decide +kernel

theorem pair₁₂_mem : pair₁ ∈ trihedralPairs ∧ pair₂ ∈ trihedralPairs := by
  refine ⟨mem_trihedralPairs.2 (isTrihedralPair_of_check ?_),
    mem_trihedralPairs.2 (isTrihedralPair_of_check ?_)⟩ <;>
    decide +kernel

theorem trihedralPair_partition : Disjoint pair₁ pair₂ ∧ Disjoint pair₀ pair₁ ∧
    Disjoint pair₀ pair₂ ∧ pair₀ ∪ (pair₁ ∪ pair₂) = Finset.univ ∧ pair₁ ≠ pair₂ := by
  decide +kernel

/-- The trihedral pairs disjoint from `pair₀` are `pair₁` and
`pair₂`. -/
theorem eq_of_disjoint_pair₀ {Y : Finset (Fin 27)} (hY : Y ∈ trihedralPairs)
    (hd : Disjoint pair₀ Y) :
    Y = pair₁ ∨ Y = pair₂ := by
  obtain ⟨τ, hτ, hs⟩ := exists_skewTriple_subset hY
  have hY' := (subset_trihedralPair_iff τ hτ Y).1 ⟨hY, hs⟩
  obtain ⟨h3, hdis⟩ := mem_skewTriples.1 hτ
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  have hm : ∀ y ∈ Y, y ∈ pair₁ ∪ pair₂ := fun y hy => by
    have := trihedralPair_partition.2.2.2.1.symm ▸ Finset.mem_univ y
    exact (Finset.mem_union.1 this).resolve_left fun h => Finset.disjoint_left.1 hd h hy
  have ha : a ∈ ({a, b, c} : Finset (Fin 27)) := by simp
  have hb : b ∈ ({a, b, c} : Finset (Fin 27)) := by simp
  have hc : c ∈ ({a, b, c} : Finset (Fin 27)) := by simp
  have mf : ∀ {u v}, ¬ meetGraph.Adj u v → meetB u v = false := fun h =>
    Bool.eq_false_iff.2 fun h' => h ((adj_iff _ _).2 h')
  rcases partition_check a (hm a (hs ha)) b (hm b (hs hb)) (mf (hdis a ha b hb)) hab c
    (hm c (hs hc)) (mf (hdis a ha c hc)) (mf (hdis b hb c hc)) hac hbc with ⟨x, hx, hn⟩ | h | h
  · have hxY : x ∉ Y := fun h => Finset.disjoint_left.1 hd hx h
    refine (hxY ?_).elim
    rw [hY']
    refine Finset.mem_union_right _ (mem_levelSet.2 ⟨fun h => hxY (hs h), ?_⟩)
    rw [meetCount_eq hab hac hbc, hn]
  · refine Or.inl (hY'.trans ((subset_trihedralPair_iff _ hτ pair₁).1 ⟨pair₁₂_mem.1, ?_⟩).symm)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact h
  · refine Or.inr (hY'.trans ((subset_trihedralPair_iff _ hτ pair₂).1 ⟨pair₁₂_mem.2, ?_⟩).symm)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact h

/-- **The complement of a trihedral pair.** The eighteen lines outside a trihedral pair contain
exactly two trihedral pairs, and these partition them. -/
theorem complement_trihedralPair {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) :
    ∃ Y₁ ∈ trihedralPairs, ∃ Y₂ ∈ trihedralPairs,
    Y₁ ≠ Y₂ ∧ Disjoint Y₁ Y₂ ∧ Y₁ ∪ Y₂ = Finset.univ \ X ∧
      ∀ Y ∈ trihedralPairs, Y ⊆ Finset.univ \ X ↔ Y = Y₁ ∨ Y = Y₂ := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  have im : ∀ {Y}, Y ∈ trihedralPairs → Y.image h ∈ trihedralPairs := fun hY =>
    mem_trihedralPairs.2 (image_isTrihedralPair h (mem_trihedralPairs.1 hY))
  obtain ⟨h12, h01, h02, hu, hne⟩ := trihedralPair_partition
  have hc : pair₁.image h ∪ pair₂.image h = Finset.univ \ pair₀.image h := by
    rw [← Finset.image_univ_of_surjective h.surjective, ← hu, Finset.image_union,
      Finset.union_sdiff_cancel_left, Finset.image_union]
    exact (Finset.disjoint_image h.injective).2 (Finset.disjoint_union_right.2 ⟨h01, h02⟩)
  refine ⟨pair₁.image h, im pair₁₂_mem.1, pair₂.image h, im pair₁₂_mem.2,
    fun e => hne (Finset.image_injective h.injective e),
    (Finset.disjoint_image h.injective).2 h12, hc, fun Y hY => ⟨fun hs => ?_, ?_⟩⟩
  · have hd : Disjoint pair₀ (Y.image h.symm) := by
      rw [← image_symm h pair₀]
      exact (Finset.disjoint_image h.symm.injective).2
        (Finset.disjoint_of_subset_right hs Finset.disjoint_sdiff)
    refine (eq_of_disjoint_pair₀ (mem_trihedralPairs.2
      (image_isTrihedralPair h.symm (mem_trihedralPairs.1 hY))) hd).imp ?_ ?_ <;>
    · intro e
      rw [← e, symm_image]
  · rw [← hc]
    rintro (rfl | rfl)
    exacts [Finset.subset_union_left, Finset.subset_union_right]

/-- The sets of three pairwise disjoint trihedral pairs. By
`hexagon_trihedralPair_correspondence` they correspond to the sets of three hexagons of skew triples
whose complements are pairwise disjoint. -/
noncomputable def trihedralTriples : Finset (Finset (Finset (Fin 27))) :=
  (trihedralPairs.powersetCard 3).filter fun T => ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → Disjoint X Y

/-- **There are `40` triples of pairwise disjoint trihedral pairs**, and every trihedral pair
lies in exactly one of them. -/
theorem card_trihedralTriples : trihedralTriples.card = 40 ∧
    ∀ X ∈ trihedralPairs, (trihedralTriples.filter (X ∈ ·)).card = 1 := by
  have h1 : ∀ X ∈ trihedralPairs, (trihedralTriples.filter (X ∈ ·)).card = 1 := by
    intro X hX
    obtain ⟨Y₁, h1, Y₂, h2, hne, hd, hu, hY⟩ := complement_trihedralPair hX
    have d1 : Disjoint X Y₁ := (Finset.disjoint_of_subset_right
      ((hY Y₁ h1).2 (Or.inl rfl)) Finset.disjoint_sdiff)
    have d2 : Disjoint X Y₂ := (Finset.disjoint_of_subset_right
      ((hY Y₂ h2).2 (Or.inr rfl)) Finset.disjoint_sdiff)
    have ne : ∀ {Y Z}, Y ∈ trihedralPairs → Disjoint Y Z → Y ≠ Z := fun hY hd e => by
      rw [← e, Finset.disjoint_self_iff_empty] at hd
      have := card_of_isTrihedralPair (mem_trihedralPairs.1 hY)
      rw [hd] at this
      exact absurd this (by decide)
    refine Finset.card_eq_one.2 ⟨{X, Y₁, Y₂}, Finset.ext fun T => ?_⟩
    have c3 : ({X, Y₁, Y₂} : Finset (Finset (Fin 27))).card = 3 :=
      Finset.card_eq_three.2 ⟨X, Y₁, Y₂, ne hX d1, ne hX d2, hne, rfl⟩
    rw [Finset.mem_filter, trihedralTriples, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hs, h3⟩, hT⟩, hXT⟩
      refine Finset.eq_of_subset_of_card_le (fun Y hYT => ?_) (by rw [c3, h3])
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      by_cases e : Y = X
      · exact Or.inl e
      · refine Or.inr ((hY Y (hs hYT)).1 fun y hy => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩)
        exact fun hy' => Finset.disjoint_left.1 (hT Y hYT X hXT e) hy hy'
    · rintro rfl
      refine ⟨⟨⟨?_, c3⟩, ?_⟩, Finset.mem_insert_self _ _⟩
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hX, h1, h2⟩
      · intro Y hY Z hZ hYZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY hZ
        rcases hY with rfl | rfl | rfl <;> rcases hZ with rfl | rfl | rfl
        exacts [(hYZ rfl).elim, d1, d2, d1.symm, (hYZ rfl).elim, hd, d2.symm, hd.symm,
          (hYZ rfl).elim]
  refine ⟨?_, h1⟩
  have h := Finset.card_mul_eq_card_mul (s := trihedralPairs) (t := trihedralTriples)
    (r := fun X T => X ∈ T)
    (m := 1) (n := 3) h1 (fun T hT => ?_)
  · rw [card_trihedralPairs] at h
    omega
  · rw [trihedralTriples, Finset.mem_filter, Finset.mem_powersetCard] at hT
    change (trihedralPairs.filter (· ∈ T)).card = 3
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hT.1.1, hT.1.2]

end LeanPool.TwentySevenLines
