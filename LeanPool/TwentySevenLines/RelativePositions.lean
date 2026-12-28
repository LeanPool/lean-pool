/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.TrihedralTriples
public import Mathlib.Data.Finset.Sort

/-!
# The relative position of two trihedral pairs

Let `X` be a Steiner trihedral pair, nine lines arranged in a `3 × 3` array. Another trihedral
pair `Y` meets `X` in one of five ways: `Y = X`; `Y` is disjoint from `X`; `X ∩ Y` is the *star*
of a line `a ∈ X`, that is `a` and the four lines of `X` meeting it (the row and the column of
`a`); `X ∩ Y` is a pair of skew lines; or `X ∩ Y` is a tritangent plane (a row or a column).

## Main results

* `card_trihedralPairs_by_position`: the `120` trihedral pairs split as
  `1 + 2 + 27 + 54 + 36` according to their position relative to `X`, and
  `trihedralPair_position_cases`: every trihedral pair is in one of the five cases;
* `card_meet_star`, `card_meet_skewPair`, `card_meet_tritangentPlane`: exactly `3` trihedral
  pairs meet `X` in a given star, `3` in a given pair of skew lines of `X`, and `6` in a given
  tritangent plane contained in `X`;
* `meet_star_iff`, `starPair_injective`: the trihedral pairs meeting `X` in the star of `a` are
  the sets `starPair X u a` formed of the star of `a` and of the four lines of `u` skew to `a`,
  where `u` runs over the three *diagonals* of `X`, and distinct couples `(a, u)` give distinct
  trihedral pairs;
* `meet_tritangentPlane_of_disjoint`: a trihedral pair meeting `X` in a tritangent plane meets
  each of the two trihedral pairs disjoint from `X` in a tritangent plane as well.

The *diagonals* of `X` (`diagonals X`) are the three sets `ρ ∪ ρ'`, where `ρ` runs over the six
skew triples whose lines meeting exactly one of their lines are the lines of `X` (the six vertices
of the hexagon of skew triples attached to `X`, `hexagon_trihedralPair_correspondence`) and `ρ'` is
the triple opposite to `ρ`: the three long diagonals of that hexagon.

## Implementation notes

The `120` trihedral pairs are listed as bit masks (`pairMasks`, found by a program); the list has
no repetition and is made of trihedral pairs, so it is all of them (`trihedralPairs_eq`). The
kernel checks the statements for `pair₀` only, against that list; the automorphisms are
transitive on the trihedral pairs and move them (`card_transport`).
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

/-! ## The list of the trihedral pairs -/

/-- The `120` trihedral pairs, as bit masks of their nine lines (found by a program). -/
def pairMasks : List ℕ :=
  [
    143815, 283339, 562387, 1120483, 2122573, 2491278, 3768560, 3771395, 4236629, 4851094,
    5587176, 5589507, 7143832, 7144966, 7389528, 7390725, 8464741, 9224408, 9225731, 9570726,
    11092328, 11094533, 11829672, 11831814, 12943728, 12946437, 14172592, 14175238, 16629760,
    16827993, 17565338, 18030820, 18032899, 19595924, 19596554, 19964500, 19965193, 21431058,
    21431436, 22045457, 22045772, 23070492, 25366882, 25368709, 25465426, 25465993, 25711249,
    25711690, 26227105, 26228806, 33639017, 34250964, 34252035, 34867882, 36250212, 36251913,
    36864676, 36866314, 37917010, 37917829, 38081122, 38082697, 38285713, 38286406, 38818465,
    38819914, 42369826, 42371212, 42492705, 42494028, 44043052, 50561648, 50564105, 51913392,
    51915786, 54239232, 62919472, 62921740, 63410176, 64516096, 67210353, 67526860, 67527427,
    68684978, 69357898, 69358213, 69480841, 69481030, 69801058, 69802129, 70292641, 70293586,
    71640164, 71641361, 72500388, 72501522, 75801889, 75802708, 76170530, 76171412, 79695156,
    84100200, 84101649, 85206184, 85207570, 89612288, 94377256, 94378516, 95113216, 95727616,
    100845089, 100845656, 101459490, 101460120, 106960420, 106961176, 107819008, 108187648,
    110026752, 117444152
  ]

theorem pairMasks_length : pairMasks.length = 120 := rfl

theorem pairMasks_nodup : pairMasks.Nodup := by
  decide +kernel

/-- The `i`-th trihedral pair of the list. -/
def listedPair (i : Fin 120) : Finset (Fin 27) :=
  Finset.univ.filter fun x => (pairMasks.get (i.cast pairMasks_length.symm)).testBit x.val

/-- The bit mask of a set of lines. -/
def maskOf (s : Finset (Fin 27)) : ℕ := ∑ x ∈ s, 2 ^ x.val

theorem maskOf_listedPair : ∀ i, maskOf (listedPair i) = pairMasks.get (i.cast
    pairMasks_length.symm) := by
  decide +kernel

theorem listedPair_injective : Function.Injective listedPair := fun i j h => by
  have := (maskOf_listedPair i).symm.trans ((congrArg maskOf h).trans (maskOf_listedPair j))
  exact Fin.cast_injective _ (List.nodup_iff_injective_get.1 pairMasks_nodup this)

theorem listedPair_check : ∀ i, GridCheck (listedPair i) := by
  decide +kernel

/-- The list `listedPair` is the set of all the trihedral pairs. -/
theorem trihedralPairs_eq : trihedralPairs = Finset.univ.image listedPair := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun Y hY => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hY
    exact mem_trihedralPairs.2 (isTrihedralPair_of_check (listedPair_check i))
  · rw [card_trihedralPairs, Finset.card_image_of_injective _ listedPair_injective,
      Finset.card_univ, Fintype.card_fin]

theorem image_mem_trihedralPairs (h : meetGraph ≃g meetGraph) {X : Finset (Fin 27)}
    (hX : X ∈ trihedralPairs) : X.image h ∈ trihedralPairs :=
  mem_trihedralPairs.2 (image_isTrihedralPair h (mem_trihedralPairs.1 hX))

theorem exists_listedPair {Y : Finset (Fin 27)} (h : meetGraph ≃g meetGraph)
    (hY : Y ∈ trihedralPairs) : ∃ i, Y = (listedPair i).image h := by
  have hY' := image_mem_trihedralPairs h.symm hY
  rw [trihedralPairs_eq] at hY'
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hY'
  exact ⟨i, by rw [hi, symm_image]⟩

theorem card_filter_trihedralPairs (P : Finset (Fin 27) → Prop) [DecidablePred P] :
    (trihedralPairs.filter P).card = (Finset.univ.filter fun i => P (listedPair i)).card := by
  rw [trihedralPairs_eq, Finset.filter_image,
    Finset.card_image_of_injective _ listedPair_injective]

/-- An automorphism `h` permutes the trihedral pairs: a family of trihedral pairs defined by `P`
has as many members as the family of their images by `h⁻¹`. -/
theorem card_transport (h : meetGraph ≃g meetGraph) (P Q : Finset (Fin 27) → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ Y, P (Y.image h) ↔ Q Y) :
    (trihedralPairs.filter P).card = (trihedralPairs.filter Q).card := by
  refine Finset.card_nbij' (fun Y => Y.image h.symm) (fun Y => Y.image h) ?_ ?_ ?_ ?_
  · intro Y hY
    rw [Finset.mem_coe, Finset.mem_filter] at hY ⊢
    refine ⟨image_mem_trihedralPairs h.symm hY.1, (hPQ _).1 ?_⟩
    rw [symm_image]
    exact hY.2
  · intro Y hY
    rw [Finset.mem_coe, Finset.mem_filter] at hY ⊢
    exact ⟨image_mem_trihedralPairs h hY.1, (hPQ Y).2 hY.2⟩
  · intro Y _
    exact symm_image h Y
  · intro Y _
    exact image_symm h Y

/-! ## Small sets of lines in increasing order -/

/-- A set of three lines, listed in increasing order. -/
theorem exists_lt_of_card_eq_three {S : Finset (Fin 27)} (h : S.card = 3) :
    ∃ p q r : Fin 27, p < q ∧ q < r ∧ S = {p, q, r} := by
  have hl : (S.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, h]
  have hp := Finset.pairwise_sort S (· ≤ ·)
  have hn := Finset.sort_nodup S (· ≤ ·)
  have ht := Finset.sort_toFinset S (· ≤ ·)
  match e : S.sort (· ≤ ·) with
  | [p, q, r] =>
    rw [e] at hp hn ht
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, List.nodup_cons, List.nodup_nil, not_or, and_true,
      IsEmpty.forall_iff, implies_true] at hp hn
    refine ⟨p, q, r, lt_of_le_of_ne (by tauto) (by tauto), lt_of_le_of_ne (by tauto) (by tauto),
      ?_⟩
    rw [← ht]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    rw [e] at hl
    simp only [List.length_cons, List.length_nil] at hl
    omega

/-- A set of four lines, listed in increasing order. -/
theorem exists_lt_of_card_eq_four {S : Finset (Fin 27)} (h : S.card = 4) :
    ∃ p q r s : Fin 27, p < q ∧ q < r ∧ r < s ∧ S = {p, q, r, s} := by
  have hl : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, h]
  have hp := Finset.pairwise_sort S (· ≤ ·)
  have hn := Finset.sort_nodup S (· ≤ ·)
  have ht := Finset.sort_toFinset S (· ≤ ·)
  match e : S.sort (· ≤ ·) with
  | [p, q, r, s] =>
    rw [e] at hp hn ht
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, List.nodup_cons, List.nodup_nil, not_or, and_true,
      IsEmpty.forall_iff, implies_true] at hp hn
    refine ⟨p, q, r, s, lt_of_le_of_ne (by tauto) (by tauto),
      lt_of_le_of_ne (by tauto) (by tauto), lt_of_le_of_ne (by tauto) (by tauto), ?_⟩
    rw [← ht]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [e] at hl
    simp only [List.length_cons, List.length_nil] at hl
    omega

/-! ## Stars, pairs of skew lines and tritangent planes -/

/-- The star of `a` in `X`: `a` and the lines of `X` meeting it. In a trihedral pair, this is the
union of the row and of the column of `a`. -/
def star (X : Finset (Fin 27)) (a : Fin 27) : Finset (Fin 27) :=
  insert a (X.filter (meetGraph.Adj a))

theorem star_image (h : meetGraph ≃g meetGraph) (X : Finset (Fin 27)) (a : Fin 27) :
    star (X.image h) (h a) = (star X a).image h := by
  rw [star, star, Finset.image_insert, Finset.filter_image]
  exact congrArg (insert (h a)) (congrArg (Finset.image h)
    (Finset.filter_congr fun z _ => h.map_adj_iff))

theorem inter_image (h : meetGraph ≃g meetGraph) (X Y : Finset (Fin 27)) :
    X.image h ∩ Y.image h = (X ∩ Y).image h :=
  (Finset.image_inter _ _ h.injective).symm

theorem inter_eq_image_iff (h : meetGraph ≃g meetGraph) (X Y S : Finset (Fin 27)) :
    X.image h ∩ Y.image h = S.image h ↔ X ∩ Y = S := by
  rw [inter_image]
  exact (Finset.image_injective h.injective).eq_iff

theorem mem_tritangentPlanes {t : Finset (Fin 27)} :
    t ∈ tritangentPlanes ↔ t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → meetGraph.Adj x y := by
  rw [tritangentPlanes, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.subset_univ _, h.1⟩, h.2⟩⟩

theorem image_mem_tritangentPlanes (h : meetGraph ≃g meetGraph) {t : Finset (Fin 27)}
    (ht : t ∈ tritangentPlanes) : t.image h ∈ tritangentPlanes := by
  rw [mem_tritangentPlanes] at ht ⊢
  refine ⟨by rw [Finset.card_image_of_injective _ h.injective, ht.1], fun x hx y hy hxy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  exact h.map_adj_iff.2 (ht.2 u hu v hv fun e => hxy (congrArg h e))

theorem image_mem_tritangentPlanes_iff (h : meetGraph ≃g meetGraph) (t : Finset (Fin 27)) :
    t.image h ∈ tritangentPlanes ↔ t ∈ tritangentPlanes := by
  refine ⟨fun ht => ?_, image_mem_tritangentPlanes h⟩
  have := image_mem_tritangentPlanes h.symm ht
  rwa [image_symm] at this

theorem star_iff (h : meetGraph ≃g meetGraph) (X Y : Finset (Fin 27)) :
    (∃ a ∈ X.image h, X.image h ∩ Y.image h = star (X.image h) a) ↔
      ∃ a ∈ X, X ∩ Y = star X a := by
  constructor
  · rintro ⟨b, hb, e⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [star_image, inter_eq_image_iff] at e
    exact ⟨a, ha, e⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨h a, Finset.mem_image_of_mem h ha, by rw [star_image, inter_eq_image_iff]; exact e⟩

theorem pair_image (h : meetGraph ≃g meetGraph) (a b : Fin 27) :
    ({h a, h b} : Finset (Fin 27)) = ({a, b} : Finset (Fin 27)).image h := by
  rw [Finset.image_insert, Finset.image_singleton]

/-- `I` is a pair of skew lines. -/
def IsSkewPair (I : Finset (Fin 27)) : Prop := I.card = 2 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ meetGraph.Adj x y

instance : DecidablePred IsSkewPair := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem isSkewPair_image (h : meetGraph ≃g meetGraph) (I : Finset (Fin 27)) :
    IsSkewPair (I.image h) ↔ IsSkewPair I := by
  rw [IsSkewPair, IsSkewPair, Finset.card_image_of_injective _ h.injective]
  simp only [Finset.forall_mem_image, h.map_adj_iff]

/-! ## The computation on `pair₀` -/

theorem counts_pair₀ :
    (Finset.univ.filter fun i => listedPair i = pair₀).card = 1 ∧
    (Finset.univ.filter fun i => Disjoint pair₀ (listedPair i)).card = 2 ∧
    (Finset.univ.filter fun i => ∃ a ∈ pair₀, pair₀ ∩ listedPair i = star pair₀ a).card = 27 ∧
    (Finset.univ.filter fun i => IsSkewPair (pair₀ ∩ listedPair i)).card = 54 ∧
    (Finset.univ.filter fun i => (pair₀ ∩ listedPair i).card = 3 ∧
      ∀ x ∈ pair₀ ∩ listedPair i, ∀ y ∈ pair₀ ∩ listedPair i, x ≠ y →
        meetGraph.Adj x y).card = 36 := by
  decide +kernel

theorem cases_pair₀ : ∀ i, listedPair i = pair₀ ∨ Disjoint pair₀ (listedPair i) ∨
    (∃ a ∈ pair₀, pair₀ ∩ listedPair i = star pair₀ a) ∨ IsSkewPair (pair₀ ∩ listedPair i) ∨
    ((pair₀ ∩ listedPair i).card = 3 ∧
      ∀ x ∈ pair₀ ∩ listedPair i, ∀ y ∈ pair₀ ∩ listedPair i, x ≠ y → meetGraph.Adj x y) := by
  decide +kernel

theorem star_pair₀ : ∀ a ∈ pair₀,
    (Finset.univ.filter fun i => pair₀ ∩ listedPair i = star pair₀ a).card = 3 := by
  decide +kernel

theorem skewPair_pair₀ : ∀ a ∈ pair₀, ∀ b ∈ pair₀, a ≠ b → ¬ meetGraph.Adj a b →
    (Finset.univ.filter fun i => pair₀ ∩ listedPair i = {a, b}).card = 3 := by
  decide +kernel

/-- The six tritangent planes contained in `pair₀`, as bit masks. -/
def planeMasks : List ℕ := [8929280, 5259264, 8683520, 3178496, 4521984, 2686976]

/-- The `j`-th tritangent plane contained in `pair₀`. -/
def planeOfPair₀ (j : Fin 6) : Finset (Fin 27) :=
  Finset.univ.filter fun x => (planeMasks.getD j 0).testBit x.val

theorem planeOfPair₀_eq : ∀ x ∈ pair₀, ∀ y ∈ pair₀, ∀ z ∈ pair₀, meetB x y = true →
    meetB x z = true → meetB y z = true → ∃ j, ({x, y, z} : Finset (Fin 27)) = planeOfPair₀ j := by
  decide +kernel

theorem plane_pair₀ : ∀ j,
    (Finset.univ.filter fun i => pair₀ ∩ listedPair i = planeOfPair₀ j).card = 6 := by
  decide +kernel

/-! ## The five positions -/

/-- **The relative positions of two trihedral pairs.** The `120` trihedral pairs `Y`, by their
position relative to a given one `X`: `X` itself (`1`), those disjoint from `X` (`2`), those
meeting `X` in the star of a line (`27`), in a pair of skew lines (`54`), and in a tritangent
plane (`36`). -/
theorem card_trihedralPairs_by_position {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) :
    (trihedralPairs.filter (· = X)).card = 1 ∧
    (trihedralPairs.filter (Disjoint X)).card = 2 ∧
    (trihedralPairs.filter fun Y => ∃ a ∈ X, X ∩ Y = star X a).card = 27 ∧
    (trihedralPairs.filter fun Y => IsSkewPair (X ∩ Y)).card = 54 ∧
    (trihedralPairs.filter fun Y => X ∩ Y ∈ tritangentPlanes).card = 36 := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨c1, c2, c3, c4, c5⟩ := counts_pair₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_transport h _ (· = pair₀) fun Y => (Finset.image_injective h.injective).eq_iff,
      card_filter_trihedralPairs]
    exact c1
  · rw [card_transport h _ (Disjoint pair₀) fun Y => Finset.disjoint_image h.injective,
      card_filter_trihedralPairs]
    exact c2
  · rw [card_transport h _ (fun Y => ∃ a ∈ pair₀, pair₀ ∩ Y = star pair₀ a)
      fun Y => star_iff h pair₀ Y, card_filter_trihedralPairs]
    exact c3
  · rw [card_transport h _ (fun Y => IsSkewPair (pair₀ ∩ Y)) fun Y => by
      rw [inter_image, isSkewPair_image], card_filter_trihedralPairs]
    exact c4
  · rw [card_transport h _ (fun Y => pair₀ ∩ Y ∈ tritangentPlanes) fun Y => by
      rw [inter_image, image_mem_tritangentPlanes_iff], card_filter_trihedralPairs, ← c5]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => mem_tritangentPlanes)

/-- Every trihedral pair is in one of the five positions of `card_trihedralPairs_by_position`
relative to a given one, so that `1 + 2 + 27 + 54 + 36 = 120`. -/
theorem trihedralPair_position_cases {X Y : Finset (Fin 27)} (hX : X ∈ trihedralPairs)
    (hY : Y ∈ trihedralPairs) :
    Y = X ∨ Disjoint X Y ∨ (∃ a ∈ X, X ∩ Y = star X a) ∨ IsSkewPair (X ∩ Y) ∨
      X ∩ Y ∈ tritangentPlanes := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨i, rfl⟩ := exists_listedPair h hY
  rw [(Finset.image_injective h.injective).eq_iff, Finset.disjoint_image h.injective, star_iff,
    inter_image, isSkewPair_image, image_mem_tritangentPlanes_iff, mem_tritangentPlanes]
  exact cases_pair₀ i

/-- For a line `a` of a trihedral pair `X`, exactly three trihedral pairs meet `X` in the star
of `a`. -/
theorem card_meet_star {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {a : Fin 27} (ha : a ∈ X) :
    (trihedralPairs.filter fun Y => X ∩ Y = star X a).card = 3 := by
  obtain ⟨h, hXh⟩ := exists_iso_trihedralPair hX
  rw [hXh] at ha
  obtain ⟨a', ha', haa⟩ := Finset.mem_image.1 ha
  have hPQ : ∀ Y : Finset (Fin 27), X ∩ Y.image h = star X a ↔
      pair₀ ∩ Y = star pair₀ a' := fun Y => by
    rw [hXh, ← haa, star_image, inter_eq_image_iff]
  exact (card_transport h (fun Y => X ∩ Y = star X a) (fun Y => pair₀ ∩ Y = star pair₀ a')
    hPQ).trans ((card_filter_trihedralPairs _).trans (star_pair₀ a' ha'))

/-- For two skew lines `a, b` of a trihedral pair `X`, exactly three trihedral pairs meet `X` in
`{a, b}`. -/
theorem card_meet_skewPair {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {a b : Fin 27}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hn : ¬ meetGraph.Adj a b) :
    (trihedralPairs.filter fun Y => X ∩ Y = {a, b}).card = 3 := by
  obtain ⟨h, hXh⟩ := exists_iso_trihedralPair hX
  rw [hXh] at ha hb
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
  have hPQ : ∀ Y : Finset (Fin 27), X ∩ Y.image h = {h a', h b'} ↔
      pair₀ ∩ Y = {a', b'} := fun Y => by
    rw [hXh, pair_image, inter_eq_image_iff]
  exact (card_transport h (fun Y => X ∩ Y = {h a', h b'}) (fun Y => pair₀ ∩ Y = {a', b'})
    hPQ).trans ((card_filter_trihedralPairs _).trans (skewPair_pair₀ a' ha' b' hb'
      (fun e => hab (congrArg h e)) fun e => hn (h.map_adj_iff.2 e)))

/-- For a tritangent plane `t` contained in a trihedral pair `X`, exactly six trihedral pairs
meet `X` in `t`. -/
theorem card_meet_tritangentPlane {X t : Finset (Fin 27)} (hX : X ∈ trihedralPairs)
    (ht : t ∈ tritangentPlanes) (htX : t ⊆ X) :
    (trihedralPairs.filter fun Y => X ∩ Y = t).card = 6 := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  have hPQ : ∀ Y : Finset (Fin 27), pair₀.image h ∩ Y.image h = t ↔
      pair₀ ∩ Y = t.image h.symm := fun Y => by
    have := inter_eq_image_iff h pair₀ Y (t.image h.symm)
    rwa [symm_image] at this
  rw [card_transport h (fun Y => pair₀.image h ∩ Y = t) (fun Y => pair₀ ∩ Y = t.image h.symm)
    hPQ, card_filter_trihedralPairs]
  have ht' := mem_tritangentPlanes.1 (image_mem_tritangentPlanes h.symm ht)
  have hsub : t.image h.symm ⊆ pair₀ := by
    rw [← image_symm h pair₀]
    exact Finset.image_subset_image htX
  obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := Finset.card_eq_three.1 ht'.1
  have hx : x ∈ t.image h.symm := e ▸ Finset.mem_insert_self _ _
  have hy : y ∈ t.image h.symm := e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hz : z ∈ t.image h.symm :=
    e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨j, hj⟩ := planeOfPair₀_eq x (hsub hx) y (hsub hy) z (hsub hz)
    ((adj_iff _ _).1 (ht'.2 x hx y hy hxy)) ((adj_iff _ _).1 (ht'.2 x hx z hz hxz))
    ((adj_iff _ _).1 (ht'.2 y hy z hz hyz))
  rw [e, hj]
  exact plane_pair₀ j

/-! ## The diagonals of a trihedral pair -/

/-- The three diagonals of a trihedral pair `X`: the sets `ρ ∪ ρ'`, for `ρ` a skew triple whose
lines meeting exactly one of its lines are the lines of `X`, and `ρ'` the triple opposite to
`ρ`. -/
def diagonals (X : Finset (Fin 27)) : Finset (Finset (Fin 27)) :=
  (skewTriples.filter fun ρ => levelSet 1 ρ = X).image fun ρ => ρ ∪ levelSet 3 ρ

theorem image_mem_skewTriples_iff (h : meetGraph ≃g meetGraph) (τ : Finset (Fin 27)) :
    τ.image h ∈ skewTriples ↔ τ ∈ skewTriples := by
  refine ⟨fun hτ => ?_, image_mem_skewTriples h⟩
  have := image_mem_skewTriples h.symm hτ
  rwa [image_symm] at this

theorem diagonals_image (h : meetGraph ≃g meetGraph) (X : Finset (Fin 27)) :
    diagonals (X.image h) = (diagonals X).image (Finset.image h) := by
  ext d
  rw [diagonals, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρt, hρX⟩ := Finset.mem_filter.1 hρ
    refine ⟨ρ.image h.symm ∪ levelSet 3 (ρ.image h.symm), Finset.mem_image.2 ⟨ρ.image h.symm,
      Finset.mem_filter.2 ⟨image_mem_skewTriples h.symm hρt, ?_⟩, rfl⟩, ?_⟩
    · rw [levelSet_image, hρX, image_symm]
    · rw [Finset.image_union, levelSet_image, symm_image, symm_image]
  · rintro ⟨d₀, hd₀, rfl⟩
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hd₀
    obtain ⟨hρt, hρX⟩ := Finset.mem_filter.1 hρ
    refine ⟨ρ.image h, Finset.mem_filter.2 ⟨image_mem_skewTriples h hρt, ?_⟩, ?_⟩
    · rw [levelSet_image, hρX]
    · rw [levelSet_image, Finset.image_union]

/-- The three diagonals of `pair₀`: `hexT j ∪ hexT (j + 3)`. -/
def diagonalOfPair₀ : Fin 3 → Finset (Fin 27) :=
  ![{0, 1, 2, 9, 10, 11}, {12, 13, 17, 24, 25, 26}, {3, 4, 5, 6, 7, 8}]

theorem diagonal_hexT : ∀ i : Fin 6, ∃ j, hexT i ∪ levelSet 3 (hexT i) = diagonalOfPair₀ j := by
  decide +kernel

theorem diagonal_hexT' : ∀ j : Fin 3, levelSet 1 (hexT (Fin.castLE (by decide) j)) = pair₀ ∧
    hexT (Fin.castLE (by decide) j) ∪ levelSet 3 (hexT (Fin.castLE (by decide) j)) =
      diagonalOfPair₀ j := by
  decide +kernel

theorem hex_refl (i : Fin 6) : hex SimpleGraph.Iso.refl i = hexT i :=
  Finset.image_id

/-- The skew triples `ρ` with `levelSet 1 ρ = pair₀` are those of the hexagon `hexT`. -/
theorem eq_hexT_of_levelSet_one {ρ : Finset (Fin 27)} (hρ : ρ ∈ skewTriples)
    (e : levelSet 1 ρ = pair₀) : ∃ i, ρ = hexT i := by
  have h1 := reachable_iff_levelSet_one_eq (hexE SimpleGraph.Iso.refl 0) ⟨ρ, hρ⟩
  rw [reachable_hex] at h1
  have b0 : levelSet 1 (hexT 0) = pair₀ := by
    decide +kernel
  obtain ⟨j, hj⟩ := h1.2 (by
    change levelSet 1 (hex SimpleGraph.Iso.refl 0) = levelSet 1 ρ
    rw [hex_refl, b0, e])
  exact ⟨j, (Subtype.ext_iff.1 hj).trans (hex_refl j)⟩

theorem mem_diagonals_pair₀ (d : Finset (Fin 27)) :
    d ∈ diagonals pair₀ ↔ ∃ j, d = diagonalOfPair₀ j := by
  rw [diagonals, Finset.mem_image]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρt, hρX⟩ := Finset.mem_filter.1 hρ
    obtain ⟨i, rfl⟩ := eq_hexT_of_levelSet_one hρt hρX
    obtain ⟨j, hj⟩ := diagonal_hexT i
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, Finset.mem_filter.2 ⟨hexT_mem _, (diagonal_hexT' j).1⟩, (diagonal_hexT' j).2⟩

theorem diagonals_pair₀ : diagonals pair₀ = Finset.univ.image diagonalOfPair₀ := by
  ext d
  rw [mem_diagonals_pair₀, Finset.mem_image]
  exact ⟨fun ⟨j, e⟩ => ⟨j, Finset.mem_univ j, e.symm⟩, fun ⟨j, _, e⟩ => ⟨j, e.symm⟩⟩

theorem diagonalOfPair₀_injective : Function.Injective diagonalOfPair₀ := by
  decide +kernel

/-- **A trihedral pair has three diagonals.** -/
theorem card_diagonals {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) :
    (diagonals X).card = 3 := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  rw [diagonals_image, Finset.card_image_of_injective _ (Finset.image_injective h.injective),
    diagonals_pair₀, Finset.card_image_of_injective _ diagonalOfPair₀_injective, Finset.card_univ,
    Fintype.card_fin]

/-! ## Trihedral pairs meeting `X` in a star -/

/-- The trihedral pair of a couple `(a, u)`, `a ∈ X` and `u` a diagonal of `X`: the star of `a`
in `X` and the lines of `u` skew to `a`. -/
def starPair (X u : Finset (Fin 27)) (a : Fin 27) : Finset (Fin 27) :=
  star X a ∪ u.filter fun y => ¬ meetGraph.Adj a y

theorem starPair_image (h : meetGraph ≃g meetGraph) (X u : Finset (Fin 27)) (a : Fin 27) :
    starPair (X.image h) (u.image h) (h a) = (starPair X u a).image h := by
  rw [starPair, starPair, star_image, Finset.image_union, Finset.filter_image]
  exact congrArg ((star X a).image h ∪ ·) (congrArg (Finset.image h)
    (Finset.filter_congr fun _ _ => not_congr h.map_adj_iff))

theorem starPair_pair₀ : ∀ a ∈ pair₀, ∀ i : Fin 120,
    (pair₀ ∩ listedPair i = star pair₀ a ↔
      ∃ j : Fin 3, listedPair i = starPair pair₀ (diagonalOfPair₀ j) a) := by
  decide +kernel

theorem starPair_injective_pair₀ : ∀ a ∈ pair₀, ∀ b ∈ pair₀, ∀ j l : Fin 3,
    starPair pair₀ (diagonalOfPair₀ j) a = starPair pair₀ (diagonalOfPair₀ l) b →
      a = b ∧ j = l := by
  decide +kernel

/-- **Trihedral pairs meeting `X` in a star.** Let `X` be a trihedral pair and `a ∈ X`. The
trihedral pairs `Y` meeting `X` in the star of `a` are the sets `starPair X u a` (the star of `a`
and the four lines of `u` skew to `a`), `u` one of the three diagonals of `X`. -/
theorem meet_star_iff {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {a : Fin 27} (ha : a ∈ X)
    {Y : Finset (Fin 27)} (hY : Y ∈ trihedralPairs) :
    X ∩ Y = star X a ↔ ∃ u ∈ diagonals X, Y = starPair X u a := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨i, rfl⟩ := exists_listedPair h hY
  rw [star_image, inter_eq_image_iff, starPair_pair₀ a ha' i, diagonals_image]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(diagonalOfPair₀ j).image h, Finset.mem_image_of_mem _
      ((mem_diagonals_pair₀ _).2 ⟨j, rfl⟩), ?_⟩
    rw [starPair_image, hj]
  · rintro ⟨_, hu, e⟩
    obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨j, hj⟩ := (mem_diagonals_pair₀ u).1 hu'
    rw [starPair_image, hj] at e
    exact ⟨j, Finset.image_injective h.injective e⟩

/-- Distinct couples `(a, u)` give distinct trihedral pairs `starPair X u a`. -/
theorem starPair_injective {X : Finset (Fin 27)} (hX : X ∈ trihedralPairs) {a b : Fin 27}
    (ha : a ∈ X) (hb : b ∈ X) {u v : Finset (Fin 27)} (hu : u ∈ diagonals X)
    (hv : v ∈ diagonals X) (e : starPair X u a = starPair X v b) : a = b ∧ u = v := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
  rw [diagonals_image] at hu hv
  obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, hj⟩ := (mem_diagonals_pair₀ u).1 hu'
  obtain ⟨l, hl⟩ := (mem_diagonals_pair₀ v).1 hv'
  rw [starPair_image, starPair_image, hj, hl] at e
  obtain ⟨hab, hjl⟩ := starPair_injective_pair₀ a ha' b hb' j l
    (Finset.image_injective h.injective e)
  refine ⟨congrArg h hab, ?_⟩
  rw [hj, hl, hjl]

/-! ## Trihedral pairs meeting `X` in a tritangent plane -/

theorem meet_plane_pair₀ : ∀ i : Fin 120,
    ((pair₀ ∩ listedPair i).card = 3 ∧
      ∀ x ∈ pair₀ ∩ listedPair i, ∀ y ∈ pair₀ ∩ listedPair i, x ≠ y → meetGraph.Adj x y) →
      ((pair₁ ∩ listedPair i).card = 3 ∧
        ∀ x ∈ pair₁ ∩ listedPair i, ∀ y ∈ pair₁ ∩ listedPair i, x ≠ y → meetGraph.Adj x y) ∧
      ((pair₂ ∩ listedPair i).card = 3 ∧
        ∀ x ∈ pair₂ ∩ listedPair i, ∀ y ∈ pair₂ ∩ listedPair i, x ≠ y → meetGraph.Adj x y) := by
  decide +kernel

/-- **Trihedral pairs meeting `X` in a tritangent plane.** A trihedral pair `Y` meeting the
trihedral pair `X` in a tritangent plane meets each trihedral pair `Z` disjoint from `X` in a
tritangent plane as well: `Y` is the union of three tritangent planes, one in each trihedral pair
of the partition of the lines containing `X`. -/
theorem meet_tritangentPlane_of_disjoint {X Y Z : Finset (Fin 27)} (hX : X ∈ trihedralPairs)
    (hY : Y ∈ trihedralPairs) (hZ : Z ∈ trihedralPairs) (hXZ : Disjoint X Z)
    (ht : X ∩ Y ∈ tritangentPlanes) : Z ∩ Y ∈ tritangentPlanes := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralPair hX
  obtain ⟨i, rfl⟩ := exists_listedPair h hY
  obtain ⟨k, rfl⟩ := exists_listedPair h hZ
  rw [Finset.disjoint_image h.injective] at hXZ
  rw [inter_image, image_mem_tritangentPlanes_iff, mem_tritangentPlanes] at ht ⊢
  have hk : listedPair k ∈ trihedralPairs := by
    rw [trihedralPairs_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rcases eq_of_disjoint_pair₀ hk hXZ with e | e <;> rw [e]
  exacts [(meet_plane_pair₀ i ht).1, (meet_plane_pair₀ i ht).2]

end LeanPool.TwentySevenLines
