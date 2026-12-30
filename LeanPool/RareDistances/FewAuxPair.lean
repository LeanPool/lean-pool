/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.FewAuxBad

/-!
Lemma 5.1 (Few layers), auxiliary file 6: the edges between two arcs facing each other
(Steps 3 and 4).

Both arcs are cut into blocks of `2 J` consecutive points; a cell is a pair of blocks. The
occupied cells contain no two cells `(a, b)`, `(a', b')` with `a + 2 ≤ a'` and `b' + 2 ≤ b`
(Morić–Pritchard), so there are `O((#X + #Y) / J)` of them. A cell is bad if it contains a
`K_{3,5}`: three points of its block of `X` and five points of its block of `Y`, all fifteen
pairs being edges. Such a configuration belongs to one of boundedly many classes under
direct isometries (`classes35`), which pins the distance between two of the three points
and between two of the five; so a bad cell gives a bad block on each arc, and there are
`o(n)` bad cells. The other cells have `O(J^(5/3))` edges (Kővári–Sós–Turán).
-/

@[expose] public section

open Finset

namespace RareDistances.FewAux

open scoped Real

open scoped Classical in
/-- The pairs `(x, y) ∈ X × Y` at a top-`J` distance. -/
noncomputable def edges (A : Finset ℂ) (J : ℕ) (X Y : Finset ℂ) : Finset (ℂ × ℂ) :=
  (X ×ˢ Y).filter fun e => dist e.1 e.2 ∈ topSet A J

open scoped Classical in
/-- The cell of a pair: the blocks of its two ends. -/
noncomputable def cell (J : ℕ) (t t' : ℂ) (X Y : Finset ℂ) (e : ℂ × ℂ) : ℕ × ℕ :=
  (pos X (U t) e.1 / (2 * J), pos Y (U t') e.2 / (2 * J))

open scoped Classical in
theorem block_gap {d a b : ℕ} (hd : 1 ≤ d) (h : a / d + 2 ≤ b / d) : a + (d - 1) ≤ b := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.mod_lt a (by omega : 0 < d)
  have h3 := Nat.div_add_mod b d
  have h4 := Nat.mul_le_mul_left d h
  rw [Nat.mul_add] at h4
  omega

open scoped Classical in
/-- **Step 3.** The occupied cells contain no two cells `(a, b)`, `(a', b')` with
`a + 2 ≤ a'` and `b' + 2 ≤ b`. -/
theorem occ_no_cross {A : Finset ℂ} {J : ℕ} (hJ : 1 ≤ J) {t t' : ℂ}
    (ht : ‖t‖ = 1) (ht' : ‖t'‖ = 1) {X Y : Finset ℂ} (hXA : X ⊆ A) (hYA : Y ⊆ A)
    (hX : IsArc t X) (hY : IsArc t' Y) (hsep : Sep t t' X Y) :
    ∀ c ∈ (edges A J X Y).image (cell J t t' X Y),
      ∀ c' ∈ (edges A J X Y).image (cell J t t' X Y), ¬ (c.1 + 2 ≤ c'.1 ∧ c'.2 + 2 ≤ c.2) := by
  rintro c hc c' hc' ⟨h1, h2⟩
  obtain ⟨e, he, rfl⟩ := mem_image.1 hc
  obtain ⟨e', he', rfl⟩ := mem_image.1 hc'
  obtain ⟨heXY, hed⟩ := mem_filter.1 he
  obtain ⟨heXY', hed'⟩ := mem_filter.1 he'
  obtain ⟨hx, hy⟩ := mem_product.1 heXY
  obtain ⟨hx', hy'⟩ := mem_product.1 heXY'
  exact no_cross_pair hJ ht ht' hXA hYA hX hY hsep hx hx' hy hy' hed hed'
    (block_gap (d := 2 * J) (by omega) h1) (block_gap (d := 2 * J) (by omega) h2)

/-! ### `K_{3,5}` configurations in a cell -/

open scoped Classical in
theorem exists_fin_enum {S : Finset ℂ} {n : ℕ} (hS : #S = n) :
    ∃ f : Fin n → ℂ, Function.Injective f ∧ ∀ i, f i ∈ S :=
  ⟨fun i => ((S.equivFinOfCardEq hS).symm i : ℂ),
    Subtype.val_injective.comp (S.equivFinOfCardEq hS).symm.injective,
    fun i => ((S.equivFinOfCardEq hS).symm i).property⟩

open scoped Classical in
/-- **Step 4, first part.** A `K_{3,5}` of top-`J` edges with its five points on an arc: the
five points are in convex position, so no three are collinear, and the configuration is in
one of the classes `R`. This pins the distance between two of the three points and between
two of the five. -/
theorem pinned_of_k35 {A : Finset ℂ} {J : ℕ} {t' : ℂ} (ht' : ‖t'‖ = 1) {Y : Finset ℂ}
    (hY : IsArc t' Y) {R : Finset ((Fin 3 → ℂ) × (Fin 5 → ℂ))}
    (hR : ∀ (p : Fin 3 → ℂ) (q : Fin 5 → ℂ), Function.Injective p →
      (∀ i j k : Fin 5, i < j → j < k → cross (q j - q i) (q k - q i) ≠ 0) →
      (∀ i k, dist (p i) (q k) ∈ topSet A J) →
      ∃ G ∈ R, ∃ a b : ℂ, ‖a‖ = 1 ∧ (∀ i, p i = a * G.1 i + b) ∧ (∀ k, q k = a * G.2 k + b))
    {P' Q' : Finset ℂ} (hP : #P' = 3) (hQ : #Q' = 5) (hQY : Q' ⊆ Y)
    (hd : ∀ p ∈ P', ∀ q ∈ Q', dist p q ∈ topSet A J) :
    (∃ x ∈ P', ∃ y ∈ P', x ≠ y ∧ dist x y ∈ R.image fun G => dist (G.1 0) (G.1 1)) ∧
      ∃ x ∈ Q', ∃ y ∈ Q', x ≠ y ∧ dist x y ∈ R.image fun G => dist (G.2 0) (G.2 1) := by
  obtain ⟨p, hpinj, hpm⟩ := exists_fin_enum hP
  obtain ⟨q, hqinj, hqm⟩ := exists_fin_enum hQ
  obtain ⟨G, hG, a, b, ha, hpG, hqG⟩ := hR p q hpinj
    (fun i j k hij hjk => hY.not_collinear ht' (hQY (hqm i)) (hQY (hqm j)) (hQY (hqm k))
      (hqinj.ne hij.ne) (hqinj.ne (hij.trans hjk).ne) (hqinj.ne hjk.ne))
    (fun i k => hd _ (hpm i) _ (hqm k))
  refine ⟨⟨p 0, hpm 0, p 1, hpm 1, hpinj.ne (by decide), mem_image.2 ⟨G, hG, ?_⟩⟩,
    ⟨q 0, hqm 0, q 1, hqm 1, hqinj.ne (by decide), mem_image.2 ⟨G, hG, ?_⟩⟩⟩
  · rw [hpG 0, hpG 1, dist_image ha]
  · rw [hqG 0, hqG 1, dist_image ha]

/-! ### Counting -/

open scoped Classical in
theorem card_le_cells {E : Finset (ℂ × ℂ)} (f : ℂ × ℂ → ℕ × ℕ) (Bad : Finset (ℕ × ℕ))
    {κ β : ℝ} (hκ : 0 ≤ κ)
    (hgood : ∀ c ∈ E.image f, c ∉ Bad → (#(E.filter fun e => f e = c) : ℝ) ≤ κ)
    (hbad : ∀ c ∈ Bad, (#(E.filter fun e => f e = c) : ℝ) ≤ β) (hBadsub : Bad ⊆ E.image f) :
    (#E : ℝ) ≤ #(E.image f) * κ + #Bad * β := by
  have h1 : (#E : ℝ) = ∑ c ∈ E.image f, (#(E.filter fun e => f e = c) : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := E.image f) fun x hx => mem_image_of_mem f hx]
    push_cast
    rfl
  rw [h1, ← sum_sdiff hBadsub]
  have h2 : ∑ c ∈ E.image f \ Bad, (#(E.filter fun e => f e = c) : ℝ) ≤
      #(E.image f \ Bad) • κ :=
    sum_le_card_nsmul _ _ _ fun c hc => hgood c (mem_sdiff.1 hc).1 (mem_sdiff.1 hc).2
  have h3 : ∑ c ∈ Bad, (#(E.filter fun e => f e = c) : ℝ) ≤ #Bad • β :=
    sum_le_card_nsmul _ _ _ fun c hc => hbad c hc
  rw [nsmul_eq_mul] at h2 h3
  have h4 : (#(E.image f \ Bad) : ℝ) ≤ #(E.image f) := by
    exact_mod_cast card_le_card sdiff_subset
  have h5 := mul_le_mul_of_nonneg_right h4 hκ
  linarith

open scoped Classical in
/-- The edges of one cell. -/
noncomputable def cellEdges (A : Finset ℂ) (J : ℕ) (t t' : ℂ) (X Y : Finset ℂ) (c : ℕ × ℕ) :
    Finset (ℂ × ℂ) :=
  (edges A J X Y).filter fun e => cell J t t' X Y e = c

open scoped Classical in
theorem mem_cellEdges {A : Finset ℂ} {J : ℕ} {t t' : ℂ} {X Y : Finset ℂ} {c : ℕ × ℕ}
    {e : ℂ × ℂ} : e ∈ cellEdges A J t t' X Y c ↔
      e.1 ∈ X ∧ e.2 ∈ Y ∧ dist e.1 e.2 ∈ topSet A J ∧ pos X (U t) e.1 / (2 * J) = c.1 ∧
        pos Y (U t') e.2 / (2 * J) = c.2 := by
  unfold cellEdges edges cell
  rw [mem_filter, mem_filter, mem_product, Prod.ext_iff]
  tauto

open scoped Classical in
theorem card_fst_cellEdges {A : Finset ℂ} {J : ℕ} (hJ : 1 ≤ J) {t t' : ℂ} (ht : ‖t‖ = 1)
    {X Y : Finset ℂ} (hX : IsArc t X) (c : ℕ × ℕ) :
    #((cellEdges A J t t' X Y c).image Prod.fst) ≤ 2 * J := by
  refine (card_le_card ?_).trans
    (card_block_le (hX.U_injOn ht) (by omega : 0 < 2 * J) c.1)
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_image.1 hx
  have := mem_cellEdges.1 he
  exact mem_filter.2 ⟨this.1, this.2.2.2.1⟩

open scoped Classical in
theorem card_snd_cellEdges {A : Finset ℂ} {J : ℕ} (hJ : 1 ≤ J) {t t' : ℂ} (ht' : ‖t'‖ = 1)
    {X Y : Finset ℂ} (hY : IsArc t' Y) (c : ℕ × ℕ) :
    #((cellEdges A J t t' X Y c).image Prod.snd) ≤ 2 * J := by
  refine (card_le_card ?_).trans
    (card_block_le (hY.U_injOn ht') (by omega : 0 < 2 * J) c.2)
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_image.1 hx
  have := mem_cellEdges.1 he
  exact mem_filter.2 ⟨this.2.1, this.2.2.2.2⟩

open scoped Classical in
/-- A cell has at most `(2 J)²` edges. -/
theorem card_cellEdges_le {A : Finset ℂ} {J : ℕ} (hJ : 1 ≤ J) {t t' : ℂ} (ht : ‖t‖ = 1)
    (ht' : ‖t'‖ = 1) {X Y : Finset ℂ} (hX : IsArc t X) (hY : IsArc t' Y) (c : ℕ × ℕ) :
    #(cellEdges A J t t' X Y c) ≤ 2 * J * (2 * J) := by
  have hsub : cellEdges A J t t' X Y c ⊆
      (cellEdges A J t t' X Y c).image Prod.fst ×ˢ (cellEdges A J t t' X Y c).image Prod.snd :=
    fun e he => mem_product.2 ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩
  have h1 := card_le_card hsub
  rw [card_product] at h1
  exact h1.trans (Nat.mul_le_mul (card_fst_cellEdges hJ ht hX c) (card_snd_cellEdges hJ ht' hY c))

open scoped Classical in
/-- A cell without a `K_{3,5}` has `O(J^(5/3))` edges. -/
theorem card_cellEdges_good {A : Finset ℂ} {J : ℕ} (hJ : 1 ≤ J) {t t' : ℂ} (ht : ‖t‖ = 1)
    (ht' : ‖t'‖ = 1) {X Y : Finset ℂ} (hX : IsArc t X) (hY : IsArc t' Y) (c : ℕ × ℕ)
    (hfree : ¬ ∃ P' Q' : Finset ℂ, #P' = 3 ∧ #Q' = 5 ∧ P' ×ˢ Q' ⊆ cellEdges A J t t' X Y c)
    {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ^ 3 = (J : ℝ) ^ 2) :
    (#(cellEdges A J t t' X Y c) : ℝ) ≤ 16 * J * s := by
  have hs0 : 0 < s := by linarith
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have key := kst3 ((cellEdges A J t t' X Y c).image Prod.fst)
    ((cellEdges A J t t' X Y c).image Prod.snd) (cellEdges A J t t' X Y c) (2 * J) 4
    (card_fst_cellEdges hJ ht hX c) (card_snd_cellEdges hJ ht' hY c)
    (fun e he => mem_product.2 ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩)
    (fun P' _ Q' _ hP hQ hsub => hfree ⟨P', Q', hP, hQ, hsub⟩) (D := 2 * s) (by positivity)
  push_cast at key
  have e1 : 4 * (2 * (J : ℝ)) ^ 3 / (2 * s) ^ 2 = 8 * J * s := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-32 * (J : ℝ)) * hs3
  rw [e1] at key
  have h1 : (J : ℝ) ≤ J * s := by
    have := mul_le_mul_of_nonneg_left hs1 (by linarith : (0 : ℝ) ≤ J)
    linarith
  linarith

/-! ### The edges between two arcs -/

open scoped Classical in
/-- **Steps 3 and 4.** The number of top-`J` edges between two arcs facing each other. -/
theorem pair_bound (K J : ℕ) (hJ : 1 ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ (t t' : ℂ) (X Y : Finset ℂ), ‖t‖ = 1 → ‖t'‖ = 1 → X ⊆ A → Y ⊆ A → IsArc t X →
        IsArc t' Y → Sep t t' X Y → ∀ s : ℝ, 1 ≤ s → s ^ 3 = (J : ℝ) ^ 2 →
        (#(edges A J X Y) : ℝ) ≤ 16 * s * (#X + #Y) + 64 * J * s + 16 * J ^ 2 * ε * #A := by
  -- the absolute constant of `classes35`, obtained before anything depending on it
  obtain ⟨C, hC⟩ := classes35
  obtain ⟨n₀, hn₀⟩ := pinned_blocks_few K (C * J ^ 15) hε
  refine ⟨n₀, fun A hA hK t t' X Y ht ht' hXA hYA hX hY hsep s hs1 hs3 => ?_⟩
  obtain ⟨R, hRcard, hR⟩ := hC (topSet A J)
  have hRr : #R ≤ C * J ^ 15 := by
    refine hRcard.trans ?_
    have : #(topSet A J) ≤ J := by
      rw [card_topSet]
      exact min_le_left _ _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 15)
  have hs0 : 0 < s := by linarith
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hnc := occ_no_cross hJ ht ht' hXA hYA hX hY hsep
  -- the occupied cells
  have hOcc1 := card_le_of_no_cross _ hnc
  have hrow : #(((edges A J X Y).image (cell J t t' X Y)).image Prod.fst) ≤
      #X / (2 * J) + 1 := by
    have hsub : ((edges A J X Y).image (cell J t t' X Y)).image Prod.fst ⊆
        range (#X / (2 * J) + 1) := by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
      obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      have hx := (mem_product.1 (mem_filter.1 he).1).1
      rw [mem_range]
      have := pos_lt_card (u := U t) hx
      exact Nat.lt_succ_of_le (Nat.div_le_div_right this.le)
    simpa using card_le_card hsub
  have hcol : #(((edges A J X Y).image (cell J t t' X Y)).image Prod.snd) ≤
      #Y / (2 * J) + 1 := by
    have hsub : ((edges A J X Y).image (cell J t t' X Y)).image Prod.snd ⊆
        range (#Y / (2 * J) + 1) := by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
      obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      have hy := (mem_product.1 (mem_filter.1 he).1).2
      rw [mem_range]
      have := pos_lt_card (u := U t') hy
      exact Nat.lt_succ_of_le (Nat.div_le_div_right this.le)
    simpa using card_le_card hsub
  -- the bad cells
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (ℕ × ℕ), Bad = ((edges A J X Y).image
      (cell J t t' X Y)).filter fun c => ∃ P' Q' : Finset ℂ, #P' = 3 ∧ #Q' = 5 ∧
        P' ×ˢ Q' ⊆ cellEdges A J t t' X Y c := ⟨_, rfl⟩
  have hBadsub : Bad ⊆ (edges A J X Y).image (cell J t t' X Y) := by
    rw [hBad]
    exact filter_subset _ _
  have hBadmem : ∀ c ∈ Bad, ∃ P' Q' : Finset ℂ, #P' = 3 ∧ #Q' = 5 ∧
      P' ×ˢ Q' ⊆ cellEdges A J t t' X Y c := by
    intro c hc
    rw [hBad] at hc
    exact (mem_filter.1 hc).2
  have hBad1 := card_le_of_no_cross Bad fun c hc c' hc' => hnc c (hBadsub hc) c' (hBadsub hc')
  have hBadX : (#(Bad.image Prod.fst) : ℝ) ≤ ε * #A := by
    refine hn₀ A hA hK t X ht hXA hX (2 * J) (R.image fun G => dist (G.1 0) (G.1 1))
      (card_image_le.trans hRr) _ fun a ha => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
    obtain ⟨P', Q', hP, hQ, hsub⟩ := hBadmem c hc
    have hmem : ∀ p ∈ P', ∀ q ∈ Q', p ∈ X ∧ q ∈ Y ∧ dist p q ∈ topSet A J ∧
        pos X (U t) p / (2 * J) = c.1 ∧ pos Y (U t') q / (2 * J) = c.2 :=
      fun p hp q hq => (mem_cellEdges (e := (p, q))).1 (hsub (mem_product.2 ⟨hp, hq⟩))
    obtain ⟨q₀, hq₀⟩ := card_pos.1 (by omega : 0 < #Q')
    obtain ⟨p₀, hp₀⟩ := card_pos.1 (by omega : 0 < #P')
    obtain ⟨⟨x, hx, y, hy, hxy, hd⟩, -⟩ := pinned_of_k35 ht' hY hR hP hQ
      (fun q hq => (hmem p₀ hp₀ q hq).2.1) (fun p hp q hq => (hmem p hp q hq).2.2.1)
    exact ⟨x, (hmem x hx q₀ hq₀).1, y, (hmem y hy q₀ hq₀).1, (hmem x hx q₀ hq₀).2.2.2.1,
      (hmem y hy q₀ hq₀).2.2.2.1, hxy, hd⟩
  have hBadY : (#(Bad.image Prod.snd) : ℝ) ≤ ε * #A := by
    refine hn₀ A hA hK t' Y ht' hYA hY (2 * J) (R.image fun G => dist (G.2 0) (G.2 1))
      (card_image_le.trans hRr) _ fun a ha => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
    obtain ⟨P', Q', hP, hQ, hsub⟩ := hBadmem c hc
    have hmem : ∀ p ∈ P', ∀ q ∈ Q', p ∈ X ∧ q ∈ Y ∧ dist p q ∈ topSet A J ∧
        pos X (U t) p / (2 * J) = c.1 ∧ pos Y (U t') q / (2 * J) = c.2 :=
      fun p hp q hq => (mem_cellEdges (e := (p, q))).1 (hsub (mem_product.2 ⟨hp, hq⟩))
    obtain ⟨p₀, hp₀⟩ := card_pos.1 (by omega : 0 < #P')
    obtain ⟨-, x, hx, y, hy, hxy, hd⟩ := pinned_of_k35 ht' hY hR hP hQ
      (fun q hq => (hmem p₀ hp₀ q hq).2.1) (fun p hp q hq => (hmem p hp q hq).2.2.1)
    exact ⟨x, (hmem p₀ hp₀ x hx).2.1, y, (hmem p₀ hp₀ y hy).2.1, (hmem p₀ hp₀ x hx).2.2.2.2,
      (hmem p₀ hp₀ y hy).2.2.2.2, hxy, hd⟩
  -- count
  have hcount := card_le_cells (E := edges A J X Y) (cell J t t' X Y) Bad
    (κ := 16 * J * s) (β := 2 * J * (2 * J)) (by positivity)
    (fun c _ hc => card_cellEdges_good hJ ht ht' hX hY c (fun hex => hc (by
      rw [hBad]
      exact mem_filter.2 ⟨‹_›, hex⟩)) hs1 hs3)
    (fun c _ => by exact_mod_cast card_cellEdges_le (A := A) hJ ht ht' hX hY c) hBadsub
  -- arithmetic
  have hX' : ((#X / (2 * J) : ℕ) : ℝ) ≤ (#X : ℝ) / (2 * J) := by
    have := Nat.cast_div_le (α := ℝ) (m := #X) (n := 2 * J)
    push_cast at this
    exact this
  have hY' : ((#Y / (2 * J) : ℕ) : ℝ) ≤ (#Y : ℝ) / (2 * J) := by
    have := Nat.cast_div_le (α := ℝ) (m := #Y) (n := 2 * J)
    push_cast at this
    exact this
  have hOccR : (#((edges A J X Y).image (cell J t t' X Y)) : ℝ) ≤
      2 * ((#X : ℝ) / (2 * J) + 1) + 2 * ((#Y : ℝ) / (2 * J) + 1) := by
    have h1 : (#((edges A J X Y).image (cell J t t' X Y)) : ℝ) ≤
        2 * ((#X / (2 * J) : ℕ) + 1) + 2 * ((#Y / (2 * J) : ℕ) + 1) := by
      exact_mod_cast hOcc1.trans (by omega)
    linarith
  have hBadR : (#Bad : ℝ) ≤ 4 * (ε * #A) := by
    have h1 : (#Bad : ℝ) ≤ 2 * #(Bad.image Prod.fst) + 2 * #(Bad.image Prod.snd) := by
      exact_mod_cast hBad1
    linarith
  have hJs : (0 : ℝ) ≤ 16 * J * s := by positivity
  have h1 := mul_le_mul_of_nonneg_right hOccR hJs
  have h2 := mul_le_mul_of_nonneg_right hBadR (by positivity : (0 : ℝ) ≤ 2 * J * (2 * J))
  have e1 : (2 * ((#X : ℝ) / (2 * J) + 1) + 2 * ((#Y : ℝ) / (2 * J) + 1)) * (16 * J * s) =
      16 * s * (#X + #Y) + 64 * J * s := by
    field_simp
    ring
  have e2 : 4 * (ε * #A) * (2 * (J : ℝ) * (2 * J)) = 16 * J ^ 2 * ε * #A := by ring
  rw [e1] at h1
  rw [e2] at h2
  linarith

end RareDistances.FewAux
