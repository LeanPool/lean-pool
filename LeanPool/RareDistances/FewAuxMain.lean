/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.FewAuxPair
public import LeanPool.RareDistances.FewAuxArcs

/-!
Lemma 5.1 (Few layers), auxiliary file 8: the proof.

* `long_edges`: for large `n`, every top-`J` length is at least half of any distance of `A`
  (in particular half the diameter), by Lemma 3.1;
* `count_core`: the edges within `B_I` either have an end among the first or last `J` points
  of an arc, or join the interiors of two arcs facing each other;
* `few_layers`: Lemma 5.1, with exactly the statement of `RareDistances.few_layers`.

Overview of the files `FewAux*` (in import order).

* `FewAuxKST`: Kővári–Sós–Turán for `K_{3,m+1}` (`kst3`) and the count of cells
  (`card_le_of_no_cross`): a set of cells with no two cells `(a, b)`, `(a', b')` such that
  `a + 2 ≤ a'` and `b' + 2 ≤ b` has at most `2 (#rows + #columns)` elements.
* `FewAuxBasic`: frames `(U t, V t)`, positions `pos`, arcs `IsArc`, facing arcs `Sep`.
* `FewAuxStep1`: Step 1 (`interior_edge`) and the separation of Step 2 (`sep_of_edge`).
* `FewAuxPoly`: the polygon of Step 2 and the fact of Morić–Pritchard (`no_cross_pair`);
  no three points of an arc are collinear (`IsArc.not_collinear`).
* `FewAuxBad`: blocks containing two points at one of boundedly many distances are few, by
  Lemma 3.2 (`pinned_blocks_few`).
* `FewAuxPair`: the edges between two facing arcs (`pair_bound`); bad cells are handled with
  `classes35` (`pinned_of_k35`).
* `FewAuxArcs`: the arcs (`exists_arcs`).
* `FewAuxMain`: this file.

Notes:

* the diameter `Δ` is carried through (there is no scaling);
* arcs are defined by supporting lines and windows, and their number per layer is an
  unspecified absolute constant `M₀` (compactness of the circle), so `C₀ = 16 M₀² + 1` is
  not explicit;
* the polygon of Step 2 consists of the two whole arcs `X ∪ Y`; the interiors `X°`, `Y°` are
  used only to find one edge between interior points, which makes the arcs face each other;
* in Step 4 a cell is bad if it contains a `K_{3,5}` (three points on `X`, five on `Y`); the
  classes of such configurations are bounded by `classes35`, and the other cells are
  `K_{3,5}`-free;
* in Step 4 the sub-chains of length at most `ℓ` have one point (`B = 1` in Lemma 3.2).
-/

@[expose] public section

open Finset

namespace RareDistances.FewAux

open scoped Real

/-! ### Partners of a point -/

open scoped Classical in
/-- A point has `o(n)` partners at top-`J` distances, as they lie on `J` circles. -/
theorem card_partners {A : Finset ℂ} {J : ℕ} {c : ℝ}
    (hc : ∀ (z : ℂ) (ρ : ℝ), (#(A.filter fun p => dist p z = ρ) : ℝ) < c * #A) (p : ℂ) :
    (#(A.filter fun q => dist p q ∈ topSet A J) : ℝ) ≤ J * (c * #A) := by
  have hsub : (A.filter fun q => dist p q ∈ topSet A J) ⊆
      (topSet A J).biUnion fun δ => A.filter fun q => dist q p = δ := by
    intro q hq
    obtain ⟨hqA, hd⟩ := mem_filter.1 hq
    exact mem_biUnion.2 ⟨_, hd, mem_filter.2 ⟨hqA, dist_comm q p⟩⟩
  have h1 : #(A.filter fun q => dist p q ∈ topSet A J) ≤
      ∑ δ ∈ topSet A J, #(A.filter fun q => dist q p = δ) :=
    (card_le_card hsub).trans card_biUnion_le
  have h2 : (#(A.filter fun q => dist p q ∈ topSet A J) : ℝ) ≤
      ∑ δ ∈ topSet A J, (#(A.filter fun q => dist q p = δ) : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ δ ∈ topSet A J, (#(A.filter fun q => dist q p = δ) : ℝ) ≤
      ∑ _δ ∈ topSet A J, c * #A := sum_le_sum fun δ _ => (hc p δ).le
  rw [sum_const, nsmul_eq_mul] at h3
  have h4 : (#(topSet A J) : ℝ) ≤ J := by
    have : #(topSet A J) ≤ J := by
      rw [card_topSet]
      exact min_le_left _ _
    exact_mod_cast this
  have h5 : 0 ≤ c * #A := (Nat.cast_nonneg _).trans (hc 0 0).le
  have := mul_le_mul_of_nonneg_right h4 h5
  linarith

open scoped Classical in
theorem card_bd_edges {A : Finset ℂ} {J : ℕ} {c : ℝ}
    (hc : ∀ (z : ℂ) (ρ : ℝ), (#(A.filter fun p => dist p z = ρ) : ℝ) < c * #A)
    (Bd : Finset ℂ) :
    (#((Bd ×ˢ A).filter fun e => dist e.1 e.2 ∈ topSet A J) : ℝ) ≤ #Bd * (J * (c * #A)) := by
  have h1 := card_eq_sum_deg Bd A ((Bd ×ˢ A).filter fun e => dist e.1 e.2 ∈ topSet A J)
    (filter_subset _ _)
  have h2 : ∀ p ∈ Bd, (#(A.filter fun q =>
      (p, q) ∈ (Bd ×ˢ A).filter fun e => dist e.1 e.2 ∈ topSet A J) : ℝ) ≤ J * (c * #A) := by
    intro p _
    refine le_trans ?_ (card_partners hc p)
    have hsub : (A.filter fun q =>
        (p, q) ∈ (Bd ×ˢ A).filter fun e => dist e.1 e.2 ∈ topSet A J) ⊆
        A.filter fun q => dist p q ∈ topSet A J := by
      intro q hq
      obtain ⟨hqA, hq2⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨hqA, (mem_filter.1 hq2).2⟩
    exact_mod_cast card_le_card hsub
  rw [h1]
  push_cast
  calc _ ≤ ∑ _p ∈ Bd, ((J : ℝ) * (c * #A)) := sum_le_sum h2
    _ = #Bd * (J * (c * #A)) := by rw [sum_const, nsmul_eq_mul]

/-! ### Edges are long -/

open scoped Classical in
/-- **Edges are long.** For large `n`, every top-`J` length is at least half of every
distance between two points of `A`. -/
theorem long_edges (K J : ℕ) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      ∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ topSet A J, dist a b / 2 ≤ d := by
  obtain ⟨n₁, hn₁⟩ := no_heavy_circle K (c := 1 / (4 * ((J : ℝ) + 1))) (by positivity)
  refine ⟨max n₁ 5, fun A hA hK a ha b hb d hd => ?_⟩
  have hc := hn₁ A ((le_max_left _ _).trans hA) hK
  have hA5 : 5 ≤ #A := (le_max_right _ _).trans hA
  by_contra hcon
  rw [not_le] at hcon
  have hdr := (mem_topSet.1 hd).2
  have hsub : A ⊆ ({a, b} ∪ A.filter fun p => dist a p ∈ topSet A J) ∪
      A.filter fun p => dist b p ∈ topSet A J := by
    intro p hp
    by_cases hpa : p = a
    · exact mem_union_left _ (mem_union_left _ (by rw [hpa]; simp))
    by_cases hpb : p = b
    · exact mem_union_left _ (mem_union_left _ (by rw [hpb]; simp))
    by_cases hfar : d < dist a p
    · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hp, ?_⟩))
      have hmem : dist a p ∈ distSet A := mem_distSet.2 ⟨a, ha, p, hp, Ne.symm hpa, rfl⟩
      exact mem_topSet.2 ⟨hmem, (rank_lt_rank hmem hfar).trans hdr⟩
    · refine mem_union_right _ (mem_filter.2 ⟨hp, ?_⟩)
      have htri := dist_triangle a p b
      have hfar' : d < dist b p := by
        rw [dist_comm b p]
        linarith [not_lt.1 hfar]
      have hmem : dist b p ∈ distSet A := mem_distSet.2 ⟨b, hb, p, hp, Ne.symm hpb, rfl⟩
      exact mem_topSet.2 ⟨hmem, (rank_lt_rank hmem hfar').trans hdr⟩
  have h1 : #A ≤ 2 + #(A.filter fun p => dist a p ∈ topSet A J) +
      #(A.filter fun p => dist b p ∈ topSet A J) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine Nat.add_le_add_right ((card_union_le _ _).trans ?_) _
    exact Nat.add_le_add_right (card_le_two (a := a) (b := b)) _
  have h2 : (#A : ℝ) ≤ 2 + #(A.filter fun p => dist a p ∈ topSet A J) +
      #(A.filter fun p => dist b p ∈ topSet A J) := by exact_mod_cast h1
  have h3 := card_partners (J := J) hc a
  have h4 := card_partners (J := J) hc b
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have h5 : (J : ℝ) * (1 / (4 * ((J : ℝ) + 1)) * #A) ≤ #A / 4 := by
    have e : (J : ℝ) * (1 / (4 * ((J : ℝ) + 1)) * #A) = (J : ℝ) / ((J : ℝ) + 1) * (#A / 4) := by
      field_simp
    rw [e]
    have : (J : ℝ) / ((J : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  have h6 : (5 : ℝ) ≤ #A := by exact_mod_cast hA5
  linarith

/-! ### Interior points of an arc -/

open scoped Classical in
theorem card_pos_lt {X : Finset ℂ} {u : ℂ → ℝ} (hu : Set.InjOn u X) (J : ℕ) :
    #(X.filter fun p => pos X u p < J) ≤ J := by
  have h1 : (X.filter fun p => pos X u p < J).image (pos X u) ⊆ range J := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hj
    exact mem_range.2 (mem_filter.1 hz).2
  have h2 := card_le_card h1
  rwa [card_image_of_injOn ((pos_injOn hu).mono (coe_subset.2 (filter_subset _ _))),
    card_range] at h2

open scoped Classical in
/-- `p` has at least `J` points of the arc `a` on either side. -/
def IsInterior (J : ℕ) (a : ℂ × Finset ℂ) (p : ℂ) : Prop :=
  J ≤ #(a.2.filter fun z => U a.1 z < U a.1 p) ∧ J ≤ #(a.2.filter fun z => U a.1 p < U a.1 z)

open scoped Classical in
theorem card_not_interior {J : ℕ} {a : ℂ × Finset ℂ} (ha1 : ‖a.1‖ = 1) (ha : IsArc a.1 a.2) :
    #(a.2.filter fun p => ¬ IsInterior J a p) ≤ 2 * J := by
  have hinj := ha.U_injOn ha1
  have hinj' : Set.InjOn (fun z => -U a.1 z) a.2 := fun z hz z' hz' h =>
    hinj hz hz' (neg_injective h)
  have hsub : (a.2.filter fun p => ¬ IsInterior J a p) ⊆
      (a.2.filter fun p => pos a.2 (U a.1) p < J) ∪
        (a.2.filter fun p => pos a.2 (fun z => -U a.1 z) p < J) := by
    intro p hp
    obtain ⟨hpX, hpn⟩ := mem_filter.1 hp
    rw [mem_union, mem_filter, mem_filter]
    by_contra hcon
    rw [not_or] at hcon
    apply hpn
    constructor
    · have h1 : ¬ pos a.2 (U a.1) p < J := fun h => hcon.1 ⟨hpX, h⟩
      exact not_lt.1 h1
    · have h1 : ¬ pos a.2 (fun z => -U a.1 z) p < J := fun h => hcon.2 ⟨hpX, h⟩
      have e : (a.2.filter fun z => U a.1 p < U a.1 z) =
          a.2.filter fun z => -U a.1 z < -U a.1 p :=
        filter_congr fun z _ => neg_lt_neg_iff.symm
      rw [e]
      exact not_lt.1 h1
  calc #(a.2.filter fun p => ¬ IsInterior J a p)
      ≤ #((a.2.filter fun p => pos a.2 (U a.1) p < J) ∪
          (a.2.filter fun p => pos a.2 (fun z => -U a.1 z) p < J)) := card_le_card hsub
    _ ≤ #(a.2.filter fun p => pos a.2 (U a.1) p < J) +
          #(a.2.filter fun p => pos a.2 (fun z => -U a.1 z) p < J) := card_union_le _ _
    _ ≤ J + J := Nat.add_le_add (card_pos_lt hinj J) (card_pos_lt hinj' J)
    _ = 2 * J := by ring

/-! ### The count -/

open scoped Classical in
/-- The edges within `B_I`: those with an end among the first or last `J` points of an arc
are few by Lemma 3.1; the others join two arcs facing each other. -/
theorem count_core {A : Finset ℂ} {I J : ℕ} (𝒳 : Finset (ℂ × Finset ℂ)) {Δ : ℝ}
    (h𝒳 : ∀ a ∈ 𝒳, ‖a.1‖ = 1 ∧ a.2 ⊆ A ∧ IsArc a.1 a.2 ∧
      ∀ z ∈ a.2, ∀ z' ∈ a.2, |U a.1 z' - U a.1 z| ≤ Δ / 40)
    (hcov : ∀ p ∈ outer A I, ∃ a ∈ 𝒳, p ∈ a.2)
    (hdiam : ∀ z ∈ A, ∀ z' ∈ A, dist z z' ≤ Δ) (hlong : ∀ d ∈ topSet A J, Δ / 2 ≤ d) {c : ℝ}
    (hc : ∀ (z : ℂ) (ρ : ℝ), (#(A.filter fun p => dist p z = ρ) : ℝ) < c * #A) {P : ℝ}
    (hP : ∀ a ∈ 𝒳, ∀ b ∈ 𝒳, Sep a.1 b.1 a.2 b.2 → (#(edges A J a.2 b.2) : ℝ) ≤ P)
    (hP0 : 0 ≤ P) :
    (#((outer A I).offDiag.filter fun e => dist e.1 e.2 ∈ topSet A J) : ℝ) ≤
      2 * (#𝒳 * (2 * J)) * (J * (c * #A)) + (#𝒳 : ℝ) ^ 2 * P := by
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset ℂ,
      Bd = 𝒳.biUnion fun a => a.2.filter fun p => ¬ IsInterior J a p := ⟨_, rfl⟩
  have hBdcard : #Bd ≤ #𝒳 * (2 * J) := by
    rw [hBd]
    refine card_biUnion_le.trans ?_
    calc ∑ a ∈ 𝒳, #(a.2.filter fun p => ¬ IsInterior J a p)
        ≤ ∑ _a ∈ 𝒳, 2 * J :=
          sum_le_sum fun a ha => card_not_interior (h𝒳 a ha).1 (h𝒳 a ha).2.2.1
      _ = #𝒳 * (2 * J) := by rw [sum_const, smul_eq_mul]
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : Finset (ℂ × ℂ),
      E₁ = (Bd ×ˢ A).filter fun e => dist e.1 e.2 ∈ topSet A J := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ((ℂ × Finset ℂ) × (ℂ × Finset ℂ)),
      S = (𝒳 ×ˢ 𝒳).filter fun ab => Sep ab.1.1 ab.2.1 ab.1.2 ab.2.2 := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ E₃ : Finset (ℂ × ℂ),
      E₃ = S.biUnion fun ab => edges A J ab.1.2 ab.2.2 := ⟨_, rfl⟩
  have hsub : ((outer A I).offDiag.filter fun e => dist e.1 e.2 ∈ topSet A J) ⊆
      E₁ ∪ E₁.image Prod.swap ∪ E₃ := by
    intro e he
    obtain ⟨heo, hed⟩ := mem_filter.1 he
    obtain ⟨hp, hq, -⟩ := mem_offDiag.1 heo
    obtain ⟨a, ha, hpa⟩ := hcov _ hp
    obtain ⟨b, hb, hqb⟩ := hcov _ hq
    have hpA := outer_subset A I hp
    have hqA := outer_subset A I hq
    by_cases hpi : IsInterior J a e.1
    · by_cases hqi : IsInterior J b e.2
      · have hsep : Sep a.1 b.1 a.2 b.2 :=
          sep_of_edge (h𝒳 a ha).1 (h𝒳 b hb).1 (h𝒳 a ha).2.1 (h𝒳 b hb).2.1 (h𝒳 a ha).2.2.1
            (h𝒳 b hb).2.2.1 hdiam (h𝒳 a ha).2.2.2 (h𝒳 b hb).2.2.2 hpa hqb hpi.1 hpi.2 hqi.1
            hqi.2 hed (hlong _ hed)
        refine mem_union_right _ ?_
        rw [hE₃, hS]
        exact mem_biUnion.2 ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hsep⟩,
          mem_filter.2 ⟨mem_product.2 ⟨hpa, hqb⟩, hed⟩⟩
      · refine mem_union_left _ (mem_union_right _ ?_)
        refine mem_image.2 ⟨(e.2, e.1), ?_, rfl⟩
        rw [hE₁]
        refine mem_filter.2 ⟨mem_product.2 ⟨?_, hpA⟩, by rw [dist_comm]; exact hed⟩
        rw [hBd]
        exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨hqb, hqi⟩⟩
    · refine mem_union_left _ (mem_union_left _ ?_)
      rw [hE₁]
      refine mem_filter.2 ⟨mem_product.2 ⟨?_, hqA⟩, hed⟩
      rw [hBd]
      exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨hpa, hpi⟩⟩
  have h1 : (#E₁ : ℝ) ≤ #Bd * (J * (c * #A)) := by
    rw [hE₁]
    exact card_bd_edges hc Bd
  have h1' : (#(E₁.image Prod.swap) : ℝ) ≤ #E₁ := by exact_mod_cast card_image_le
  have h3 : (#E₃ : ℝ) ≤ (#𝒳 : ℝ) ^ 2 * P := by
    have e1 : #E₃ ≤ ∑ ab ∈ S, #(edges A J ab.1.2 ab.2.2) := by
      rw [hE₃]
      exact card_biUnion_le
    have e2 : (#E₃ : ℝ) ≤ ∑ ab ∈ S, (#(edges A J ab.1.2 ab.2.2) : ℝ) := by exact_mod_cast e1
    have e3 : ∑ ab ∈ S, (#(edges A J ab.1.2 ab.2.2) : ℝ) ≤ ∑ _ab ∈ S, P := by
      refine sum_le_sum fun ab hab => ?_
      rw [hS] at hab
      exact hP ab.1 (mem_product.1 (mem_filter.1 hab).1).1 ab.2
        (mem_product.1 (mem_filter.1 hab).1).2 (mem_filter.1 hab).2
    rw [sum_const, nsmul_eq_mul] at e3
    have e4 : (#S : ℝ) ≤ (#𝒳 : ℝ) ^ 2 := by
      have : #S ≤ #𝒳 * #𝒳 := by
        rw [hS, ← card_product]
        exact card_le_card (filter_subset _ _)
      rw [sq]
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right e4 hP0
    linarith
  have h4 : (#((outer A I).offDiag.filter fun e => dist e.1 e.2 ∈ topSet A J) : ℝ) ≤
      #E₁ + #(E₁.image Prod.swap) + #E₃ := by
    have := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  have h5 : (#Bd : ℝ) ≤ #𝒳 * (2 * J) := by exact_mod_cast hBdcard
  have h6 : 0 ≤ (J : ℝ) * (c * #A) :=
    mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hc 0 0).le)
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  linarith

/-! ### Lemma 5.1 -/

open scoped Classical in
theorem div_bound {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) : q * (ε / (q + 1)) ≤ ε := by
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hq hε.le]

open scoped Classical in
theorem final_arith {n N Jr s ε c ε' E : ℝ} (hn0 : 0 ≤ n) (h1 : 4 * N * Jr ^ 2 * c ≤ ε)
    (h2 : 32 * N ^ 2 * Jr ^ 2 * ε' ≤ ε) (h3 : 128 * N ^ 2 * Jr * s ≤ ε * n)
    (hE : E ≤ 2 * (N * (2 * Jr)) * (Jr * (c * n)) +
      N ^ 2 * (32 * s * n + 64 * Jr * s + 16 * Jr ^ 2 * ε' * n)) :
    E ≤ 32 * N ^ 2 * s * n + 2 * ε * n := by
  have h4 := mul_le_mul_of_nonneg_right h1 hn0
  have h5 := mul_le_mul_of_nonneg_right h2 hn0
  linarith

open scoped Classical in
theorem few_layers_pos (M₀ : ℕ)
    (hM₀ : ∀ (A : Finset ℂ) (I : ℕ) (Δ : ℝ), 0 < Δ → (∀ z ∈ A, ∀ z' ∈ A, dist z z' ≤ Δ) →
      ∃ 𝒳 : Finset (ℂ × Finset ℂ), #𝒳 ≤ I * M₀ ∧
        (∀ a ∈ 𝒳, ‖a.1‖ = 1 ∧ a.2 ⊆ A ∧ IsArc a.1 a.2 ∧
          ∀ z ∈ a.2, ∀ z' ∈ a.2, |U a.1 z' - U a.1 z| ≤ Δ / 40) ∧
        ∀ p ∈ outer A I, ∃ a ∈ 𝒳, p ∈ a.2)
    (K I J : ℕ) (hJ : 1 ≤ J) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
      (#((outer A I).offDiag.filter fun e => dist e.1 e.2 ∈ topSet A J) : ℝ) ≤
        2 * ((16 * (M₀ : ℝ) ^ 2 + 1) * (I : ℝ) ^ 2 * (J : ℝ) ^ ((2 : ℝ) / 3) + ε) * #A := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (J : ℝ) ^ ((2 : ℝ) / 3) := ⟨_, rfl⟩
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hs1 : 1 ≤ s := by
    rw [hs]
    exact Real.one_le_rpow hJ1 (by norm_num)
  have hs3 : s ^ 3 = (J : ℝ) ^ 2 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have e : (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
  rw [← hs]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (I : ℝ) * M₀ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε / (4 * N * (J : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε / (32 * N ^ 2 * (J : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  have hb1 : 4 * N * (J : ℝ) ^ 2 * c ≤ ε := by
    rw [hc]
    exact div_bound hε (by positivity)
  have hb2 : 32 * N ^ 2 * (J : ℝ) ^ 2 * ε' ≤ ε := by
    rw [hε']
    exact div_bound hε (by positivity)
  obtain ⟨n₁, hn₁⟩ := no_heavy_circle K hc0
  obtain ⟨n₂, hn₂⟩ := long_edges K J
  obtain ⟨n₃, hn₃⟩ := pair_bound K J hJ hε'0
  refine ⟨max (max n₁ n₂) (max n₃ (max ⌈128 * N ^ 2 * J * s / ε⌉₊ 2)), fun A hA hK => ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨⟨hA1, hA2⟩, hA3, hA4, hA5⟩ := hA
  have hn0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  -- a diameter
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < #A)
  obtain ⟨e, he, hmax⟩ := (A ×ˢ A).exists_max_image (fun e => dist e.1 e.2)
    ⟨(x, y), mem_product.2 ⟨hx, hy⟩⟩
  have hdiam : ∀ z ∈ A, ∀ z' ∈ A, dist z z' ≤ dist e.1 e.2 := fun z hz z' hz' =>
    hmax (z, z') (mem_product.2 ⟨hz, hz'⟩)
  have hΔ : 0 < dist e.1 e.2 := lt_of_lt_of_le (dist_pos.2 hxy) (hdiam x hx y hy)
  have hlong : ∀ d ∈ topSet A J, dist e.1 e.2 / 2 ≤ d :=
    hn₂ A hA2 hK e.1 (mem_product.1 he).1 e.2 (mem_product.1 he).2
  obtain ⟨𝒳, h𝒳card, h𝒳, hcov⟩ := hM₀ A I (dist e.1 e.2) hΔ hdiam
  have hs0 : 0 < s := by linarith
  have hP0 : (0 : ℝ) ≤ 32 * s * #A + 64 * J * s + 16 * (J : ℝ) ^ 2 * ε' * #A := by positivity
  have hcount := count_core 𝒳 h𝒳 hcov hdiam hlong (hn₁ A hA1 hK)
    (P := 32 * s * #A + 64 * J * s + 16 * (J : ℝ) ^ 2 * ε' * #A) (fun a ha b hb hsep => by
      have key := hn₃ A hA3 hK a.1 b.1 a.2 b.2 (h𝒳 a ha).1 (h𝒳 b hb).1 (h𝒳 a ha).2.1
        (h𝒳 b hb).2.1 (h𝒳 a ha).2.2.1 (h𝒳 b hb).2.2.1 hsep s hs1 hs3
      have h1 : (#a.2 : ℝ) ≤ #A := by exact_mod_cast card_le_card (h𝒳 a ha).2.1
      have h2 : (#b.2 : ℝ) ≤ #A := by exact_mod_cast card_le_card (h𝒳 b hb).2.1
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : (0 : ℝ) ≤ 16 * s)
      linarith) hP0
  -- arithmetic
  have h𝒳N : (#𝒳 : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast h𝒳card
  have h𝒳0 : (0 : ℝ) ≤ #𝒳 := Nat.cast_nonneg _
  have hn4 : 128 * N ^ 2 * J * s ≤ ε * #A := by
    have h1 : 128 * N ^ 2 * J * s / ε ≤ #A :=
      (Nat.le_ceil _).trans (by exact_mod_cast hA4)
    rw [div_le_iff₀ hε] at h1
    linarith
  have hJc : 0 ≤ (J : ℝ) * (c * #A) := by positivity
  have g1 : 2 * ((#𝒳 : ℝ) * (2 * J)) * (J * (c * #A)) ≤ 2 * (N * (2 * J)) * (J * (c * #A)) := by
    have := mul_le_mul_of_nonneg_right h𝒳N (by positivity : (0 : ℝ) ≤ 2 * (2 * J) * (J * (c * #A)))
    linarith
  have g2 : (#𝒳 : ℝ) ^ 2 * (32 * s * #A + 64 * J * s + 16 * (J : ℝ) ^ 2 * ε' * #A) ≤
      N ^ 2 * (32 * s * #A + 64 * J * s + 16 * (J : ℝ) ^ 2 * ε' * #A) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h𝒳0 h𝒳N 2) hP0
  have key := final_arith hn0 hb1 hb2 hn4 (hcount.trans (add_le_add g1 g2))
  have hextra : 0 ≤ 2 * (I : ℝ) ^ 2 * s * #A := by positivity
  rw [hN] at key
  linarith

open scoped Classical in
/-- **Lemma 5.1 (Few layers).** -/
theorem few_layers :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (K I J : ℕ) (ε : ℝ), 0 < ε →
      ∃ n₀ : ℕ, ∀ A : Finset ℂ, n₀ ≤ #A → rareCount A ≤ K →
        (#((outer A I).offDiag.filter fun e => dist e.1 e.2 ∈ topSet A J) : ℝ) ≤
          2 * (C₀ * (I : ℝ) ^ 2 * (J : ℝ) ^ ((2 : ℝ) / 3) + ε) * #A := by
  obtain ⟨M₀, hM₀⟩ := exists_arcs
  refine ⟨16 * (M₀ : ℝ) ^ 2 + 1, by positivity, fun K I J ε hε => ?_⟩
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine ⟨0, fun A _ _ => ?_⟩
    have hempty : ((outer A I).offDiag.filter fun e => dist e.1 e.2 ∈ topSet A 0) = ∅ :=
      filter_eq_empty_iff.2 fun e _ hd => absurd (mem_topSet.1 hd).2 (Nat.not_lt_zero _)
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  · exact few_layers_pos M₀ hM₀ K I J hJ ε hε

end RareDistances.FewAux
