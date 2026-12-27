/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.Hexagons

/-!
# Pairs of opposite skew triples and the coverings of the hexagons

Every skew triple `τ` has a unique opposite skew triple `τ'` (`opposite_iff_antipodal`), the
three lines meeting every line of `τ`, and `τ'` is the vertex of the hexagon of `τ` opposite to
`τ`. The `720` skew triples thus fall into `360` pairs of opposite triples. They also fall into
`240` triangles of pairwise skew-matched triples (`matchedSetoid`), and into the `120` hexagons
(`card_hexagons`).

## Main results

* `card_oppositePairs`: there are `360` pairs of opposite skew triples, and every skew triple lies
  in exactly one of them;
* `coverings_cartesian`: the maps from the skew triples to the pairs of opposite triples and to
  the triangles of skew-matched triples, and from both to the hexagons, are coverings of degrees
  `2`, `3` (the opposite pairs of a hexagon), `3` and `2` (the triangles of a hexagon); the two
  composite maps are the hexagon of a triple; and the square is cartesian: a skew triple is
  determined by its triangle and its pair of opposite triples, which can be any triangle and any
  pair over the same hexagon.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

open Function

instance (τ σ : Finset (Fin 27)) : Decidable (Opposite τ σ) := by
  unfold Opposite
  infer_instance

theorem Opposite.symm {τ σ : Finset (Fin 27)} (h : Opposite τ σ) : Opposite σ τ :=
  fun x hx y hy => (h y hy x hx).symm

theorem Opposite.ne {τ σ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) (h : Opposite τ σ) :
    τ ≠ σ := by
  rintro rfl
  obtain ⟨x, hx⟩ : τ.Nonempty := Finset.card_pos.1 (by rw [(mem_skewTriples.1 hτ).1]; omega)
  exact meetGraph.irrefl (h x hx x hx)

/-! ## The `360` pairs of opposite skew triples -/

/-- The pairs of opposite skew triples. -/
def oppositePairs : Finset (Finset (Finset (Fin 27))) :=
  (skewTriples.powersetCard 2).filter
    fun P => ∀ τ ∈ P, ∀ σ ∈ P, τ ≠ σ → Opposite τ σ

theorem oppositePairs_filter_mem {τ σ : Finset (Fin 27)} (hτ : τ ∈ skewTriples)
    (hσ : σ ∈ skewTriples) (ho : Opposite τ σ)
    (hu : ∀ σ', σ' ∈ skewTriples ∧ Opposite τ σ' → σ' = σ) :
    oppositePairs.filter (τ ∈ ·) = {{τ, σ}} := by
  ext P
  rw [Finset.mem_filter, Finset.mem_singleton, oppositePairs, Finset.mem_filter,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨hP, h2⟩, hopp⟩, hτP⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    rcases Finset.mem_insert.1 hτP with rfl | hb
    · rw [hu b ⟨hP (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]),
        hopp _ (Finset.mem_insert_self _ _) b (by simp only [Finset.mem_insert,
          Finset.mem_singleton, or_true]) hab⟩]
    · rw [Finset.mem_singleton] at hb
      subst hb
      rw [hu a ⟨hP (Finset.mem_insert_self _ _), (hopp a (Finset.mem_insert_self _ _) τ
        (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]) hab).symm⟩,
        Finset.pair_comm]
  · rintro rfl
    have hne := ho.ne hτ
    refine ⟨⟨⟨fun x hx => ?_, Finset.card_pair hne⟩, fun a ha b hb hab => ?_⟩,
      Finset.mem_insert_self _ _⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hτ
      · rw [Finset.mem_singleton.1 hx]
        exact hσ
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [absurd rfl hab, ho, ho.symm, absurd rfl hab]

/-- **The pairs of opposite skew triples.** There are `360` pairs of opposite skew triples, and
every skew triple lies in exactly one of them. -/
theorem card_oppositePairs :
    oppositePairs.card = 360 ∧
      ∀ τ ∈ skewTriples, (oppositePairs.filter (τ ∈ ·)).card = 1 := by
  have hn : ∀ τ ∈ skewTriples, (oppositePairs.filter (τ ∈ ·)).card = 1 := fun τ hτ => by
    obtain ⟨σ, ⟨hσ, ho⟩, hu⟩ := opposite_iff_antipodal.2 τ hτ
    rw [oppositePairs_filter_mem hτ hσ ho hu, Finset.card_singleton]
  refine ⟨?_, hn⟩
  have h := Finset.card_mul_eq_card_mul (s := oppositePairs) (t := skewTriples)
    (r := fun P τ => τ ∈ P) (m := 2) (n := 1) (fun P hP => ?_) (fun τ hτ => hn τ hτ)
  · rw [card_skewTriples] at h
    omega
  · rw [oppositePairs, Finset.mem_filter, Finset.mem_powersetCard] at hP
    rw [Finset.bipartiteAbove, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hP.1.1,
      hP.1.2]

/-! ## The diagram of coverings -/

theorem opposite_hexE (h : meetGraph ≃g meetGraph) (i : Fin 6) (σ : {τ // τ ∈ skewTriples}) :
    Opposite (hexE h i).val σ.val ↔ σ = hexE h (i + 3) :=
  (opposite_hex h i σ.property).trans ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

/-- Two skew triples are equal or opposite. -/
def oppositeOrEq (τ σ : {τ // τ ∈ skewTriples}) : Prop := τ = σ ∨ Opposite τ.val σ.val

theorem oppositeOrEq_equivalence : Equivalence oppositeOrEq where
  refl _ := Or.inl rfl
  symm := fun {_ _} h => h.elim (fun e => Or.inl e.symm) fun o => Or.inr o.symm
  trans := fun {τ σ ρ} h1 h2 => by
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    left
    obtain ⟨h, rfl⟩ := exists_hexE σ
    rw [(opposite_hexE h 0 τ).1 h1.symm, (opposite_hexE h 0 ρ).1 h2]

/-- The setoid of the pairs of opposite skew triples. -/
def oppositeSetoid : Setoid {τ // τ ∈ skewTriples} :=
  ⟨oppositeOrEq, oppositeOrEq_equivalence⟩

/-- The pairs of opposite skew triples, as a quotient. -/
abbrev OppositePair := Quotient oppositeSetoid

/-- The triangles of pairwise skew-matched triples, as a quotient. -/
abbrev MatchedTriangle := Quotient matchedSetoid

/-- The hexagons of skew-joined triples. -/
abbrev Hexagon := tripleGraph.ConnectedComponent

theorem connectedComponentMk_hexE (h : meetGraph ≃g meetGraph) (i j : Fin 6) :
    tripleGraph.connectedComponentMk (hexE h i) =
      tripleGraph.connectedComponentMk (hexE h j) :=
  SimpleGraph.ConnectedComponent.eq.2 ((reachable_hex h i _).2 ⟨j, rfl⟩)

/-- The hexagon of a triangle of skew-matched triples. -/
def triangleHexagon : MatchedTriangle → Hexagon :=
  Quotient.lift tripleGraph.connectedComponentMk fun τ σ (hb : matchedOrEq τ σ) => by
    obtain ⟨h, rfl⟩ := exists_hexE τ
    obtain ⟨j, rfl, -⟩ := (matchedOrEq_hex h 0 σ).1 hb
    exact connectedComponentMk_hexE h 0 j

/-- The hexagon of a pair of opposite skew triples. -/
def pairHexagon : OppositePair → Hexagon :=
  Quotient.lift tripleGraph.connectedComponentMk fun τ σ (ho : oppositeOrEq τ σ) => by
    rcases ho with rfl | ho
    · rfl
    obtain ⟨h, rfl⟩ := exists_hexE τ
    rw [(opposite_hexE h 0 σ).1 ho]
    exact connectedComponentMk_hexE h 0 _

/-- The fibres of `g ∘ f` as a sum of the fibres of `f` over those of `g`. -/
def fibreCompEquiv {α β γ : Type*} (f : α → β) (g : β → γ) (c : γ) :
    {a // g (f a) = c} ≃ Σ b : {b // g b = c}, {a // f a = b.val} where
  toFun a := ⟨⟨f a.val, a.property⟩, ⟨a.val, rfl⟩⟩
  invFun x := ⟨x.2.val, by rw [x.2.property]; exact x.1.property⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ => by
    dsimp only at ha
    subst ha
    rfl

theorem card_fibre_comp {α β γ : Type*} [Finite α] [Finite β] (f : α → β) (g : β → γ)
    (c : γ) {m : ℕ} (hf : ∀ b, Nat.card {a // f a = b} = m) :
    Nat.card {a // g (f a) = c} = Nat.card {b // g b = c} * m := by
  have : Fintype {b // g b = c} := Fintype.ofFinite _
  rw [Nat.card_congr (fibreCompEquiv f g c), Nat.card_sigma,
    Finset.sum_congr rfl fun b _ => hf b.val, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

theorem card_hexagon_fibre (c : Hexagon) :
    Nat.card {τ : {τ // τ ∈ skewTriples} // tripleGraph.connectedComponentMk τ = c} = 6 := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ τ
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have hb : Bijective fun j => (⟨hexE h j, connectedComponentMk_hexE h j 0⟩ :
      {τ : {τ // τ ∈ skewTriples} //
        tripleGraph.connectedComponentMk τ = tripleGraph.connectedComponentMk (hexE h 0)}) := by
    refine ⟨fun i j e => ?_, fun σ => ?_⟩
    · exact (hexE h).injective (Subtype.ext_iff.1 e)
    · obtain ⟨j, e⟩ := (reachable_hex h 0 σ.val).1
        (SimpleGraph.ConnectedComponent.eq.1 σ.property).symm
      exact ⟨j, Subtype.ext e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_triangle_fibre (t : MatchedTriangle) :
    Nat.card {τ : {τ // τ ∈ skewTriples} // Quotient.mk matchedSetoid τ = t} = 3 := by
  induction t using Quotient.ind with | _ τ
  rw [← card_matchedOrEq τ]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun σ =>
    Quotient.eq.trans ⟨matchedOrEq_equivalence.symm, matchedOrEq_equivalence.symm⟩)

theorem card_pair_fibre (P : OppositePair) :
    Nat.card {τ : {τ // τ ∈ skewTriples} // Quotient.mk oppositeSetoid τ = P} = 2 := by
  induction P using Quotient.ind with | _ τ
  obtain ⟨h, rfl⟩ := exists_hexE τ
  have hne : hexE h 0 ≠ hexE h (0 + 3) := fun e => absurd ((hexE h).injective e) (by decide)
  have e : ∀ σ : {τ // τ ∈ skewTriples},
      Quotient.mk oppositeSetoid σ = Quotient.mk oppositeSetoid (hexE h 0) ↔
        σ ∈ ({hexE h 0, hexE h (0 + 3)} : Finset _) := fun σ => by
    rw [Quotient.eq, Finset.mem_insert, Finset.mem_singleton]
    change oppositeOrEq σ _ ↔ _
    constructor
    · rintro (rfl | ho)
      · exact Or.inl rfl
      · exact Or.inr ((opposite_hexE h 0 σ).1 ho.symm)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ((opposite_hexE h 0 _).2 rfl).symm
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_pair hne]

theorem parity_or_antipode : ∀ j : Fin 6, j.val % 2 = (0 : Fin 6).val % 2 ∨
    (j + 3).val % 2 = (0 : Fin 6).val % 2 := by
  decide

/-- **The cartesian square of coverings.** The fibres of the maps from the skew triples to the
pairs of opposite triples, from those pairs to the hexagons, from the skew triples to the
triangles of skew-matched triples, and from those triangles to the hexagons have `2`, `3`, `3` and
`2` elements; both composite maps send a skew triple to its hexagon; and a skew triple is
determined by its triangle and its pair of opposite triples, which can be any triangle and any
pair over the same hexagon. -/
theorem coverings_cartesian :
    (∀ P : OppositePair,
      Nat.card {τ : {τ // τ ∈ skewTriples} // Quotient.mk oppositeSetoid τ = P} = 2) ∧
    (∀ c : Hexagon, Nat.card {P : OppositePair // pairHexagon P = c} = 3) ∧
    (∀ t : MatchedTriangle,
      Nat.card {τ : {τ // τ ∈ skewTriples} // Quotient.mk matchedSetoid τ = t} = 3) ∧
    (∀ c : Hexagon, Nat.card {t : MatchedTriangle // triangleHexagon t = c} = 2) ∧
    (∀ τ, triangleHexagon (Quotient.mk _ τ) = pairHexagon (Quotient.mk _ τ)) ∧
    Bijective fun τ : {τ // τ ∈ skewTriples} =>
      (⟨(Quotient.mk matchedSetoid τ, Quotient.mk oppositeSetoid τ), rfl⟩ :
        {q : MatchedTriangle × OppositePair // triangleHexagon q.1 = pairHexagon q.2}) := by
  refine ⟨card_pair_fibre, fun c => ?_, card_triangle_fibre, fun c => ?_, fun _ => rfl,
    ⟨?_, ?_⟩⟩
  · have := card_fibre_comp (Quotient.mk oppositeSetoid) pairHexagon c card_pair_fibre
    have e : Nat.card {τ : {τ // τ ∈ skewTriples} //
        pairHexagon (Quotient.mk oppositeSetoid τ) = c} = 6 := card_hexagon_fibre c
    have h2 : Nat.card {P : OppositePair // pairHexagon P = c} * 2 = 6 := by
      rw [← e]
      exact this.symm
    omega
  · have := card_fibre_comp (Quotient.mk matchedSetoid) triangleHexagon c card_triangle_fibre
    have e : Nat.card {τ : {τ // τ ∈ skewTriples} //
        triangleHexagon (Quotient.mk matchedSetoid τ) = c} = 6 := card_hexagon_fibre c
    have h2 : Nat.card {t : MatchedTriangle // triangleHexagon t = c} * 3 = 6 := by
      rw [← e]
      exact this.symm
    omega
  · intro τ σ e
    have e1 := Quotient.eq.1 (congrArg (fun q => q.val.1) e)
    have e2 := Quotient.eq.1 (congrArg (fun q => q.val.2) e)
    change matchedOrEq τ σ at e1
    change oppositeOrEq τ σ at e2
    rcases e2 with e2 | e2
    · exact e2
    obtain ⟨h, rfl⟩ := exists_hexE τ
    rw [(opposite_hexE h 0 σ).1 e2] at e1
    obtain ⟨j, hj, hp⟩ := (matchedOrEq_hex h 0 _).1 e1
    rw [← (hexE h).injective hj] at hp
    exact absurd hp (by decide)
  · rintro ⟨⟨t, P⟩, hq⟩
    induction t using Quotient.ind with | _ τ
    induction P using Quotient.ind with | _ σ
    obtain ⟨h, rfl⟩ := exists_hexE τ
    obtain ⟨j, rfl⟩ := (reachable_hex h 0 σ).1 (SimpleGraph.ConnectedComponent.eq.1 hq)
    rcases parity_or_antipode j with hj | hj
    · refine ⟨hexE h j, Subtype.ext (Prod.ext ?_ rfl)⟩
      exact Quotient.sound
        (matchedOrEq_equivalence.symm ((matchedOrEq_hex h 0 _).2 ⟨j, rfl, hj⟩))
    · refine ⟨hexE h (j + 3), Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact Quotient.sound
          (matchedOrEq_equivalence.symm ((matchedOrEq_hex h 0 _).2 ⟨j + 3, rfl, hj⟩))
      · exact Quotient.sound (Or.inr ((opposite_hexE h j _).2 rfl).symm)

end LeanPool.TwentySevenLines
