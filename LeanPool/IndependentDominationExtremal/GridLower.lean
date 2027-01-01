/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.GridEnum
public import LeanPool.IndependentDominationExtremal.GridTags
public import LeanPool.IndependentDominationExtremal.Pair

/-!
# A lower bound on every independent dominating set of the grid family

Each side is a clique. A selected vertex on that side leaves three
coordinates hidden, whereas an empty side leaves all eight hidden.
The product of the two hidden bands has no selected neighbor at all,
so maximality forces the entire rectangle into the set.
-/

namespace MaxInd.Grid

variable {t : Nat}

/-- Coordinates missed by every selected vertex of side `b`. -/
@[expose] public def band (S : Vertex t → Prop) (b : Bool) (i : K) : Prop :=
  ∀ (a : K) (k : Fin (20*t)), S (.side b a k) → hidden i a

private theorem band_cases (S : Vertex t → Prop) (hi : independent adj S) (b : Bool) :
    (sz tags (band S b) = 3 ∧ ∃ a k, S (.side b a k)) ∨ sz tags (band S b) = 8 := by
  by_cases hs : ∃ a k, S (.side b a k)
  · left
    refine ⟨?_, hs⟩
    obtain ⟨a, k, hak⟩ := hs
    have same : ∀ c l, S (.side b c l) → c = a := by
      intro c l hcl
      by_cases he : c = a
      · exact he
      · have he' : adj (t := t) (.side b c l) (.side b a k) :=
          ⟨rfl, fun e => he e.1⟩
        exact (hi _ _ hcl hak he').elim
    calc
      sz tags (band S b) = sz tags (fun i => hidden i a) := by
        apply sz_congr
        intro i
        constructor
        · intro h
          exact h a k hak
        · intro h c l hcl
          rw [same c l hcl]
          exact h
      _ = 3 := hidden_card_rev a
  · right
    calc
      sz tags (band S b) = sz tags (fun _ => True) := by
        apply sz_congr
        intro i
        constructor
        · intro _
          exact True.intro
        · intro _ a k hak
          exact (hs ⟨a, k, hak⟩).elim
      _ = tags.length := sz_univ tags
      _ = 8 := by decide

private theorem forced_rectangle (S : Vertex t → Prop) (h : maximalIndependent adj S) :
    ∀ x, rect (band S false) (band S true) x → S x := by
  intro x hx
  cases x with
  | side b a k => exact False.elim hx
  | grid i j k =>
    have hb : band S false i ∧ band S true j := hx
    by_cases hs : S (.grid i j k)
    · exact hs
    obtain ⟨y, hy, hxy⟩ := h.2 (.grid i j k) hs
    cases y with
    | grid u v l => exact False.elim hxy
    | side b a l =>
      cases b with
      | false => exact (hxy (hb.1 a l hy)).elim
      | true => exact (hxy (hb.2 a l hy)).elim

/-- Every independent dominating set has at least `9*t + 2` vertices. -/
public theorem lower {t : Nat} (ht : 1 ≤ t) (S : Vertex t → Prop)
    (h : maximalIndependent adj S) : 9*t + 2 ≤ sz (vertices t) S := by
  let R : Vertex t → Prop := rect (band S false) (band S true)
  have forced : ∀ z, R z → S z := forced_rectangle S h
  have hsize : sz (vertices t) R = sz tags (band S false) * sz tags (band S true) * t :=
    rect_size t (band S false) (band S true)
  have plain : sz (vertices t) R ≤ sz (vertices t) S :=
    sz_mono (vertices t) (P := R) (Q := S) forced
  rw [hsize] at plain
  rcases band_cases S h.1 false with ⟨hf, a, k, hx⟩ | hf
  · rcases band_cases S h.1 true with ⟨hg, c, l, hy⟩ | hg
    · let x : Vertex t := .side false a k
      let y : Vertex t := .side true c l
      have hxy : x ≠ y := by
        dsimp only [x, y]
        intro he
        cases he
      have disjoint : ∀ z, (z = x ∨ z = y) → ¬ R z := by
        intro z hz
        rcases hz with he | he
        · rw [he]
          exact fun e => e
        · rw [he]
          exact fun e => e
      have both : sz (vertices t) (fun z => (z = x ∨ z = y) ∨ R z) ≤
          sz (vertices t) S := by
        apply sz_mono
        intro z hz
        rcases hz with (he | he) | hr
        · rw [he]
          exact hx
        · rw [he]
          exact hy
        · exact forced z hr
      rw [sz_or (vertices t) (fun z => z = x ∨ z = y) R disjoint,
        sz_pairPoints (vertices t) (enum_nodup t) (enum_cover t) hxy,
        hsize, hf, hg] at both
      omega
    · rw [hf, hg] at plain
      omega
  · rcases band_cases S h.1 true with ⟨hg, _⟩ | hg
    · rw [hf, hg] at plain
      omega
    · rw [hf, hg] at plain
      omega

end MaxInd.Grid
