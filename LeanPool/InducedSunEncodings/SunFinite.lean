/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunExpand

/-!
# Explicit linear-size codes for the expanded graph

The type Edge q r contains all natural coordinates. Only coordinates
satisfying Valid are edges of the finite graph. A branch has one first
edge, then two additional edges and two inner vertices per incident ban.
To encode an inner coordinate we recover the ban row by a bounded search
in the prefix counts. Its owner side and the coordinate parity give four
possible numbers per row, even when two bans involve the same branches.

The constructions are injections. No surjectivity of the codes or
decidable equality on proof-carrying vertices is needed.
-/

@[expose] public section
namespace SunFinite
open SunFormula SunSelection SunExpand

variable {q r : Nat}

/-- An edge of the expanded ring whose starting coordinate is valid on its branch. -/
abbrev RealEdge (F : Formula q r) := {a : Edge q r // Valid F a}
/-- A host vertex is either a vertex of the expanded ring or a label for a valid edge. -/
abbrev Host (F : Formula q r) := Vertex F ⊕ RealEdge F

/-! ## Branch and row numbers -/

/-- Number variable branches in pairs with false first, then clause triples and padding. -/
def branchNo : Branch q r → Nat
  | .varPath i false => 2 * i.val
  | .varPath i true => 2 * i.val + 1
  | .clausePath j p => 2 * q + 3 * j.val + p.val
  | .padding p => 2 * q + 3 * r + p.val

theorem branchNo_lt (b : Branch q r) : branchNo b < 2 * q + 3 * r + 3 := by
  cases b with
  | varPath i v => cases v <;> simp only [branchNo] <;> omega
  | clausePath j p => simp only [branchNo]; omega
  | padding p => simp only [branchNo]; omega

theorem branchNo_injective (b c : Branch q r) (he : branchNo b = branchNo c) :
    b = c := by
  cases b with
  | varPath i v =>
    cases c with
    | varPath j w =>
      cases v <;> cases w <;> simp only [branchNo] at he
      · have eq : i = j := Fin.ext (by omega)
        rw [eq]
      · omega
      · omega
      · have eq : i = j := Fin.ext (by omega)
        rw [eq]
    | clausePath j p => cases v <;> simp only [branchNo] at he <;> omega
    | padding p => cases v <;> simp only [branchNo] at he <;> omega
  | clausePath i p =>
    cases c with
    | varPath j v => cases v <;> simp only [branchNo] at he <;> omega
    | clausePath j t =>
      simp only [branchNo] at he
      have hij : i = j := Fin.ext (by omega)
      have hpt : p = t := Fin.ext (by omega)
      rw [hij, hpt]
    | padding t => simp only [branchNo] at he; omega
  | padding p =>
    cases c with
    | varPath j v => cases v <;> simp only [branchNo] at he <;> omega
    | clausePath j t => simp only [branchNo] at he; omega
    | padding t =>
      simp only [branchNo] at he
      have hpt : p = t := Fin.ext (by omega)
      rw [hpt]

/-- Number the two sides of each ban row consecutively, with the left side first. -/
def rowNo : Row q r × Side → Nat
  | (t, .left) => 2 * t.val
  | (t, .right) => 2 * t.val + 1

theorem rowNo_lt (a : Row q r × Side) : rowNo a < 2 * (q + 9 * r) := by
  obtain ⟨t, s⟩ := a
  have ht := t.isLt
  have hl := bans_length q r
  cases s <;> simp only [rowNo] <;> omega

theorem rowNo_injective (a b : Row q r × Side) (he : rowNo a = rowNo b) :
    a = b := by
  obtain ⟨t, s⟩ := a
  obtain ⟨u, d⟩ := b
  cases s <;> cases d <;> simp only [rowNo] at he
  · have eq : t = u := Fin.ext (by omega)
    rw [eq]
  · omega
  · omega
  · have eq : t = u := Fin.ext (by omega)
    rw [eq]

/-! ## Search for the row of a given rank on a branch -/

theorem incidence_at (F : Formula q r) (b : Branch q r) (t : Row q r) :
    incidence F b t.val =
      if owner F t .left = b ∨ owner F t .right = b then 1 else 0 := by
  unfold incidence
  rw [List.getElem?_eq_getElem t.isLt] <;> rfl

/-- Find the row responsible for the zero-based rank s in a prefix of
length n. There is no default row, including when the ban list is empty. -/
def locate (F : Formula q r) (b : Branch q r) (s : Nat) :
    (n : Nat) → n ≤ (bans q r).length → s < prior F b n → Row q r × Side
  | 0, _, hs => False.elim (Nat.not_lt_zero s hs)
  | n + 1, hn, _ =>
    if low : s < prior F b n then locate F b s n (by omega) low
    else
      let t : Row q r := ⟨n, hn⟩
      (t, if owner F t .left = b then .left else .right)

theorem locate_spec (F : Formula q r) (b : Branch q r) (s : Nat) :
    ∀ n (hn : n ≤ (bans q r).length) (hs : s < prior F b n),
      owner F (locate F b s n hn hs).1 (locate F b s n hn hs).2 = b ∧
        prior F b (locate F b s n hn hs).1.val = s := by
  intro n
  induction n with
  | zero =>
    intro hn hs
    exact False.elim (Nat.not_lt_zero s hs)
  | succ n ih =>
    intro hn hs
    rw [locate]
    split
    · rename_i low
      exact ih (by omega) low
    · rename_i high
      let t : Row q r := ⟨n, hn⟩
      change owner F t (if owner F t .left = b then .left else .right) = b ∧
        prior F b n = s
      have hinc : incidence F b n =
          if owner F t .left = b ∨ owner F t .right = b then 1 else 0 :=
        incidence_at F b t
      rw [prior_succ, hinc] at hs
      by_cases hit : owner F t .left = b ∨ owner F t .right = b
      · rw [ite_eq_left hit] at hs
        refine ⟨?_, by omega⟩
        by_cases hl : owner F t .left = b
        · rw [ite_eq_left hl]
          exact hl
        · rw [ite_eq_right hl]
          exact hit.resolve_left hl
      · rw [ite_eq_right hit] at hs
        omega

/-- Coordinates n = 2s and n = 2s+1 have the same row and side. -/
def placement (F : Formula q r) (b : Branch q r) (n : Nat)
    (hn : n + 1 < pathLength F b) : Row q r × Side :=
  locate F b (n / 2) (bans q r).length (Nat.le_refl _)
    (by
      change n / 2 < degree F b
      unfold pathLength at hn
      omega)

theorem placement_spec (F : Formula q r) (b : Branch q r) (n : Nat)
    (hn : n + 1 < pathLength F b) :
    owner F (placement F b n hn).1 (placement F b n hn).2 = b ∧
      prior F b (placement F b n hn).1.val = n / 2 := by
  have rank : n / 2 < degree F b := by
    unfold pathLength at hn
    omega
  exact locate_spec F b (n / 2) (bans q r).length (Nat.le_refl _) rank

/-- Number an internal vertex by its ban row, side and the parity of its local index. -/
def innerNo (F : Formula q r) (b : Branch q r) (n : Nat)
    (hn : n + 1 < pathLength F b) : Nat :=
  2 * rowNo (placement F b n hn) + n % 2

theorem innerNo_lt (F : Formula q r) (b : Branch q r) (n : Nat)
    (hn : n + 1 < pathLength F b) :
    innerNo F b n hn < 4 * (q + 9 * r) := by
  have h := rowNo_lt (placement F b n hn)
  unfold innerNo
  omega

theorem innerNo_injective (F : Formula q r) (b c : Branch q r) (n m : Nat)
    (hn : n + 1 < pathLength F b) (hm : m + 1 < pathLength F c)
    (he : innerNo F b n hn = innerNo F c m hm) : b = c ∧ n = m := by
  unfold innerNo at he
  have same : placement F b n hn = placement F c m hm :=
    rowNo_injective (placement F b n hn) (placement F c m hm) (by omega)
  have left := placement_spec F b n hn
  have right := placement_spec F c m hm
  rw [same] at left he
  have bc := left.1.symm.trans right.1
  rw [bc] at left
  have rank : n / 2 = m / 2 := left.2.symm.trans right.2
  exact ⟨bc, by omega⟩

/-! ## All valid edges, all base vertices and their disjoint sum -/

/-- Coordinate zero is reserved once per branch. All strictly positive
starts use the same private-coordinate numbering as the inner vertices. -/
def edgeNo (F : Formula q r) : (a : Edge q r) → Valid F a → Nat
  | ⟨b, 0⟩, _ => branchNo b
  | ⟨b, n + 1⟩, h => 2 * q + 3 * r + 3 + innerNo F b n h

theorem edgeNo_lt (F : Formula q r) (a : Edge q r) (h : Valid F a) :
    edgeNo F a h < 6 * q + 39 * r + 3 := by
  cases a with
  | mk b n =>
    cases n with
    | zero =>
      change branchNo b < 6 * q + 39 * r + 3
      have hb := branchNo_lt b
      omega
    | succ n =>
      change 2 * q + 3 * r + 3 + innerNo F b n h < 6 * q + 39 * r + 3
      have hi := innerNo_lt F b n h
      omega

/-- Encode valid ring edges with the first edges of all branches preceding the other edges. -/
def edgeCode (F : Formula q r) (a : RealEdge F) : Fin (6 * q + 39 * r + 3) :=
  ⟨edgeNo F a.val a.property, edgeNo_lt F a.val a.property⟩

theorem edgeCode_injective (F : Formula q r) (a d : RealEdge F)
    (he : edgeCode F a = edgeCode F d) : a = d := by
  obtain ⟨⟨b, n⟩, hn⟩ := a
  obtain ⟨⟨c, m⟩, hm⟩ := d
  have eq := congrArg Fin.val he
  change edgeNo F ⟨b, n⟩ hn = edgeNo F ⟨c, m⟩ hm at eq
  apply Subtype.ext
  change (⟨b, n⟩ : Edge q r) = ⟨c, m⟩
  cases n with
  | zero =>
    cases m with
    | zero =>
      change branchNo b = branchNo c at eq
      rw [branchNo_injective b c eq]
    | succ m =>
      change branchNo b = 2 * q + 3 * r + 3 + innerNo F c m hm at eq
      have small := branchNo_lt b
      omega
  | succ n =>
    cases m with
    | zero =>
      change 2 * q + 3 * r + 3 + innerNo F b n hn = branchNo c at eq
      have small := branchNo_lt c
      omega
    | succ m =>
      change 2 * q + 3 * r + 3 + innerNo F b n hn =
        2 * q + 3 * r + 3 + innerNo F c m hm at eq
      obtain ⟨bc, nm⟩ := innerNo_injective F b c n m hn hm (Nat.add_left_cancel eq)
      rw [bc, nm]

/-- Junctions occupy the initial interval, including the three padding
segments. Each inner vertex belongs to precisely one branch. -/
def vertexNo (F : Formula q r) : Vertex F → Nat
  | .joint i => i.val
  | .inner b n hn => q + r + 3 + innerNo F b n hn

theorem vertexNo_lt (F : Formula q r) (v : Vertex F) :
    vertexNo F v < 5 * q + 37 * r + 3 := by
  cases v with
  | joint i =>
    change i.val < 5 * q + 37 * r + 3
    omega
  | inner b n hn =>
    change q + r + 3 + innerNo F b n hn < 5 * q + 37 * r + 3
    have hi := innerNo_lt F b n hn
    omega

/-- Encode ring vertices with junctions preceding internal vertices. -/
def vertexCode (F : Formula q r) (v : Vertex F) : Fin (5 * q + 37 * r + 3) :=
  ⟨vertexNo F v, vertexNo_lt F v⟩

theorem vertexCode_injective (F : Formula q r) (v w : Vertex F)
    (he : vertexCode F v = vertexCode F w) : v = w := by
  have eq := congrArg Fin.val he
  change vertexNo F v = vertexNo F w at eq
  cases v with
  | joint i =>
    cases w with
    | joint j =>
      change i.val = j.val at eq
      exact congrArg Vertex.joint (Fin.ext eq)
    | inner c m hm =>
      change i.val = q + r + 3 + innerNo F c m hm at eq
      omega
  | inner b n hn =>
    cases w with
    | joint j =>
      change q + r + 3 + innerNo F b n hn = j.val at eq
      omega
    | inner c m hm =>
      change q + r + 3 + innerNo F b n hn = q + r + 3 + innerNo F c m hm at eq
      obtain ⟨bc, nm⟩ := innerNo_injective F b c n m hn hm (Nat.add_left_cancel eq)
      subst c
      subst m
      rfl

/-- The clique vertices are first and the edge witnesses are second. -/
def hostCode (F : Formula q r) : Host F → Fin (11 * q + 76 * r + 6)
  | .inl v => ⟨(vertexCode F v).val, by
      have h := (vertexCode F v).isLt
      omega⟩
  | .inr a => ⟨5 * q + 37 * r + 3 + (edgeCode F a).val, by
      have h := (edgeCode F a).isLt
      omega⟩

theorem hostCode_injective (F : Formula q r) (v w : Host F)
    (he : hostCode F v = hostCode F w) : v = w := by
  have eq := congrArg Fin.val he
  cases v with
  | inl x =>
    cases w with
    | inl y =>
      change (vertexCode F x).val = (vertexCode F y).val at eq
      exact congrArg Sum.inl (vertexCode_injective F x y (Fin.ext eq))
    | inr b =>
      change (vertexCode F x).val = 5 * q + 37 * r + 3 + (edgeCode F b).val at eq
      have bound := (vertexCode F x).isLt
      omega
  | inr a =>
    cases w with
    | inl y =>
      change 5 * q + 37 * r + 3 + (edgeCode F a).val = (vertexCode F y).val at eq
      have bound := (vertexCode F y).isLt
      omega
    | inr b =>
      change 5 * q + 37 * r + 3 + (edgeCode F a).val =
        5 * q + 37 * r + 3 + (edgeCode F b).val at eq
      exact congrArg Sum.inr (edgeCode_injective F a b (Fin.ext (Nat.add_left_cancel eq)))

/-- All three upper bounds are linear in the numbers of variables and
clauses. Each witnessing function above is computable on its input. -/
theorem linear_bounds (F : Formula q r) :
    (∃ f : RealEdge F → Fin (6 * q + 39 * r + 3), ∀ a b, f a = f b → a = b) ∧
    (∃ f : Vertex F → Fin (5 * q + 37 * r + 3), ∀ a b, f a = f b → a = b) ∧
    (∃ f : Host F → Fin (11 * q + 76 * r + 6), ∀ a b, f a = f b → a = b) :=
  ⟨⟨edgeCode F, edgeCode_injective F⟩, ⟨vertexCode F, vertexCode_injective F⟩,
   ⟨hostCode F, hostCode_injective F⟩⟩

end SunFinite
