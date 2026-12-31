/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.WOW281Reduction

/-!
# Attainment in every order for WOW281

Small orders use a star. For an order 7 + 3q + t with 0 ≤ t ≤ 2,
use two triangles and q three-vertex paths. Connect a new center to one
specified end of each block, and give the center t direct leaves.
Deleting the center leaves disjoint blocks, each supporting at most
one matching edge. Direct domination costs and the established
unique-minimizer bound determine both optimal parameters exactly.
-/

@[expose] public section
namespace TotalDominationError.WOW281.Attain
open Branches

variable {V I : Type} {K : List V} {A : V → V → Prop}

theorem finiteNodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj he
  rw [List.getElem_finRange hi, List.getElem_finRange hj] at he
  exact congrArg Fin.val he

/-- The list starting with none followed by the entries of D wrapped in some. -/
def adjoin (D : List I) : List (Option I) := none :: D.map some

theorem adjoinNodup (D : List I) (hn : D.Nodup) : (adjoin D).Nodup := by
  exact List.nodup_cons.mpr ⟨by simp, mapNodup D hn some (by intro x y h; cases h; rfl)⟩

theorem adjoinCover (D : List I) (hc : ∀ i, i ∈ D) : ∀ i, i ∈ adjoin D := by
  intro i
  cases i with
  | none => exact List.mem_cons.mpr (.inl rfl)
  | some x => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x, hc x, rfl⟩))

/-! ## Local independence numbers -/

theorem existsLocal (K : List V) (A : V → V → Prop) (x : V) :
    ∃ a, hasLocalAlpha K A x a := by
  have aux : ∀ n : Nat,
      (∃ S, localIndependent A x S ∧ K.length = sz K S + n) →
      ∃ a, hasLocalAlpha K A x a := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨S, hs, hsize⟩
      by_cases h : ∃ T, localIndependent A x T ∧ sz K S < sz K T
      · obtain ⟨T, ht, hlt⟩ := h
        have le := sz_le_length K T
        exact ih (K.length - sz K T) (by omega) ⟨T, ht, by omega⟩
      · refine ⟨sz K S, ⟨S, hs, rfl⟩, ?_⟩
        intro T ht
        have hn : ¬ sz K S < sz K T := fun hlt => h ⟨T, ht, hlt⟩
        omega
  refine aux K.length ⟨fun _ => False, ⟨fun _ h => False.elim h,
    fun _ _ h => False.elim h⟩, ?_⟩
  simp

theorem uniqueFrequency (hn : K.Nodup) (hc : ∀ v, v ∈ K) (z : V) {ell : Nat}
    (hz : hasLocalAlpha K A z ell)
    (hother : ∀ v, v ≠ z → ∃ S, localIndependent A v S ∧ ell < sz K S) :
    hasMinFrequency K A ell 1 := by
  let val := fun v => Classical.choose (existsLocal K A v)
  have hval : ∀ v, hasLocalAlpha K A v (val v) :=
    fun v => Classical.choose_spec (existsLocal K A v)
  have eq : val z = ell := by
    obtain ⟨S, hS, hs⟩ := hz.1
    obtain ⟨T, hT, ht⟩ := (hval z).1
    have hi := hz.2 T hT
    have lo := (hval z).2 S hS
    omega
  have above : ∀ v, v ≠ z → ell < val v := by
    intro v hv
    obtain ⟨S, hS, hs⟩ := hother v hv
    exact Nat.lt_of_lt_of_le hs ((hval v).2 S hS)
  refine ⟨val, hval, ⟨z, eq⟩, ?_, ?_⟩
  · intro v
    by_cases hv : v = z
    · rw [hv, eq]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (above v hv)
  · have iffZ : ∀ v, val v = ell ↔ v = z := by
      intro v
      constructor
      · intro he
        apply Classical.byContradiction
        intro hv
        have h := above v hv
        omega
      · intro hv
        rw [hv, eq]
    rw [sz_congr K (P := fun v => val v = ell) (Q := fun v => v = z) iffZ,
      sz_singleton K hn hc]

/-! ## Matching edges with mutually exclusive labels -/

/-- The vertex x is one of the two endpoints of e. -/
def touches (x : V) (e : V × V) := x = e.1 ∨ x = e.2

theorem matchBound (D : List I) (hn : D.Nodup) (hc : ∀ i, i ∈ D)
    (label : I → V × V → Prop)
    (existsLabel : ∀ x y, A x y → ∃ i, label i (x,y))
    (overlap : ∀ i e f, label i e → label i f → ∃ v, touches v e ∧ touches v f)
    (E : List (V × V)) (he : matching A E) : E.length ≤ D.length := by
  have aux : ∀ F : List (V × V), matching A F →
      ∃ T : List I, T.Nodup ∧ T.length = F.length ∧
        ∀ i ∈ T, ∃ e ∈ F, label i e := by
    intro F
    induction F with
    | nil => exact fun _ => ⟨[], List.nodup_nil, rfl, by intro _ h; cases h⟩
    | cons e F ih =>
      intro h
      have hend := h.2
      change (e.1 :: e.2 :: endpoints F).Nodup at hend
      obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp hend
      obtain ⟨h₃, h₄⟩ := List.nodup_cons.mp h₂
      obtain ⟨i, hi⟩ := existsLabel e.1 e.2 (h.1 e (List.mem_cons.mpr (.inl rfl)))
      obtain ⟨T, ht, hlen, hit⟩ := ih
        ⟨fun f hf => h.1 f (List.mem_cons.mpr (.inr hf)), h₄⟩
      have fresh : i ∉ T := by
        intro hm
        obtain ⟨f, hf, hl⟩ := hit i hm
        obtain ⟨v, hv, hw⟩ := overlap i e f hi hl
        have hmem : v ∈ endpoints F := by
          unfold endpoints
          exact List.mem_flatMap.mpr ⟨f, hf, by simpa [touches] using hw⟩
        rcases hv with hv | hv
        · exact h₁ (List.mem_cons.mpr (.inr (hv ▸ hmem)))
        · exact h₃ (hv ▸ hmem)
      refine ⟨i :: T, List.nodup_cons.mpr ⟨fresh, ht⟩, by simp [hlen], ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with eq | h'
      · subst j
        exact ⟨e, List.mem_cons.mpr (.inl rfl), hi⟩
      · obtain ⟨f, hf, hl⟩ := hit j h'
        exact ⟨f, List.mem_cons.mpr (.inr hf), hl⟩
  obtain ⟨T, ht, hlen, _⟩ := aux E he
  have h := sz_le_length D (fun i => i ∈ T)
  rw [sizeOfList D hn hc T ht, hlen] at h
  exact h


/-! ## Stars -/

namespace Star

/-- The vertices of a star with center none and m leaves indexed by Fin m. -/
abbrev Point (m : Nat) := Option (Fin m)

/-- The center of the star followed by all m leaves in index order. -/
def vertices (m : Nat) := adjoin (List.finRange m)

/-- Two star vertices are adjacent exactly when one is the center and the other is a leaf. -/
def adj {m : Nat} (x y : Point m) : Prop :=
  (x = none ∧ y ≠ none) ∨ (x ≠ none ∧ y = none)

variable {m : Nat}

theorem nodup (m : Nat) : (vertices m).Nodup :=
  adjoinNodup _ (finiteNodup m)

theorem cover (v : Point m) : v ∈ vertices m := adjoinCover _ List.mem_finRange v

theorem order (m : Nat) : (vertices m).length = m + 1 := by
  simp [vertices, adjoin]

theorem symm (x y : Point m) (h : adj x y) : adj y x := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact .inr ⟨hy, hx⟩
  · exact .inl ⟨hy, hx⟩

theorem irrefl (x : Point m) (h : adj x x) : False := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hy hx
  · exact hx hy

theorem connectedStar (m : Nat) : connected (@adj m) := by
  intro x y
  have h : Reach adj x none := by
    cases x with
    | none => exact .refl
    | some _ => exact .step .refl (.inr ⟨by simp, rfl⟩)
  cases y with
  | none => exact h
  | some _ => exact .step h (.inl ⟨rfl, by simp⟩)

theorem total (hm : 2 ≤ m) : hasTotalDomination (vertices m) adj 2 := by
  let a : Point m := some ⟨0, by omega⟩
  have ha : a ≠ none := by simp [a]
  refine ⟨⟨fun v => v = a ∨ v = none, ?_, sz_pairPoints _ (nodup m) cover ha⟩, ?_⟩
  · intro v
    by_cases hv : v = none
    · exact ⟨a, .inl rfl, .inl ⟨hv, ha⟩⟩
    · exact ⟨none, .inr rfl, .inr ⟨hv, rfl⟩⟩
  · intro S hs
    obtain ⟨x, hx, _⟩ := hs none
    obtain ⟨y, hy, he⟩ := hs x
    have hxy : x ≠ y := by intro h; subst y; exact irrefl x he
    have h := sz_mono (vertices m) (P := fun v => v = x ∨ v = y) (Q := S)
      (fun _ h => h.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy))
    rw [sz_pairPoints _ (nodup m) cover hxy] at h
    exact h

theorem matchNum (hm : 2 ≤ m) : hasMatchingNumber (@adj m) 1 := by
  let a : Point m := some ⟨0, by omega⟩
  have ha : a ≠ none := by simp [a]
  have h := Reduction.singleEdge (W := fun _ => True) True.intro True.intro
    (show adj a none from .inr ⟨ha, rfl⟩) ha
  refine ⟨⟨[(a,none)], h.1, rfl⟩, ?_⟩
  intro E he
  have hex : ∀ x y : Point m, adj x y → ∃ _ : Unit, touches none (x,y) := by
    intro x y hxy
    exact ⟨(), hxy.elim (fun h => .inl h.1.symm) (fun h => .inr h.2.symm)⟩
  exact matchBound [()] (by decide) (by intro i; cases i; decide)
    (fun _ => touches none) hex (fun _ _ _ h₁ h₂ => ⟨none, h₁, h₂⟩) E he


theorem frequency (hm : 2 ≤ m) : hasMinFrequency (vertices m) adj 0 1 := by
  apply uniqueFrequency (nodup m) cover none
  · refine ⟨⟨fun _ => False, ⟨fun _ h => False.elim h, fun _ _ h => False.elim h⟩,
      sz_empty _⟩, ?_⟩
    intro S hS
    have h := sz_mono (vertices m) (P := S) (Q := fun _ => False) (by
      intro v hv
      obtain ⟨hne, hnot⟩ := hS.1 v hv
      exact hnot (.inl ⟨rfl, Ne.symm hne⟩))
    rw [sz_empty] at h
    exact h
  · intro v hv
    let a : Point m := some ⟨0, by omega⟩
    let b : Point m := some ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have e := Option.some.inj h
      have h01 := congrArg Fin.val e
      change (0 : Nat) = 1 at h01
      cases h01
    have other : ∃ w, w ≠ (none : Point m) ∧ v ≠ w := by
      by_cases eq : v = a
      · exact ⟨b, by simp [b], by rw [eq]; exact hab⟩
      · exact ⟨a, by simp [a], eq⟩
    obtain ⟨w, hw, hne⟩ := other
    refine ⟨fun x => x = w, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      subst x
      exact ⟨hne, fun h => h.elim (fun h => hv h.1) (fun h => hw h.2)⟩
    · intro x y hx hy h
      exact h.1 (hx.trans hy.symm)
    · rw [sz_singleton _ (nodup m) cover] <;> decide

theorem data (hm : 2 ≤ m) : Small.GraphData (vertices m) adj 2 1 0 1 :=
  ⟨nodup m, cover, symm, irrefl, total hm, matchNum hm, frequency hm⟩

end Star

/-! ## Two triangles and arbitrary paths at their common center -/

namespace Family

/-- The indices of two triangles and q paths on three vertices each. -/
inductive Block (q : Nat) where
  /-- The index of the left triangle. -/
  | left
  /-- The index of the right triangle. -/
  | right
  /-- The index of the three-vertex path with label i. -/
  | arm (i : Fin q)
  deriving DecidableEq

/-- The center, t direct leaves and three vertices for each triangle or path. -/
inductive Point (q t : Nat) where
  /-- The common center adjacent to the direct leaves and the front of every block. -/
  | z
  /-- The direct leaf with index j attached to the center. -/
  | leaf (j : Fin t)
  /-- The vertex of block i adjacent to the center. -/
  | front (i : Block q)
  /-- The vertex of block i adjacent to both its front and its last vertex. -/
  | mid (i : Block q)
  /-- The final vertex of block i, adjacent to its front exactly for a triangle. -/
  | last (i : Block q)
  deriving DecidableEq

variable {q t : Nat}

/-- A block is one of the two triangles. -/
def ring : Block q → Prop
  | .left => True
  | .right => True
  | .arm _ => False

/-- The edges within each block together with edges from the center to leaves and fronts. -/
def adj : Point q t → Point q t → Prop
  | .z, .leaf _ | .leaf _, .z => True
  | .z, .front _ | .front _, .z => True
  | .front i, .mid j | .mid j, .front i => i = j
  | .mid i, .last j | .last j, .mid i => i = j
  | .front i, .last j | .last j, .front i => i = j ∧ ring i
  | _, _ => False

/-- The two triangle indices followed by the q path indices in order. -/
def blocks (q : Nat) : List (Block q) :=
  .left :: .right :: (List.finRange q).map Block.arm

/-- The center and direct leaves followed by all fronts, all middles and all last vertices. -/
def vertices (q t : Nat) : List (Point q t) :=
  .z :: ((List.finRange t).map Point.leaf ++
    ((blocks q).map Point.front ++ ((blocks q).map Point.mid ++ (blocks q).map Point.last)))

theorem blockNodup (q : Nat) : (blocks q).Nodup := by
  unfold blocks
  refine List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, ?_⟩⟩
  exact mapNodup _ (finiteNodup q) _ (by intro x y h; cases h; rfl)

theorem blockCover (x : Block q) : x ∈ blocks q := by
  cases x <;> simp [blocks, List.mem_finRange]

theorem nodup (q t : Nat) : (vertices q t).Nodup := by
  unfold vertices
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  refine prependNodup _ (finiteNodup t) (Point.leaf : Fin t → Point q t)
    (by intro x y h; cases h; rfl) _ ?_ (by intro i; simp)
  refine prependNodup _ (blockNodup q) (Point.front : Block q → Point q t)
    (by intro x y h; cases h; rfl) _ ?_ (by intro i; simp)
  refine prependNodup _ (blockNodup q) (Point.mid : Block q → Point q t)
    (by intro x y h; cases h; rfl) _ ?_ (by intro i; simp)
  exact mapNodup _ (blockNodup q) _ (by intro x y h; cases h; rfl)

theorem cover (v : Point q t) : v ∈ vertices q t := by
  cases v <;> simp [vertices, List.mem_finRange, blockCover]

theorem order (q t : Nat) : (vertices q t).length = 7 + 3*q + t := by
  simp only [vertices, blocks, List.length_cons, List.length_append, List.length_map,
    List.length_finRange]
  omega

theorem symm (x y : Point q t) : adj x y → adj y x := by
  cases x <;> cases y <;> exact fun h => h

theorem irrefl (x : Point q t) : ¬ adj x x := by
  cases x <;> exact fun h => h


theorem spread {x : Point q t} (h : Reach adj x .z) (y : Point q t) : Reach adj x y := by
  have front : ∀ i, Reach adj x (.front i) := fun _ => .step h True.intro
  have mid : ∀ i, Reach adj x (.mid i) := fun i => .step (front i) rfl
  cases y with
  | z => exact h
  | leaf _ => exact .step h True.intro
  | front i => exact front i
  | mid i => exact mid i
  | last i => exact .step (mid i) rfl

theorem connectedFamily (q t : Nat) : connected (@adj q t) := by
  intro x y
  apply spread
  cases x with
  | z => exact .refl
  | leaf _ => exact .step .refl True.intro
  | front _ => exact .step .refl True.intro
  | mid i =>
    have h : Reach (@adj q t) (.mid i) (.front i) := .step .refl rfl
    exact .step h True.intro
  | last i =>
    have h : Reach (@adj q t) (.last i) (.mid i) := .step .refl rfl
    have h' : Reach (@adj q t) (.last i) (.front i) := .step h rfl
    exact .step h' True.intro

theorem allTotal (q t : Nat) : totalDominating (@adj q t) (fun _ => True) := by
  intro x
  cases x with
  | z => exact ⟨.front .left, True.intro, True.intro⟩
  | leaf _ => exact ⟨.z, True.intro, True.intro⟩
  | front _ => exact ⟨.z, True.intro, True.intro⟩
  | mid i => exact ⟨.front i, True.intro, rfl⟩
  | last i => exact ⟨.mid i, True.intro, rfl⟩

/-! ## Domination costs -/

variable {S : Point q t → Prop}

theorem middleNeeds (h : totalDominating adj S) (i : Block q) :
    S (.front i) ∨ S (.last i) := by
  obtain ⟨w, hw, he⟩ := h (.mid i)
  cases w with
  | front j =>
    change j = i at he
    subst j
    exact .inl hw
  | last j =>
    change i = j at he
    subst j
    exact .inr hw
  | z => cases he
  | leaf _ => cases he
  | mid _ => cases he

theorem armForces (h : totalDominating adj S) (i : Fin q) : S (.mid (.arm i)) := by
  obtain ⟨w, hw, he⟩ := h (.last (.arm i))
  cases w with
  | mid j =>
    change j = Block.arm i at he
    subst j
    exact hw
  | front j =>
    change j = Block.arm i ∧ ring j at he
    obtain ⟨eq, hj⟩ := he
    subst j
    cases hj
  | z => cases he
  | leaf _ => cases he
  | last _ => cases he

theorem armCost (h : totalDominating adj S) (D : List (Fin q)) :
    2 * D.length ≤ sz D (fun i => S (.front (.arm i))) +
      sz D (fun i => S (.mid (.arm i))) + sz D (fun i => S (.last (.arm i))) := by
  induction D with
  | nil => simp [sz]
  | cons i D ih =>
    simp only [sizeCons, List.length_cons]
    rw [gate_yes (armForces h i)]
    rcases middleNeeds h (.arm i) with h₁ | h₂
    · rw [gate_yes h₁]
      omega
    · rw [gate_yes h₂]
      omega

theorem blockCost (h : totalDominating adj S) (i : Block q) :
    1 ≤ gate (S (.front i)) 1 + gate (S (.mid i)) 1 + gate (S (.last i)) 1 ∧
    2 ≤ gate (S .z) 1 + gate (S (.front i)) 1 +
      gate (S (.mid i)) 1 + gate (S (.last i)) 1 := by
  by_cases hf : S (.front i)
  · rw [gate_yes hf]
    obtain ⟨w, hw, he⟩ := h (.front i)
    cases w with
    | z =>
      rw [gate_yes hw]
      omega
    | mid j =>
      change i = j at he
      subst j
      rw [gate_yes hw]
      omega
    | last j =>
      change i = j ∧ ring i at he
      obtain ⟨eq, _⟩ := he
      subst j
      rw [gate_yes hw]
      omega
    | leaf _ => cases he
    | front _ => cases he
  · have hl := (middleNeeds h i).resolve_left hf
    rw [gate_yes hl]
    obtain ⟨w, hw, he⟩ := h (.last i)
    cases w with
    | mid j =>
      change j = i at he
      subst j
      rw [gate_yes hw]
      omega
    | front j =>
      change j = i ∧ ring j at he
      obtain ⟨eq, _⟩ := he
      subst j
      exact False.elim (hf hw)
    | leaf _ => cases he
    | last _ => cases he
    | z => cases he

theorem totalLower (h : totalDominating adj S) : 2*q + 3 ≤ sz (vertices q t) S := by
  have h₁ := (blockCost h .left).2
  have h₂ := (blockCost h .right).1
  have h₃ := armCost h (List.finRange q)
  rw [List.length_finRange] at h₃
  simp only [vertices, blocks, sizeCons, sizeAppend, sizeMap]
  omega


/-! ## A matching uses at most one edge per block away from the center -/

/-- The pair meets the center for none or uses two distinct vertices of the named block. -/
def label (i : Option (Block q)) (e : Point q t × Point q t) : Prop :=
  match i with
  | none => touches .z e
  | some k =>
    (touches (.front k) e ∧ touches (.mid k) e) ∨
    (touches (.mid k) e ∧ touches (.last k) e) ∨
    (touches (.front k) e ∧ touches (.last k) e)

theorem existsLabel (x y : Point q t) (h : adj x y) : ∃ i, label i (x,y) := by
  cases x with
  | z => exact ⟨none, .inl rfl⟩
  | leaf _ =>
    cases y with
    | z => exact ⟨none, .inr rfl⟩
    | leaf _ => cases h
    | front _ => cases h
    | mid _ => cases h
    | last _ => cases h
  | front i =>
    cases y with
    | z => exact ⟨none, .inr rfl⟩
    | mid j =>
      change i = j at h
      subst j
      exact ⟨some i, .inl ⟨.inl rfl, .inr rfl⟩⟩
    | last j =>
      change i = j ∧ ring i at h
      obtain ⟨eq, _⟩ := h
      subst j
      exact ⟨some i, .inr (.inr ⟨.inl rfl, .inr rfl⟩)⟩
    | leaf _ => cases h
    | front _ => cases h
  | mid i =>
    cases y with
    | front j =>
      change j = i at h
      subst j
      exact ⟨some i, .inl ⟨.inr rfl, .inl rfl⟩⟩
    | last j =>
      change i = j at h
      subst j
      exact ⟨some i, .inr (.inl ⟨.inl rfl, .inr rfl⟩)⟩
    | z => cases h
    | leaf _ => cases h
    | mid _ => cases h
  | last i =>
    cases y with
    | front j =>
      change j = i ∧ ring j at h
      obtain ⟨eq, _⟩ := h
      subst j
      exact ⟨some i, .inr (.inr ⟨.inr rfl, .inl rfl⟩)⟩
    | mid j =>
      change j = i at h
      subst j
      exact ⟨some i, .inr (.inl ⟨.inr rfl, .inl rfl⟩)⟩
    | z => cases h
    | leaf _ => cases h
    | last _ => cases h

theorem overlap (i : Option (Block q)) (e f : Point q t × Point q t)
    (h : label i e) (k : label i f) : ∃ v, touches v e ∧ touches v f := by
  cases i with
  | none => exact ⟨.z, h, k⟩
  | some b =>
    simp only [label] at h k
    rcases h with ⟨h₁, h₂⟩ | ⟨h₂, h₃⟩ | ⟨h₁, h₃⟩ <;>
      rcases k with ⟨k₁, k₂⟩ | ⟨k₂, k₃⟩ | ⟨k₁, k₃⟩
    · exact ⟨.front b, h₁, k₁⟩
    · exact ⟨.mid b, h₂, k₂⟩
    · exact ⟨.front b, h₁, k₁⟩
    · exact ⟨.mid b, h₂, k₂⟩
    · exact ⟨.mid b, h₂, k₂⟩
    · exact ⟨.last b, h₃, k₃⟩
    · exact ⟨.front b, h₁, k₁⟩
    · exact ⟨.last b, h₃, k₃⟩
    · exact ⟨.front b, h₁, k₁⟩

theorem matchingUpper (E : List (Point q t × Point q t)) (h : matching adj E) :
    E.length ≤ q + 3 := by
  have hcap := matchBound (adjoin (blocks q)) (adjoinNodup _ (blockNodup q))
    (adjoinCover _ blockCover) label existsLabel overlap E h
  simp only [adjoin, blocks, List.length_map, List.length_cons, List.length_finRange] at hcap
  exact hcap


/-! ## The unique minimizer -/

/-- A proper coloring of the constructed graph with colors zero, one and two. -/
def color : Point q t → Nat
  | .z => 1
  | .leaf _ => 0
  | .front _ => 0
  | .mid _ => 1
  | .last _ => 2

theorem proper (x y : Point q t) : adj x y → color x ≠ color y := by
  cases x <;> cases y <;> simp [adj, color]

theorem centerUpper (h : localIndependent adj .z S) : sz (vertices q t) S ≤ 2 := by
  let U := fun (i : Nat) (v : Point q t) => S v ∧ color v = i
  have one : ∀ i, sz (vertices q t) (U i) ≤ 1 :=
    fun i => onePerColor _ (nodup q t) cover color proper h.2 i
  have hle := Nat.le_trans (sz_or_le (vertices q t) (U 1) (U 2))
    (Nat.add_le_add (one 1) (one 2))
  refine Nat.le_trans (sz_mono (vertices q t) (P := S)
    (Q := fun v => U 1 v ∨ U 2 v) ?_) hle
  intro v hv
  have hv' := h.1 v hv
  have ok : color v = 1 ∨ color v = 2 := by
    cases v <;> simp [complAdj, adj, color] at hv' ⊢
  exact ok.elim (fun he => .inl ⟨hv, he⟩) (fun he => .inr ⟨hv, he⟩)

theorem center (q t : Nat) : hasLocalAlpha (vertices q t) adj .z 2 := by
  let m := (Point.mid .left : Point q t)
  let w := (Point.last .left : Point q t)
  have hne : m ≠ w := by simp [m, w]
  refine ⟨⟨fun v => v = m ∨ v = w, ⟨?_, ?_⟩, sz_pairPoints _ (nodup q t) cover hne⟩,
    fun _ h => centerUpper h⟩
  · rintro v (h | h) <;> subst v <;> simp [complAdj, m, w, adj]
  · rintro x y (hx | hx) (hy | hy) <;> subst x <;> subst y <;> simp [complAdj, m, w, adj]

/-- The three vertices of block i, which form a clique exactly when i is a triangle block. -/
def triangle (t : Nat) (i : Block q) : Point q t → Prop :=
  Reduction.trio (.front i) (.mid i) (.last i)

theorem triangleSize (t : Nat) (i : Block q) : sz (vertices q t) (triangle t i) = 3 := by
  unfold triangle
  apply Reduction.sizeTrio (nodup q t) cover <;> intro h <;> cases h

theorem triangleClique (t : Nat) {i : Block q} (h : ring i) :
    independent (complAdj adj) (triangle t i) := by
  rintro x y (hx | hx | hx) (hy | hy | hy) <;>
    subst x <;> subst y <;> simp [complAdj, adj, h]

theorem ringApart (j : Block q) : ∃ i, ring i ∧ i ≠ j := by
  cases j with
  | left => exact ⟨.right, True.intro, by intro h; cases h⟩
  | right => exact ⟨.left, True.intro, by intro h; cases h⟩
  | arm _ => exact ⟨.left, True.intro, by intro h; cases h⟩

theorem away (v : Point q t) (hv : v ≠ .z) :
    ∃ i, ring i ∧ ∀ w, triangle t i w → complAdj adj v w := by
  cases v with
  | z => exact False.elim (hv rfl)
  | leaf _ =>
    refine ⟨.left, True.intro, ?_⟩
    rintro w (h | h | h) <;> subst w <;> simp [complAdj, adj]
  | front j =>
    obtain ⟨i, hi, hne⟩ := ringApart j
    refine ⟨i, hi, ?_⟩
    rintro w (h | h | h) <;> subst w <;> simp [complAdj, adj, hne.symm]
  | mid j =>
    obtain ⟨i, hi, hne⟩ := ringApart j
    refine ⟨i, hi, ?_⟩
    rintro w (h | h | h) <;> subst w <;> simp [complAdj, adj, hne, hne.symm]
  | last j =>
    obtain ⟨i, hi, hne⟩ := ringApart j
    refine ⟨i, hi, ?_⟩
    rintro w (h | h | h) <;> subst w <;> simp [complAdj, adj, hne, hne.symm]

theorem frequency (q t : Nat) : hasMinFrequency (vertices q t) adj 2 1 := by
  refine uniqueFrequency (nodup q t) cover .z (center q t) ?_
  intro v hv
  obtain ⟨i, hi, ho⟩ := away v hv
  exact ⟨triangle t i, ⟨ho, triangleClique t hi⟩, by rw [triangleSize] <;> decide⟩

/-- The inequality from the unique-minimizer reduction forces both
one-sided bounds to be tight. The slack is at most two, smaller than
the coefficient of either integral parameter in the deficit. -/
theorem exactParameters (q t : Nat) (ht : t ≤ 2) :
    hasTotalDomination (vertices q t) adj (2*q + 3) ∧
    hasMatchingNumber (@adj q t) (q + 3) := by
  obtain ⟨gamma, hg⟩ := existsTotalNumber (vertices q t) adj (allTotal q t)
  obtain ⟨mu, hm⟩ := existsMatchingNumber (vertices q t) (nodup q t) cover adj
  have hd := Reduction.uniqueBound symm irrefl (nodup q t) cover (connectedFamily q t)
    hg hm (frequency q t) (by decide)
  obtain ⟨S, hS, hsz⟩ := hg.1
  obtain ⟨E, hE, hlen⟩ := hm.1
  have h₁ := totalLower hS
  have h₂ := matchingUpper E hE
  rw [order] at hd
  unfold Arithmetic.deficit at hd
  have eg : gamma = 2*q + 3 := by omega
  have em : mu = q + 3 := by omega
  rw [← eg, ← em]
  exact ⟨hg, hm⟩

theorem data (q t : Nat) (ht : t ≤ 2) :
    Small.GraphData (vertices q t) adj (2*q + 3) (q + 3) 2 1 := by
  obtain ⟨hg, hm⟩ := exactParameters q t ht
  exact ⟨nodup q t, cover, symm, irrefl, hg, hm, frequency q t⟩

end Family


/-! ## The extremal value as an attained signed error -/

/-- A connected simple graph of order n realizes the signed error d. -/
def realized (n : Nat) (d : Int) : Prop :=
  ∃ (V : Type) (L : List V) (A : V → V → Prop) (gamma mu ell f : Nat),
    L.length = n ∧ connected A ∧ Small.GraphData L A gamma mu ell f ∧
      Arithmetic.error gamma mu f = d

theorem allOrders (n : Nat) (hn : 3 ≤ n) :
    ∃ (V : Type) (L : List V) (A : V → V → Prop) (gamma mu ell f : Nat),
      L.length = n ∧ connected A ∧ Small.GraphData L A gamma mu ell f ∧
        Arithmetic.error gamma mu f = (Arithmetic.cap n : Int) := by
  by_cases hs : n ≤ 12
  · let m := n - 1
    have hm : 2 ≤ m := by unfold m; omega
    refine ⟨Star.Point m, Star.vertices m, Star.adj, 2, 1, 0, 1, ?_,
      Star.connectedStar m, Star.data hm, Arithmetic.starAttains n hs⟩
    rw [Star.order]
    unfold m
    omega
  · obtain ⟨q, t, hq, ht, he, _⟩ := Arithmetic.splitOrder n (by omega)
    refine ⟨Family.Point q t, Family.vertices q t, Family.adj, 2*q + 3, q + 3, 2, 1,
      (Family.order q t).trans he.symm, Family.connectedFamily q t,
      Family.data q t ht, ?_⟩
    rw [he]
    exact Arithmetic.typeIAttains q t hq ht

theorem attainable (n : Nat) (hn : 3 ≤ n) :
    realized n (Arithmetic.cap n : Int) := allOrders n hn

/-- The lower bound is unconditional. The remaining upper-bound input
can be supplied by the direct-bridge module independently of this file. -/
theorem maximumFromUpper
    (upper : ∀ {V : Type} {L : List V} {A : V → V → Prop} {gamma mu ell f : Nat},
      Small.GraphData L A gamma mu ell f → connected A →
      gamma ≤ mu + f + Arithmetic.cap L.length)
    (n : Nat) (hn : 3 ≤ n) :
    realized n (Arithmetic.cap n : Int) ∧
      ∀ d, realized n d → d ≤ (Arithmetic.cap n : Int) := by
  refine ⟨attainable n hn, ?_⟩
  rintro d ⟨V, L, A, gamma, mu, ell, f, hl, hconn, G, rfl⟩
  have h := upper G hconn
  rw [hl] at h
  unfold Arithmetic.error
  omega

end TotalDominationError.WOW281.Attain
