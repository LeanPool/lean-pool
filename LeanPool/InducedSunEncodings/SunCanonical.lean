/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunReduction
public import LeanPool.InducedSunEncodings.SunEnumeration

/-!
# Induced copies of the canonical sun

The pattern has two disjoint banks of k vertices. The left bank is a
clique, the right bank is independent, and tip i sees centers i and
i+1 cyclically. Its definition uses only arithmetic on the indices.
An induced copy is counted by its image as an unordered vertex set.
-/

@[expose] public section
namespace SunCanonical

variable {k l : Nat} {V : Type}

/-- The disjoint union of k center positions on the left and k tip positions on the right. -/
abbrev Position (k : Nat) := Fin k ⊕ Fin k

/-- Index j immediately follows index i in cyclic order, wrapping to zero. -/
def Next (i j : Fin k) : Prop :=
  j.val = i.val + 1 ∨ (i.val + 1 = k ∧ j.val = 0)

/-- Centers form a clique, tips are independent and tip i sees center i and its successor. -/
def Adj : Position k → Position k → Prop
  | .inl i, .inl j => i ≠ j
  | .inr _, .inr _ => False
  | .inr i, .inl j => j = i ∨ Next i j
  | .inl j, .inr i => j = i ∨ Next i j

/-- The relation R is symmetric and irreflexive. -/
structure Simple (R : V → V → Prop) : Prop where
  /-- Each adjacent pair remains adjacent in reverse order. -/
  symm : ∀ x y, R x y → R y x
  /-- No vertex is adjacent to itself. -/
  irrefl : ∀ x, ¬ R x x

theorem pattern_simple (k : Nat) : Simple (Adj (k := k)) := by
  constructor
  · intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact Ne.symm (show i ≠ j from h)
      | inr j => exact h
    | inr i => cases y <;> exact h
  · intro x
    cases x with
    | inl i => exact fun h => h rfl
    | inr i => exact fun h => h

theorem next_iff (i j : Fin k) : Next i j ↔ j = SunCycle.step i := by
  have hi := SunCycle.step_cases i
  unfold Next
  constructor
  · intro h
    exact Fin.ext (by omega)
  · intro h
    have hv := congrArg Fin.val h
    omega

theorem tip_neighbors (hk : 3 ≤ k) (i : Fin k) :
    ∃ j : Fin k, i ≠ j ∧ ∀ x : Position k,
      Adj (.inr i) x ↔ x = .inl i ∨ x = .inl j := by
  obtain ⟨_, _, _, _, ne⟩ := SunCycle.around hk i
  refine ⟨SunCycle.step i, ne, ?_⟩
  intro x
  cases x with
  | inl a => simp [Adj, next_iff]
  | inr a => simp [Adj]

/-- At the lower endpoint, the three consecutive pairs are 01, 12, 20. -/
theorem three_cross (i j : Fin 3) :
    Adj (.inr i) (.inl j) ↔
      j = i ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  change (j = i ∨ j.val = i.val + 1 ∨ (i.val + 1 = 3 ∧ j.val = 0)) ↔ _
  revert i j
  decide

/-! ## Induced embeddings in an arbitrary simple graph -/

/-- The map f embeds the indexed pattern injectively and preserves both edges and nonedges. -/
structure Embedding (R : V → V → Prop) (f : Position k → V) : Prop where
  /-- Distinct pattern positions have distinct images. -/
  inj : ∀ i j, f i = f j → i = j
  /-- Two images are adjacent exactly when their pattern positions are adjacent. -/
  adj_iff : ∀ i j, R (f i) (f j) ↔ Adj i j

/-- The set of vertices attained by the map f on pattern positions. -/
def image (f : Position k → V) (x : V) : Prop := ∃ i, f i = x

/-- The set S is the exact image of an induced k-sun embedding with k at least three. -/
def Induces (R : V → V → Prop) (k : Nat) (S : V → Prop) : Prop :=
  3 ≤ k ∧ ∃ f : Position k → V, Embedding R f ∧ S = image f

/-- The unordered vertex set S induces a sun for some number of centers at least three. -/
def SunImage (R : V → V → Prop) (S : V → Prop) : Prop :=
  ∃ k, Induces R k S

variable {R : V → V → Prop} {f : Position k → V} {S : V → Prop}

theorem Embedding.nonedges (h : Embedding R f) (i j : Position k) :
    ¬ R (f i) (f j) ↔ ¬ Adj i j :=
  ⟨fun no edge => no ((h.adj_iff i j).mpr edge),
    fun no edge => no ((h.adj_iff i j).mp edge)⟩

/-- Combine the center map c and the tip map t into one map on pattern positions. -/
def combine (c t : Fin k → V) : Position k → V
  | .inl i => c i
  | .inr i => t i

theorem image_support (f : Position k → V) :
    image f = SunHost.support (fun i => f (.inl i)) (fun i => f (.inr i)) := by
  funext x
  apply propext
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl i => exact Or.inl ⟨i, hp⟩
    | inr i => exact Or.inr ⟨i, hp⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr i, hi⟩

theorem embedding_of_sun (G : Simple R) {c t : Fin k → V} (h : SunCycle.Sun R c t) :
    Embedding R (combine c t) := by
  constructor
  · intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (h.centers i j he)
      | inr j => exact False.elim (h.separate i j he)
    | inr i =>
      cases y with
      | inl j => exact False.elim (h.separate j i he.symm)
      | inr j => exact congrArg Sum.inr (h.tips i j he)
  · intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change R (c i) (c j) ↔ i ≠ j
        constructor
        · rintro edge rfl
          exact G.irrefl _ edge
        · exact h.clique i j
      | inr j =>
        change R (c i) (t j) ↔ i = j ∨ Next j i
        rw [next_iff]
        exact ⟨fun e => (h.cross j i).mp (G.symm _ _ e),
          fun a => G.symm _ _ ((h.cross j i).mpr a)⟩
    | inr i =>
      cases y with
      | inl j =>
        change R (t i) (c j) ↔ j = i ∨ Next i j
        rw [next_iff]
        exact h.cross i j
      | inr j =>
        change R (t i) (t j) ↔ False
        constructor
        · intro e
          by_cases eq : i = j
          · subst j
            exact G.irrefl _ e
          · exact h.independent i j eq e
        · exact False.elim

theorem sun_of_embedding (hk : 3 ≤ k) (h : Embedding R f) :
    SunCycle.Sun R (fun i => f (.inl i)) (fun i => f (.inr i)) := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    exact Sum.inl.inj (h.inj (.inl i) (.inl j) he)
  · intro i j he
    exact Sum.inr.inj (h.inj (.inr i) (.inr j) he)
  · intro i j he
    have bad := h.inj (.inl i) (.inr j) he
    cases bad
  · intro i j ne
    exact (h.adj_iff (.inl i) (.inl j)).mpr ne
  · intro i j _ edge
    exact (h.adj_iff (.inr i) (.inr j)).mp edge
  · intro i j
    change R (f (.inr i)) (f (.inl j)) ↔ j = i ∨ j = SunCycle.step i
    rw [← next_iff]
    exact h.adj_iff (.inr i) (.inl j)

theorem induces_iff (G : Simple R) (k : Nat) (S : V → Prop) :
    Induces R k S ↔
      ∃ c t : Fin k → V, SunCycle.Sun R c t ∧ S = SunHost.support c t := by
  constructor
  · rintro ⟨hk, f, h, rfl⟩
    exact ⟨_, _, sun_of_embedding hk h, image_support f⟩
  · rintro ⟨c, t, h, rfl⟩
    have he : image (combine c t) = SunHost.support c t := image_support (combine c t)
    exact ⟨h.size, combine c t, embedding_of_sun G h, he.symm⟩

theorem pattern_self (hk : 3 ≤ k) :
    Induces (Adj (k := k)) k (fun _ => True) := by
  refine ⟨hk, id, ⟨fun _ _ h => h, fun _ _ => Iff.rfl⟩, ?_⟩
  funext x
  exact propext ⟨fun _ => ⟨x, rfl⟩, fun _ => True.intro⟩

/-! ## Counting vertices of an image, without counting its orderings -/

/-- Number the k centers first and the k tips second in a single interval of size twice k. -/
def pack : Position k → Fin (2 * k)
  | .inl i => ⟨i.val, by omega⟩
  | .inr i => ⟨k + i.val, by omega⟩

/-- Recover the center or tip position from its index in the combined interval. -/
def unpack (x : Fin (2 * k)) : Position k :=
  if h : x.val < k then .inl ⟨x.val, h⟩ else .inr ⟨x.val - k, by omega⟩

theorem pack_unpack (x : Fin (2 * k)) : pack (unpack x) = x := by
  unfold unpack
  split
  · rfl
  · apply Fin.ext
    change k + (x.val - k) = x.val
    omega

theorem unpack_pack (x : Position k) : unpack (pack x) = x := by
  cases x with
  | inl i =>
    unfold unpack
    split
    · rfl
    · rename_i h
      exact False.elim (h i.isLt)
  | inr i =>
    unfold unpack
    split
    · rename_i h
      change k + i.val < k at h
      omega
    · apply congrArg Sum.inr
      apply Fin.ext
      change k + i.val - k = i.val
      omega

theorem image_count (h : Induces R k S) : SunHost.HasCount S (2 * k) := by
  obtain ⟨_, f, hf, rfl⟩ := h
  refine ⟨fun i => f (unpack i), ?_, ?_⟩
  · intro i j e
    have he : unpack i = unpack j := hf.inj _ _ e
    exact (pack_unpack i).symm.trans ((congrArg pack he).trans (pack_unpack j))
  · intro x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨pack p, congrArg f (unpack_pack p)⟩
    · rintro ⟨i, hi⟩
      exact ⟨unpack i, hi⟩

theorem count_mono {m n : Nat} {T : V → Prop} (h : SunHost.HasCount S m)
    (g : SunHost.HasCount T n) (sub : ∀ x, S x → T x) : m ≤ n := by
  obtain ⟨d, inj, cover⟩ := h
  obtain ⟨e, _, cover'⟩ := g
  have nd := SunTraverse.map_nodup d inj (List.finRange m) (List.nodup_finRange m)
  have member : (List.finRange m).map d ⊆ (List.finRange n).map e := by
    intro x hx
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    obtain ⟨j, hj⟩ := (cover' x).mp (sub x ((cover x).mpr ⟨i, hi⟩))
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, hj⟩
  have le := nd.length_le_of_subset member
  simpa only [List.length_map, List.length_finRange] using le

theorem count_unique {m n : Nat} (h : SunHost.HasCount S m)
    (g : SunHost.HasCount S n) : m = n :=
  Nat.le_antisymm (count_mono h g (fun _ a => a)) (count_mono g h (fun _ a => a))

theorem length_unique (h : Induces R k S) (g : Induces R l S) : k = l := by
  have eq := count_unique (image_count h) (image_count g)
  omega

theorem length_iff : Induces R k S ↔ SunImage R S ∧ SunHost.HasCount S (2 * k) := by
  constructor
  · intro h
    exact ⟨⟨k, h⟩, image_count h⟩
  · rintro ⟨⟨l, hl⟩, hc⟩
    have eq := count_unique (image_count hl) hc
    have he : l = k := by omega
    subst l
    exact hl

/-! ## The graph produced by the reduction -/

open SunFormula
variable {q r : Nat}

theorem host_simple (F : Formula q r) : Simple (SunReduction.adj F) :=
  ⟨(SunReduction.simple F).1, (SunReduction.simple F).2⟩

theorem fixed_iff (F : Formula q r) (k : Nat) (S : SunReduction.Node F → Prop) :
    Induces (SunReduction.adj F) k S ↔
      SunHost.SunSet (SunReduction.inc F) (SunReduction.conf F) k S :=
  induces_iff (host_simple F) k S

theorem canonical_iff (F : Formula q r) (S : SunReduction.Node F → Prop) :
    SunImage (SunReduction.adj F) S ↔ SunReduction.IsSun F S := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k, (fixed_iff F k S).mp h⟩
  · rintro ⟨k, h⟩
    exact ⟨k, (fixed_iff F k S).mpr h⟩

theorem three_iff (F : Formula q r) (S : SunReduction.Node F → Prop) :
    Induces (SunReduction.adj F) 3 S ↔ SunReduction.IsSun F S ∧ SunHost.HasCount S 6 := by
  change Induces (SunReduction.adj F) 3 S ↔ SunReduction.IsSun F S ∧ SunHost.HasCount S (2 * 3)
  rw [length_iff, canonical_iff F S]

theorem host_count (F : Formula q r) :
    SunHost.HasCount (fun _ : SunReduction.Node F => True) (11 * q + 76 * r + 6) :=
  (SunEnumeration.exact_sizes F).2.2

theorem image_bound (F : Formula q r) {S : SunReduction.Node F → Prop}
    (h : Induces (SunReduction.adj F) k S) : 2 * k ≤ 11 * q + 76 * r + 6 :=
  count_mono (image_count h) (host_count F) (fun _ _ => True.intro)

theorem canonical_bijection (F : Formula q r) :
    SunHost.InverseOn (Satisfies F) (SunImage (SunReduction.adj F))
      (SunReduction.encode F) (SunReduction.decode F) := by
  have eq : SunImage (SunReduction.adj F) = SunReduction.IsSun F :=
    funext fun S => propext (canonical_iff F S)
  rw [eq]
  exact SunReduction.bijection F

theorem count_iff (F : Formula q r) (n : Nat) :
    SunHost.HasCount (Satisfies F) n ↔ SunHost.HasCount (SunImage (SunReduction.adj F)) n :=
  (canonical_bijection F).count_iff n

theorem common_count (F : Formula q r) :
    ∃ n, n ≤ 2 ^ q ∧ SunHost.HasCount (Satisfies F) n ∧
      SunHost.HasCount (SunImage (SunReduction.adj F)) n := by
  obtain ⟨n, bound, h, _⟩ := SunReduction.common_count F
  exact ⟨n, bound, h, (count_iff F n).mp h⟩

/-- The empty instance attains the lower endpoint. Its sole assignment
    produces a 3-sun, and no other unordered sun occurs at any length. -/
theorem empty_instance (F : Formula 0 0) :
    ∃ S, Induces (SunReduction.adj F) 3 S ∧
      ∀ T, SunImage (SunReduction.adj F) T → T = S := by
  let a : Assignment 0 := fun _ => false
  have ha : Satisfies F a := fun j => Fin.elim0 j
  obtain ⟨k, hk⟩ := ((canonical_bijection F).forward a ha).1
  have lower := hk.1
  have upper := image_bound F hk
  have eq : k = 3 := by omega
  subst k
  refine ⟨SunReduction.encode F a, hk, ?_⟩
  intro T ht
  have same : SunReduction.decode F T = a := funext fun i => Fin.elim0 i
  exact ((canonical_bijection F).backward T ht).2.symm.trans (congrArg (SunReduction.encode F) same)

/-- All images are unordered vertex sets. No choice of an embedding is
    included in the object on the right side of the bijection. -/
structure CanonicalReduction (F : Formula q r) : Prop where
  /-- No host vertex has a loop. -/
  loopless : ∀ x, ¬ SunReduction.adj F x x
  /-- Host adjacency is equivalent in both directions. -/
  symmetric : ∀ x y, SunReduction.adj F x y ↔ SunReduction.adj F y x
  /-- The host has exactly 11 times q plus 76 times r plus 6 vertices. -/
  vertices : SunHost.HasCount (fun _ : SunReduction.Node F => True) (11 * q + 76 * r + 6)
  /-- Neither the host nor its complement has an induced cycle of length at least five. -/
  weaklyChordal : SunWeak.WeaklyChordal (SunReduction.adj F)
  /-- Canonical sun images coincide with the vertex sets recognized by the reduction. -/
  copies : ∀ S, SunImage (SunReduction.adj F) S ↔ SunReduction.IsSun F S
  /-- Encoding and decoding are inverse maps between satisfying assignments and sun images. -/
  bijection : SunHost.InverseOn (Satisfies F) (SunImage (SunReduction.adj F))
    (SunReduction.encode F) (SunReduction.decode F)
  /-- For each n, the number of models is n exactly when the number of sun images is n. -/
  counts : ∀ n, SunHost.HasCount (Satisfies F) n ↔ SunHost.HasCount (SunImage (SunReduction.adj F)) n
  /-- Models and sun images have the same finite count bounded by two to the power q. -/
  finiteCounts : ∃ n, n ≤ 2 ^ q ∧ SunHost.HasCount (Satisfies F) n ∧
    SunHost.HasCount (SunImage (SunReduction.adj F)) n

theorem reduction (F : Formula q r) : CanonicalReduction F :=
  ⟨(host_simple F).irrefl, fun x y => ⟨(host_simple F).symm x y, (host_simple F).symm y x⟩,
    host_count F, SunReduction.weakly_chordal F, canonical_iff F, canonical_bijection F,
    count_iff F, common_count F⟩

end SunCanonical
end
