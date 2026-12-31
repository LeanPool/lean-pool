/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.WOW281Reduction

/-!
# A direct edge between two disjoint triangles

Take three vertices per clique, including the ends of the given edge.
The remaining large components pay zero. In the fringe, cover the leaves
and middle vertices separately by minimum subsets of the six vertices.
Two private leaf edges often extend to four matching edges. If they
do not, at most one leaf-cover vertex lies away from the bridge ends.
This yields a deficit of at least six, with no restrictions on extra edges.
-/

@[expose] public section
namespace TotalDominationError.WOW281.Reduction
open Branches

variable {V : Type} {K : List V} {A : V → V → Prop}
variable {X Y W B L M T P Q R U : V → Prop} {x y a b : V}

namespace Twin

/-- A clique X of size three as counted in K with distinguished vertex x. -/
structure Side (K : List V) (A : V → V → Prop) (X : V → Prop) (x : V) : Prop where
  /-- The distinguished vertex x belongs to X. -/
  root : X x
  /-- The set X is a clique with at least three vertices as counted in K. -/
  clique : Small.LargeClique K A X
  /-- The number of entries of K that belong to X is exactly three. -/
  size : sz K X = 3

theorem extractSide (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Small.LargeClique K A U) (hx : U x) :
    ∃ X, Side K A X x ∧ ∀ v, X v → U v := by
  obtain ⟨p, hp, hmem, inj, _⟩ := slots hn hc H hx
  have h₁ : p .tip ≠ p .x := fun h => (by decide : Core.Slot.tip ≠ .x) (inj _ _ h)
  have h₂ : p .tip ≠ p .y := fun h => (by decide : Core.Slot.tip ≠ .y) (inj _ _ h)
  have h₃ : p .x ≠ p .y := fun h => (by decide : Core.Slot.x ≠ .y) (inj _ _ h)
  have he := sizeTrio hn hc h₁ h₂ h₃
  have sub : ∀ v, trio (p .tip) (p .x) (p .y) v → U v := by
    rintro v (h | h | h) <;> subst v
    · exact hmem .tip
    · exact hmem .x
    · exact hmem .y
  exact ⟨trio (p .tip) (p .x) (p .y), ⟨.inl hp.symm,
    ⟨fun u v hu hv => H.1 u v (sub u hu) (sub v hv), by omega⟩, he⟩, sub⟩

theorem Side.edge (H : Side K A X x) (ha : X a) (hb : X b) (hne : a ≠ b) :
    A a b :=
  Classical.byContradiction (fun he => H.clique.1 a b ha hb ⟨hne, he⟩)

theorem Side.fork (H : Side K A X x) (hn : K.Nodup) (hc : ∀ v, v ∈ K) :
    Fork A (fun _ => True) x := by
  obtain ⟨p, hp, _, inj, edge⟩ := slots hn hc H.clique H.root
  rw [← hp]
  exact ⟨True.intro, p .x, p .y, True.intro, True.intro, edge .tip .x (by decide),
    edge .tip .y (by decide), fun h => (by decide : Core.Slot.x ≠ .y) (inj _ _ h)⟩

/-- A matching of the specified size supported on the given set. -/
def Pack (A : V → V → Prop) (X : V → Prop) (n : Nat) : Prop :=
  ∃ E, localMatch A X E ∧ E.length = n

theorem Pack.lift {n : Nat} (h : Pack A X n) (sub : ∀ v, X v → Y v) :
    Pack A Y n := by
  obtain ⟨E, hm, he⟩ := h
  exact ⟨E, ⟨hm.1, fun v hv => sub v (hm.2 v hv)⟩, he⟩

theorem Pack.join {n m : Nat} (h : Pack A X n) (g : Pack A Y m)
    (hd : ∀ v, X v → ¬ Y v) : Pack A (fun v => X v ∨ Y v) (n + m) := by
  obtain ⟨E, he, ne⟩ := h
  obtain ⟨F, hf, nf⟩ := g
  refine ⟨E ++ F, ⟨joinMatching he.1 hf.1 (fun v u w => hd v (he.2 v u) (hf.2 v w)),
    ?_⟩, ?_⟩
  · intro v hv
    rw [endsAppend, List.mem_append] at hv
    exact hv.elim (fun h => .inl (he.2 v h)) (fun h => .inr (hf.2 v h))
  · rw [List.length_append, ne, nf]

theorem Side.opposite (H : Side K A X x) (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (ha : X a) : Pack A (fun v => X v ∧ v ≠ a) 1 := by
  obtain ⟨p, hp, hmem, inj, edge⟩ := slots hn hc H.clique ha
  have hne : ∀ i j, i ≠ j → p i ≠ p j := fun i j h he => h (inj i j he)
  rw [← hp]
  exact ⟨[(p .x, p .y)], singleEdge (W := fun v => X v ∧ v ≠ p .tip)
    ⟨hmem .x, hne .x .tip (by decide)⟩ ⟨hmem .y, hne .y .tip (by decide)⟩
    (edge .x .y (by decide)) (hne .x .y (by decide)), rfl⟩

theorem across (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Side K A X x) (G : Side K A Y y)
    (hd : ∀ v, X v → ¬ Y v) (he : A x y) :
    Pack A (fun v => v = x ∨ Y v) 2 := by
  have hne : x ≠ y := fun h => hd x H.root (h.symm ▸ G.root)
  have one : Pack A (fun v => v = x ∨ v = y) 1 :=
    ⟨[(x,y)], singleEdge (.inl rfl) (.inr rfl) he hne, rfl⟩
  have two := one.join (G.opposite hn hc G.root) (by
    rintro v (h | h) hv
    · exact hd v (h.symm ▸ H.root) hv.1
    · exact hv.2 h)
  exact two.lift (fun _ h => h.elim
    (fun u => u.elim Or.inl (fun eq => .inr (eq.symm ▸ G.root))) (fun u => .inr u.1))

theorem perfect (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Side K A X x) (G : Side K A Y y)
    (hd : ∀ v, X v → ¬ Y v) (he : A x y) :
    Pack A (fun v => X v ∨ Y v) 3 := by
  have three := (H.opposite hn hc H.root).join (across hn hc H G hd he) (by
    intro v hv h
    exact h.elim hv.2 (hd v hv.1))
  exact three.lift (fun _ h => h.elim (fun u => .inl u.1)
    (fun u => u.elim (fun eq => .inl (eq.symm ▸ H.root)) Or.inr))

/-- Count the endpoints in the matching from the private neighbors. -/
theorem smallCover (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (hd : ∀ v, U v → ¬ W v) (cov : Small.Covers A U W) :
    ∃ P, (∀ v, P v → W v) ∧ Small.Covers A U P ∧
      Small.PrivateNeighbors A U P ∧ sz K P ≤ sz K U := by
  obtain ⟨P, hp, hcov, hprivate, _⟩ := Small.minimumCover K hn hc cov
  obtain ⟨E, he⟩ := Small.privateMatching K hn (U := U) (Y := P)
    (fun v hu hv => hd v hu (hp v hv)) hprivate
  have hle := sz_mono K (P := fun v => v ∈ endpoints E) (Q := fun v => U v ∨ P v)
    (fun _ h => saturatedEnd he h)
  rw [sizeOfList K hn hc _ he.valid.2, endsSize, he.size] at hle
  have h := sz_or_le K U P
  exact ⟨P, hp, hcov, hprivate, by omega⟩

theorem fringeSize (H : Fringe A W B L M T) (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) :
    sz K W + sz K L + 2 * sz K M ≤ sz K B := by
  obtain ⟨E, he⟩ := H.pairedMatching hs hn
  have hd : ∀ v, (W v ∨ L v) → ¬ v ∈ endpoints E := by
    intro v h hv
    rcases saturatedEnd he hv with ht | hm
    · exact h.elim (H.tipOut v ht) (fun hl => H.lt v hl ht)
    · exact h.elim (H.midOut v hm) (fun hl => H.lm v hl hm)
  have h := sz_mono K (P := fun v => (W v ∨ L v) ∨ v ∈ endpoints E) (Q := B) (by
    intro v hv
    apply (H.cover v).mpr
    rcases hv with (hw | hl) | hp
    · exact .inl hw
    · exact .inr (.inl hl)
    · exact .inr (.inr (or_comm.mp (saturatedEnd he hp))))
  rw [sz_or K (fun v => W v ∨ L v) (fun v => v ∈ endpoints E) hd,
    sz_or K W L (fun v hw hl => H.leafOut v hl hw), sizeOfList K hn hc _ he.valid.2,
    endsSize, he.size] at h
  exact h

/-- Two specified cover vertices use two private leaves. Any disjoint
two-edge matching inside the roots completes the four edges. -/
theorem four (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (hl : ∀ v, L v → ¬ W v) (hq : ∀ v, Q v → W v)
    (priv : Small.PrivateNeighbors A L Q) (ha : Q a) (hb : Q b) (hne : a ≠ b)
    (aux : Pack A U 2) (sub : ∀ v, U v → W v) (na : ¬ U a) (nb : ¬ U b) :
    Pack A (fun v => W v ∨ L v) 4 := by
  let D := fun v => v = a ∨ v = b
  have into : ∀ v, D v → Q v :=
    fun _ h => h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  have hpriv : Small.PrivateNeighbors A L D := by
    intro v hv
    obtain ⟨u, hu, he, hp⟩ := priv v (into v hv)
    exact ⟨u, hu, he, fun w hw => hp w (into w hw)⟩
  obtain ⟨E, he⟩ := Small.privateMatching K hn (U := L) (Y := D)
    (fun v hv hd => hl v hv (hq v (into v hd))) hpriv
  have pm : Pack A (fun v => L v ∨ D v) 2 :=
    ⟨E, ⟨he.valid, fun _ h => saturatedEnd he h⟩, he.size.trans (sz_pairPoints K hn hc hne)⟩
  have both := aux.join pm (by
    intro v hv h
    rcases h with h | h | h
    · exact hl v h (sub v hv)
    · exact na (h ▸ hv)
    · exact nb (h ▸ hv))
  exact both.lift (fun v h => h.elim (fun hu => .inl (sub v hu))
    (fun u => u.elim Or.inr (fun d => .inl (hq v (into v d)))))

theorem sameSide (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Side K A X x) (G : Side K A Y y)
    (hd : ∀ v, X v → ¬ Y v) (he : A x y)
    (ix : ∀ v, X v → W v) (iy : ∀ v, Y v → W v)
    (hl : ∀ v, L v → ¬ W v) (hq : ∀ v, Q v → W v)
    (priv : Small.PrivateNeighbors A L Q) (low : ¬ Pack A (fun v => W v ∨ L v) 4)
    (ha : Q a) (hb : Q b) (ax : X a) (bx : X b) (na : a ≠ x) (nb : b ≠ x) :
    a = b := by
  apply Classical.byContradiction
  intro hne
  exact low (four hn hc hl hq priv ha hb hne (across hn hc H G hd he)
    (fun v h => h.elim (fun eq => ix v (eq.symm ▸ H.root)) (iy v))
    (fun h => h.elim na (hd a ax)) (fun h => h.elim nb (hd b bx)))

theorem uniqueSize (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (hu : ∀ a b, U a → U b → a = b) : sz K U ≤ 1 := by
  by_cases h : ∃ u, U u
  · obtain ⟨u, h⟩ := h
    have hle := sz_mono K (P := U) (Q := fun v => v = u) (fun v hv => hu v u hv h)
    rw [sz_singleton K hn hc] at hle
    exact hle
  · have hle := sz_mono K (P := U) (Q := fun _ => False) (fun v hv => h ⟨v, hv⟩)
    rw [sz_empty] at hle
    omega

/-- Failure of a fourth edge forces all leaf-cover vertices into one
triangle and leaves room for at most one away from its bridge end. -/
theorem fewLeaves (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Side K A X x) (G : Side K A Y y)
    (hd : ∀ v, X v → ¬ Y v) (he : A x y)
    (hl : ∀ v, L v → ¬ (X v ∨ Y v)) (hq : ∀ v, Q v → X v ∨ Y v)
    (priv : Small.PrivateNeighbors A L Q)
    (low : ¬ Pack A (fun v => (X v ∨ Y v) ∨ L v) 4) :
    sz K Q ≤ 2 ∧ sz K (fun v => Q v ∧ ¬ (v = x ∨ v = y)) ≤ 1 := by
  have apart : ∀ a b, Q a → Q b → X a → Y b → False := by
    intro a b ha hb ax bY
    have hne : a ≠ b := fun eq => hd b (eq ▸ ax) bY
    have E := (H.opposite hn hc ax).join (G.opposite hn hc bY)
      (fun v h k => hd v h.1 k.1)
    apply low
    apply four hn hc (W := fun v => X v ∨ Y v) hl hq priv ha hb hne E
    · exact fun _ h => h.elim (fun u => .inl u.1) (fun u => .inr u.1)
    · exact fun h => h.elim (fun u => u.2 rfl) (fun u => hd a ax u.1)
    · exact fun h => h.elim (fun u => hd b u.1 bY) (fun u => u.2 rfl)
  have tips : sz K (fun v => Q v ∧ (v = x ∨ v = y)) ≤ 1 := by
    apply uniqueSize hn hc
    rintro a b ⟨ha, ea | ea⟩ ⟨hb, eb | eb⟩
    · exact ea.trans eb.symm
    · exact False.elim (apart a b ha hb (ea.symm ▸ H.root) (eb.symm ▸ G.root))
    · exact False.elim (apart b a hb ha (eb.symm ▸ H.root) (ea.symm ▸ G.root))
    · exact ea.trans eb.symm
  have other : sz K (fun v => Q v ∧ ¬ (v = x ∨ v = y)) ≤ 1 := by
    apply uniqueSize hn hc
    rintro a b ⟨ha, na⟩ ⟨hb, nb⟩
    rcases hq a ha with ax | ay <;> rcases hq b hb with bx | bY
    · exact sameSide hn hc H G hd he (W := fun v => X v ∨ Y v)
        (fun _ h => .inl h) (fun _ h => .inr h) hl hq priv low ha hb ax bx
        (fun e => na (.inl e)) (fun e => nb (.inl e))
    · exact False.elim (apart a b ha hb ax bY)
    · exact False.elim (apart b a hb ha bx ay)
    · exact sameSide hn hc G H (fun v hv h => hd v h hv) (hs _ _ he)
        (W := fun v => X v ∨ Y v) (fun _ h => .inr h) (fun _ h => .inl h)
        hl hq priv low ha hb ay bY (fun e => na (.inr e)) (fun e => nb (.inr e))
  have sp := sz_split K Q (fun v => v = x ∨ v = y)
  exact ⟨by omega, other⟩

/-- Every superset of the two bridge ends dominates all six roots. -/
theorem viaTips (hs : ∀ a b, A a b → A b a)
    (H : Side K A X x) (G : Side K A Y y) (he : A x y)
    (sub : ∀ v, U v → X v ∨ Y v) (hx : U x) (hy : U y) :
    localTotal A (fun v => X v ∨ Y v) U := by
  refine ⟨sub, ?_⟩
  intro v hv
  rcases hv with hv | hv
  · by_cases eq : v = x
    · exact ⟨y, hy, eq.symm ▸ he⟩
    · exact ⟨x, hx, H.edge hv H.root eq⟩
  · by_cases eq : v = y
    · exact ⟨x, hx, eq.symm ▸ hs _ _ he⟩
    · exact ⟨y, hy, G.edge hv G.root eq⟩

theorem Side.pick (H : Side K A X x) (hn : K.Nodup) (hc : ∀ v, v ∈ K) (P : V → Prop) :
    ∃ S, localTotal A X S ∧ (∀ v, X v → P v → S v) ∧
      sz K S ≤ 3 ∧ (sz K S ≤ 2 ∨ ∀ v, X v → P v) := by
  have validSet : ∀ S : V → Prop, (∀ v, S v → X v) → 2 ≤ sz K S → localTotal A X S := by
    intro S sub hsize
    refine ⟨sub, ?_⟩
    intro v hv
    apply Classical.byContradiction
    intro no
    have hle := sz_mono K (P := S) (Q := fun w => w = v) (by
      intro w hw
      exact Classical.byContradiction (fun e => no ⟨w, hw, H.edge hv (sub w hw) (Ne.symm e)⟩))
    rw [sz_singleton K hn hc] at hle
    omega
  have eq := H.size
  by_cases h : ∃ u, X u ∧ ¬ P u
  · obtain ⟨u, hu, hp⟩ := h
    have h1 : sz K (fun v => X v ∧ v = u) = 1 := by
      rw [sz_congr K (P := fun v => X v ∧ v = u) (Q := fun v => v = u) (fun _ =>
        ⟨fun h => h.2, fun e => ⟨e.symm ▸ hu, e⟩⟩), sz_singleton K hn hc]
    have h2 := sz_split K X (fun v => v = u)
    change sz K (fun v => X v ∧ v = u) + sz K (fun v => X v ∧ v ≠ u) = sz K X at h2
    refine ⟨fun v => X v ∧ v ≠ u, validSet (fun v => X v ∧ v ≠ u) (fun _ h => h.1) (by omega),
      ?_, by omega, .inl (by omega)⟩
    exact fun _ hv h => ⟨hv, fun e => hp (e ▸ h)⟩
  · exact ⟨X, validSet X (fun _ h => h) (by omega), fun _ h _ => h, by omega,
      .inr (fun v hv => Classical.byContradiction (fun e => h ⟨v, hv, e⟩))⟩

theorem fourMarks (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Side K A X x) (full : ∀ v, X v → P v) (more : ¬ ∀ v, P v → X v) :
    4 ≤ sz K P := by
  have ex : ∃ u, P u ∧ ¬ X u := by
    apply Classical.byContradiction
    intro no
    exact more (fun v hv => Classical.byContradiction (fun e => no ⟨v, hv, e⟩))
  obtain ⟨u, hu, hnu⟩ := ex
  have hle := sz_mono K (P := fun v => X v ∨ v = u) (Q := P)
    (fun v h => h.elim (full v) (fun e => e.symm ▸ hu))
  rw [sz_or K X (fun v => v = u) (fun _ hv e => hnu (e ▸ hv)), H.size,
    sz_singleton K hn hc] at hle
  exact hle

/-- At most four roots suffice until four are prescribed. Five suffice
unless all six are prescribed. The one-sided case uses the direct edge. -/
theorem selectRoots (hs : ∀ a b, A a b → A b a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Side K A X x) (G : Side K A Y y)
    (hd : ∀ v, X v → ¬ Y v) (he : A x y) (sub : ∀ v, P v → X v ∨ Y v) :
    ∃ S, localTotal A (fun v => X v ∨ Y v) S ∧ (∀ v, P v → S v) ∧ sz K S ≤ 6 ∧
      (sz K S ≤ 4 ∨ 4 ≤ sz K P) ∧ (sz K S ≤ 5 ∨ 6 ≤ sz K P) := by
  by_cases left : ∀ v, P v → X v
  · have hle := sz_or_le K X (fun v => v = y)
    rw [H.size, sz_singleton K hn hc] at hle
    refine ⟨fun v => X v ∨ v = y, viaTips hs H G he ?_ (.inl H.root) (.inr rfl),
      fun v hv => .inl (left v hv), by omega, .inl (by omega), .inl (by omega)⟩
    exact fun _ h => h.elim Or.inl (fun e => .inr (e.symm ▸ G.root))
  by_cases right : ∀ v, P v → Y v
  · have hle := sz_or_le K Y (fun v => v = x)
    rw [G.size, sz_singleton K hn hc] at hle
    refine ⟨fun v => Y v ∨ v = x, viaTips hs H G he ?_ (.inr rfl) (.inl G.root),
      fun v hv => .inl (right v hv), by omega, .inl (by omega), .inl (by omega)⟩
    exact fun _ h => h.elim Or.inr (fun e => .inl (e.symm ▸ H.root))
  obtain ⟨D, ht, hdP, nd, altD⟩ := H.pick hn hc P
  obtain ⟨F, hu, hfP, nf, altF⟩ := G.pick hn hc P
  have size := sz_or_le K D F
  refine ⟨fun v => D v ∨ F v, ⟨?_, ?_⟩, ?_, by omega, ?_, ?_⟩
  · exact fun v h => h.elim (fun u => .inl (ht.1 v u)) (fun u => .inr (hu.1 v u))
  · intro v hv
    rcases hv with hv | hv
    · obtain ⟨w, hw, e⟩ := ht.2 v hv
      exact ⟨w, .inl hw, e⟩
    · obtain ⟨w, hw, e⟩ := hu.2 v hv
      exact ⟨w, .inr hw, e⟩
  · exact fun v hv => (sub v hv).elim (fun h => .inl (hdP v h hv)) (fun h => .inr (hfP v h hv))
  · rcases altD with h | h
    · rcases altF with k | k
      · exact .inl (by omega)
      · exact .inr (fourMarks hn hc G k right)
    · exact .inr (fourMarks hn hc H h left)
  · rcases altD with h | h
    · exact .inl (by omega)
    rcases altF with k | k
    · exact .inl (by omega)
    have hle := sz_mono K (P := fun v => X v ∨ Y v) (Q := P)
      (fun v hv => hv.elim (h v) (k v))
    rw [sz_or K X Y hd, H.size, G.size] at hle
    exact .inr hle

theorem pay {n : Nat} (hs : ∀ a b, A a b → A b a) (hn : K.Nodup)
    (H : Fringe A W B L M T) (ql : Small.Covers A L Q) (rm : Small.Covers A M R)
    (pack : Pack A (fun v => W v ∨ L v) n)
    (dom : localTotal A W U) (marks : ∀ v, Q v ∨ R v → U v)
    (cost : 6 + 3 * sz K U ≤ sz K B + 3 * n) : pays K A B 6 := by
  obtain ⟨E, he, ne⟩ := pack
  refine H.offer hs hn U E dom.1 ?_ he (by rw [ne]; exact cost)
  intro v hv
  rcases hv with hw | hl | hm
  · exact dom.2 v hw
  · obtain ⟨w, hw, e⟩ := ql v hl
    exact ⟨w, marks w (.inl hw), e⟩
  · obtain ⟨w, hw, e⟩ := rm v hm
    exact ⟨w, marks w (.inr hw), e⟩

/-- In the small-fringe case the two bridge ends need at most one more
selected vertex. -/
theorem tiny (hs : ∀ a b, A a b → A b a) (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Side K A X x) (G : Side K A Y y) (he : A x y)
    (hq : ∀ v, Q v → X v ∨ Y v) (hr : ∀ v, R v → X v ∨ Y v)
    (few : sz K (fun v => Q v ∧ ¬ (v = x ∨ v = y)) ≤ 1)
    (small : sz K Q + 2 * sz K R ≤ 2) :
    ∃ S, localTotal A (fun v => X v ∨ Y v) S ∧
      (∀ v, Q v ∨ R v → S v) ∧ sz K S ≤ 3 := by
  let D := fun v => v = x ∨ v = y
  let N := fun v => Q v ∧ ¬ D v
  have hnq := sz_mono K (P := N) (Q := Q) (fun _ h => h.1)
  have hn1 : sz K N ≤ 1 := few
  have hd := sz_or_le K (fun v => v = x) (fun v => v = y)
  rw [sz_singleton K hn hc x, sz_singleton K hn hc y] at hd
  have hd2 : sz K D ≤ 2 := hd
  have hnr := sz_or_le K N R
  have hall := sz_or_le K D (fun v => N v ∨ R v)
  refine ⟨fun v => D v ∨ N v ∨ R v,
    viaTips hs H G he ?_ (.inl (.inl rfl)) (.inl (.inr rfl)), ?_, by omega⟩
  · intro v hv
    rcases hv with (e | e) | hu | hu
    · exact .inl (e.symm ▸ H.root)
    · exact .inr (e.symm ▸ G.root)
    · exact hq v hu.1
    · exact hr v hu
  · intro v h
    by_cases hdv : D v
    · exact .inl hdv
    · exact .inr (h.elim (fun u => .inl ⟨u, hdv⟩) Or.inr)

theorem piece (hs : ∀ a b, A a b → A b a) (hn : K.Nodup) (hc : ∀ v, v ∈ K)
    (H : Side K A X x) (G : Side K A Y y)
    (hd : ∀ v, X v → ¬ Y v) (he : A x y)
    (F : Fringe A (fun v => X v ∨ Y v) B L M T) : pays K A B 6 := by
  have size := fringeSize F hs hn hc
  rw [sz_or K X Y hd, H.size, G.size] at size
  obtain ⟨Q, hq, ql, priv, nq⟩ := smallCover hn hc F.leafOut F.leafRoot
  obtain ⟨R, hr, rm, _, nr⟩ := smallCover hn hc F.midOut F.midRoot
  have np := sz_or_le K Q R
  obtain ⟨S, dom, marks, n6, n4, n5⟩ := selectRoots hs hn hc H G hd he
    (P := fun v => Q v ∨ R v) (fun v h => h.elim (hq v) (hr v))
  by_cases good : Pack A (fun v => (X v ∨ Y v) ∨ L v) 4
  · exact pay hs hn F ql rm good dom marks (by omega)
  have base : Pack A (fun v => (X v ∨ Y v) ∨ L v) 3 :=
    (perfect hn hc H G hd he).lift (fun _ h => .inl h)
  obtain ⟨two, few⟩ := fewLeaves hs hn hc H G hd he F.leafOut hq priv good
  by_cases h : sz K Q + 2 * sz K R ≤ 2
  · obtain ⟨D, ht, hp, nd⟩ := tiny hs hn hc H G he hq hr few h
    exact pay hs hn F ql rm base ht hp (by omega)
  exact pay hs hn F ql rm base dom marks (by omega)

end Twin

/-- A direct edge between disjoint cliques of order at least three
guarantees a deficit of at least six in a connected graph. -/
theorem bridgeBoundSix (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A)
    (h : bridged K A) {gamma mu : Nat}
    (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu) :
    6 ≤ Arithmetic.deficit K.length gamma mu := by
  obtain ⟨U, Z, pair, x, y, hx, hy, he⟩ := h
  obtain ⟨X, H, subX⟩ := Twin.extractSide hn hc pair.left hx
  obtain ⟨Y, G, subY⟩ := Twin.extractSide hn hc pair.right hy
  have hd : ∀ v, X v → ¬ Y v := fun v a b => pair.disjoint v (subX v a) (subY v b)
  let W := fun v => X v ∨ Y v
  have hu := connectedLarge hs conn (H.fork hn hc)
  obtain ⟨L, M, T, F⟩ := splitFringe hs hi hu (W := W) (fun _ _ => True.intro)
  have main := Twin.piece hs hn hc H G hd he F
  have rest := nonnegative hs hi hn hc (aliveLarge hs (outside (fun _ => True) W))
  have whole := payJoin (residualSub A (fun _ => True) W) main rest
  have bound := payGlobal whole hg hm
  omega

theorem bridgeBound (hs : ∀ a b, A a b → A b a) (hi : ∀ a, ¬ A a a)
    (hn : K.Nodup) (hc : ∀ v, v ∈ K) (conn : connected A)
    (h : bridged K A) {gamma mu : Nat}
    (hg : hasTotalDomination K A gamma) (hm : hasMatchingNumber A mu) :
    4 ≤ Arithmetic.deficit K.length gamma mu := by
  have h6 := bridgeBoundSix hs hi hn hc conn h hg hm
  omega

/-- The graph upper bound, with all graph estimates discharged. -/
theorem upper {gamma mu ell f : Nat} (G : Small.GraphData K A gamma mu ell f)
    (conn : connected A) : gamma ≤ mu + f + Arithmetic.cap K.length :=
  upperWithBridge G conn (fun h =>
    bridgeBound G.symm G.irreflexive G.nodup G.cover conn h G.total G.matchNum)

end TotalDominationError.WOW281.Reduction
