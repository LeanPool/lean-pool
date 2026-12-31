/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.InducedSunEncodings.SunWeak
public import LeanPool.InducedSunEncodings.SunCycle

/-!
# The weakly chordal host and its unordered suns

The graph in both arguments is literally SunCycle.Adj. Its left summand
is the clique in SunWeak.CliqueMatching. The two definitions of a cyclic
successor agree, including wraparound.

The counting objects are predicates on labels and on host vertices.
Witness enumerations are existential, so choosing another starting point
or orientation does not create a new object. Expansion takes all endpoints
of the selected labels. Restriction to labels is its inverse on suns.
-/

@[expose] public section
namespace SunHost
open SunCycle

universe u v w z

variable {A : Type u} {B : Type v} {X : Type w} {Y : Type z}
  {inc : A → B → Prop} {conf : A → A → Prop} {k l n : Nat}

/-- The forward edges of the two cyclic index conventions agree. -/
theorem nextTo_iff_step (i j : Fin k) : SunWeak.nextTo i j ↔ j = step i := by
  have hs := step_cases i
  unfold SunWeak.nextTo
  constructor
  · intro h
    apply Fin.ext
    omega
  · intro h
    have hv := congrArg Fin.val h
    omega

/-- The host vertex s belongs to the base vertex summand that forms the clique. -/
def InClique (s : B ⊕ A) : Prop := ∃ x : B, s = .inl x

theorem outside {s : B ⊕ A} (h : ¬ InClique s) : ∃ a : A, s = .inr a := by
  cases s with
  | inl x => exact False.elim (h ⟨x, rfl⟩)
  | inr a => exact ⟨a, rfl⟩

/-- Arbitrary cross-incidences suffice for this part. -/
theorem cliqueMatching (inc : A → B → Prop) (hm : Matching conf) :
    SunWeak.CliqueMatching (Adj inc conf) InClique := by
  refine ⟨fun _ _ h => adj_symm hm h, fun s => adj_irrefl hm s, ?_, ?_⟩
  · rintro s t ⟨x, rfl⟩ ⟨y, rfl⟩ hne
    change x ≠ y
    exact fun he => hne (congrArg Sum.inl he)
  · intro s t r hs ht hr hst hsr
    obtain ⟨a, rfl⟩ := outside hs
    obtain ⟨b, rfl⟩ := outside ht
    obtain ⟨d, rfl⟩ := outside hr
    exact congrArg Sum.inr (hm.unique a b d hst hsr)

/-- One host works for all lengths simultaneously. The endpoint bound
is needed for the correspondence, while weak chordality uses only hm. -/
theorem host (hc : AtMostTwo inc) (hm : Matching conf) :
    SunWeak.WeaklyChordal (Adj inc conf) ∧
      ∀ k : Nat, (∃ c t : Fin k → B ⊕ A, Sun (Adj inc conf) c t) ↔
        ∃ (x : Fin k → B) (e : Fin k → A), Compatible inc conf x e :=
  ⟨(cliqueMatching inc hm).weaklyChordal, sun_iff_compatible hc hm⟩

/-- The element s occurs at some index of f. -/
def imageSet (f : Fin k → X) (s : X) : Prop := ∃ i, f i = s

/-- The vertex s occurs in the center list or the tip list. -/
def support (c t : Fin k → X) (s : X) : Prop := imageSet c s ∨ imageSet t s

variable {c t : Fin k → B ⊕ A} {c' t' : Fin l → B ⊕ A}

theorem tip_outside (hc : AtMostTwo inc) (hm : Matching conf)
    (h : Sun (Adj inc conf) c t) (i : Fin k) : ¬ InClique (t i) := by
  obtain ⟨a, ha⟩ := tip_inr hc hm h i
  rintro ⟨b, hb⟩
  have he : (Sum.inr a : B ⊕ A) = .inl b := ha.symm.trans hb
  cases he

theorem center_role (hc : AtMostTwo inc) (hm : Matching conf)
    (h : Sun (Adj inc conf) c t) (s : B ⊕ A) :
    imageSet c s ↔ support c t s ∧ InClique s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inl ⟨i, rfl⟩, center_inl hc hm h i⟩
  · rintro ⟨hx, hs⟩
    rcases hx with hcen | ⟨i, rfl⟩
    · exact hcen
    · exact False.elim (tip_outside hc hm h i hs)

theorem tip_role (hc : AtMostTwo inc) (hm : Matching conf)
    (h : Sun (Adj inc conf) c t) (s : B ⊕ A) :
    imageSet t s ↔ support c t s ∧ ¬ InClique s := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inr ⟨i, rfl⟩, tip_outside hc hm h i⟩
  · rintro ⟨hx, hs⟩
    rcases hx with ⟨i, rfl⟩ | htip
    · exact False.elim (hs (center_inl hc hm h i))
    · exact htip

/-- Equality of the unordered supports forces equality of the role sets
even when the two witnessing enumerations have different index types. -/
theorem roles_unique (hc : AtMostTwo inc) (hm : Matching conf)
    (h : Sun (Adj inc conf) c t) (h' : Sun (Adj inc conf) c' t')
    (he : support c t = support c' t') :
    imageSet c = imageSet c' ∧ imageSet t = imageSet t' := by
  constructor
  · funext s
    apply propext
    rw [center_role hc hm h s, center_role hc hm h' s, he]
  · funext s
    apply propext
    rw [tip_role hc hm h s, tip_role hc hm h' s, he]

/-- The labels are the edges being counted, even if two distinct labels
happen to have the same endpoints in the ambient incidence structure. -/
def CycleSet (inc : A → B → Prop) (conf : A → A → Prop) (k : Nat) (L : A → Prop) : Prop :=
  ∃ (x : Fin k → B) (e : Fin k → A), Compatible inc conf x e ∧ L = imageSet e

/-- S is exactly the vertex set of an induced sun with k centers in the host. -/
def SunSet (inc : A → B → Prop) (conf : A → A → Prop) (k : Nat)
    (S : B ⊕ A → Prop) : Prop :=
  ∃ c t : Fin k → B ⊕ A, Sun (Adj inc conf) c t ∧ S = support c t

/-- The host set containing exactly the labels in L and all base vertices incident to them. -/
def expand (inc : A → B → Prop) (L : A → Prop) : B ⊕ A → Prop
  | .inl b => ∃ a, L a ∧ inc a b
  | .inr a => L a

/-- The label a belongs to the label part of the host set S. -/
def labels (S : B ⊕ A → Prop) (a : A) : Prop := S (.inr a)

theorem labels_expand (inc : A → B → Prop) (L : A → Prop) :
    labels (expand inc L) = L := rfl

/-- Endpoint recovery is in the whole base graph, including vertices
outside the displayed cycle. -/
theorem endpoints (hc : AtMostTwo inc) {x : Fin k → B} {e : Fin k → A}
    (h : Compatible inc conf x e) (i : Fin k) (b : B) :
    inc (e i) b ↔ b = x i ∨ b = x (step i) := by
  obtain ⟨_, _, _, _, hne⟩ := around h.size i
  have hxy : x i ≠ x (step i) := fun he => hne (h.vertices i (step i) he)
  obtain ⟨hl, hr⟩ := h.ends i
  constructor
  · exact hc (e i) (x i) (x (step i)) b hl hr hxy
  · rintro (rfl | rfl)
    · exact hl
    · exact hr

theorem expand_support (hc : AtMostTwo inc) {x : Fin k → B} {e : Fin k → A}
    (h : Compatible inc conf x e) :
    expand inc (imageSet e) =
      support (fun i => .inl (x i)) (fun i => .inr (e i)) := by
  funext s
  apply propext
  cases s with
  | inl b =>
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, hi⟩
      rcases (endpoints hc h i b).mp hi with he | he
      · exact Or.inl ⟨i, congrArg Sum.inl he.symm⟩
      · exact Or.inl ⟨step i, congrArg Sum.inl he.symm⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · have he : x i = b := Sum.inl.inj hi
        subst b
        exact ⟨e i, ⟨i, rfl⟩, (h.ends i).1⟩
      · cases hi
  | inr a =>
    constructor
    · rintro ⟨i, hi⟩
      exact Or.inr ⟨i, congrArg Sum.inr hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · cases hi
      · exact ⟨i, Sum.inr.inj hi⟩

/-- Restricted inverse laws avoid selecting an ordering for any set. -/
structure InverseOn (P : X → Prop) (Q : Y → Prop) (f : X → Y) (g : Y → X) : Prop where
  /-- For every x satisfying P, its image under f satisfies Q and applying g recovers x. -/
  forward : ∀ x, P x → Q (f x) ∧ g (f x) = x
  /-- For every y satisfying Q, its image under g satisfies P and applying f recovers y. -/
  backward : ∀ y, Q y → P (g y) ∧ f (g y) = y

/-- Unordered label sets of compatible cycles correspond bijectively
to unordered vertex sets inducing suns, at each fixed length. -/
theorem unordered_bijection (hc : AtMostTwo inc) (hm : Matching conf) (k : Nat) :
    InverseOn (CycleSet inc conf k) (SunSet inc conf k) (expand inc) labels := by
  constructor
  · rintro L ⟨x, e, h, rfl⟩
    exact ⟨⟨(fun i => .inl (x i)), (fun i => .inr (e i)),
      (embedded_iff hc x e).mpr h, expand_support hc h⟩, labels_expand inc _⟩
  · rintro S ⟨c, t, h, rfl⟩
    obtain ⟨x, e, hx, hcen, htip⟩ := (ordered_iff hc hm c t).mp h
    rw [hcen, htip, ← expand_support hc hx, labels_expand]
    exact ⟨⟨x, e, hx, rfl⟩, rfl⟩

/-- The same inverse maps work when the length is forgotten. The
objects counted still carry no length tag and no order. -/
theorem all_lengths_bijection (hc : AtMostTwo inc) (hm : Matching conf) :
    InverseOn (fun L => ∃ k, CycleSet inc conf k L)
      (fun S => ∃ k, SunSet inc conf k S) (expand inc) labels := by
  constructor
  · rintro L ⟨k, h⟩
    obtain ⟨hs, he⟩ := (unordered_bijection hc hm k).forward L h
    exact ⟨⟨k, hs⟩, he⟩
  · rintro S ⟨k, h⟩
    obtain ⟨hl, he⟩ := (unordered_bijection hc hm k).backward S h
    exact ⟨⟨k, hl⟩, he⟩

/-- Exact finite cardinality by a complete, duplicate-free enumeration. -/
def HasCount (P : X → Prop) (n : Nat) : Prop :=
  ∃ d : Fin n → X, (∀ i j, d i = d j → i = j) ∧ ∀ x, P x ↔ imageSet d x

variable {P : X → Prop} {Q : Y → Prop} {f : X → Y} {g : Y → X}

theorem InverseOn.transfer (h : InverseOn P Q f g) (hp : HasCount P n) :
    HasCount Q n := by
  obtain ⟨d, inj, cover⟩ := hp
  have hi (i : Fin n) : Q (f (d i)) ∧ g (f (d i)) = d i :=
    h.forward (d i) ((cover (d i)).mpr ⟨i, rfl⟩)
  refine ⟨fun i => f (d i), ?_, ?_⟩
  · intro i j he
    exact inj i j ((hi i).2.symm.trans ((congrArg g he).trans (hi j).2))
  · intro y
    constructor
    · intro hy
      obtain ⟨hgy, hfg⟩ := h.backward y hy
      obtain ⟨i, he⟩ := (cover (g y)).mp hgy
      exact ⟨i, (congrArg f he).trans hfg⟩
    · rintro ⟨i, rfl⟩
      exact (hi i).1

theorem InverseOn.count_iff (h : InverseOn P Q f g) (n : Nat) :
    HasCount P n ↔ HasCount Q n := by
  have rev : InverseOn Q P g f := ⟨h.backward, h.forward⟩
  exact ⟨h.transfer, rev.transfer⟩

theorem count_iff (hc : AtMostTwo inc) (hm : Matching conf) (k n : Nat) :
    HasCount (CycleSet inc conf k) n ↔ HasCount (SunSet inc conf k) n :=
  (unordered_bijection hc hm k).count_iff n

theorem all_lengths_count_iff (hc : AtMostTwo inc) (hm : Matching conf) (n : Nat) :
    HasCount (fun L => ∃ k, CycleSet inc conf k L) n ↔
    HasCount (fun S => ∃ k, SunSet inc conf k S) n :=
  (all_lengths_bijection hc hm).count_iff n

end SunHost
