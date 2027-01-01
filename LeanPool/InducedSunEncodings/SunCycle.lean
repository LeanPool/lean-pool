/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Induced suns and cycles avoiding paired labels

A label has at most two endpoints. Distinct labels may have the same
endpoints, and unused labels need not have two endpoints. The matching
may leave labels uncovered. No finiteness or decidable equality is needed.
The correspondence preserves the ordered witnesses and their common size.
-/

@[expose] public section
namespace SunCycle

universe u v w

variable {A : Type u} {B : Type v} {V : Type w} {k : Nat}

/-- Any two distinct endpoints exhaust the incidence set of their label. -/
def AtMostTwo (inc : A → B → Prop) : Prop :=
  ∀ (a : A) (x y z : B), inc a x → inc a y → x ≠ y → inc a z → z = x ∨ z = y

/-- The conflict relation is a matching on labels, allowing isolated labels. -/
structure Matching (conf : A → A → Prop) : Prop where
  /-- A conflict in one direction implies a conflict in the reverse direction. -/
  symm : ∀ a b, conf a b → conf b a
  /-- No label conflicts with itself. -/
  irrefl : ∀ a, ¬ conf a a
  /-- Each label conflicts with at most one label. -/
  unique : ∀ a b d, conf a b → conf a d → b = d

/-- The left part is the clique and the right part carries the conflicts. -/
def Adj (inc : A → B → Prop) (conf : A → A → Prop) : B ⊕ A → B ⊕ A → Prop
  | .inl x, .inl y => x ≠ y
  | .inl x, .inr a => inc a x
  | .inr a, .inl x => inc a x
  | .inr a, .inr b => conf a b

variable {inc : A → B → Prop} {conf : A → A → Prop}

theorem adj_symm (hm : Matching conf) {s t : B ⊕ A}
    (h : Adj inc conf s t) : Adj inc conf t s := by
  cases s with
  | inl x =>
    cases t with
    | inl y => exact Ne.symm (show x ≠ y from h)
    | inr _ => exact h
  | inr a =>
    cases t with
    | inl _ => exact h
    | inr b => exact hm.symm a b h

theorem adj_irrefl (hm : Matching conf) (s : B ⊕ A) : ¬ Adj inc conf s s := by
  cases s with
  | inl _ => exact fun h => h rfl
  | inr a => exact hm.irrefl a

/-- Successor in the fixed cyclic order, including the last-to-first step. -/
def step (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

theorem step_cases (i : Fin k) :
    (i.val + 1 < k ∧ (step i).val = i.val + 1) ∨
    (i.val + 1 = k ∧ (step i).val = 0) := by
  unfold step
  split
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-- Both cyclic neighbors exist and they and the given index are distinct. -/
theorem around (hk : 3 ≤ k) (i : Fin k) :
    ∃ p : Fin k, step p = i ∧ p ≠ i ∧ p ≠ step i ∧ i ≠ step i := by
  have predExists : ∃ p : Fin k,
      (i.val = 0 ∧ p.val + 1 = k) ∨ p.val + 1 = i.val := by
    by_cases hz : i.val = 0
    · refine ⟨⟨k - 1, by omega⟩, Or.inl ⟨hz, ?_⟩⟩
      change k - 1 + 1 = k
      omega
    · refine ⟨⟨i.val - 1, by omega⟩, Or.inr ?_⟩
      change i.val - 1 + 1 = i.val
      omega
  obtain ⟨p, hp⟩ := predExists
  have hs := step_cases p
  have hi := step_cases i
  refine ⟨p, Fin.ext (by omega), ?_, ?_, ?_⟩
  all_goals
    intro he
    have hv := congrArg Fin.val he
    omega

theorem step_twice_ne (hk : 3 ≤ k) (i : Fin k) : step (step i) ≠ i := by
  have hi := step_cases i
  have hs := step_cases (step i)
  intro he
  have hv := congrArg Fin.val he
  omega

/-- An ordered induced sun in a simple undirected graph. Neither group
is required by this definition to lie in a particular part of the host. -/
structure Sun (R : V → V → Prop) (c t : Fin k → V) : Prop where
  /-- The sun has at least three centers. -/
  size : 3 ≤ k
  /-- Different center positions represent distinct vertices. -/
  centers : ∀ i j, c i = c j → i = j
  /-- Different tip positions represent distinct vertices. -/
  tips : ∀ i j, t i = t j → i = j
  /-- No center coincides with any tip. -/
  separate : ∀ i j, c i ≠ t j
  /-- Centers at distinct positions are adjacent. -/
  clique : ∀ i j, i ≠ j → R (c i) (c j)
  /-- Tips at distinct positions are nonadjacent. -/
  independent : ∀ i j, i ≠ j → ¬ R (t i) (t j)
  /-- Among the centers, tip i is adjacent exactly to center i and its cyclic successor. -/
  cross : ∀ i j, R (t i) (c j) ↔ j = i ∨ j = step i

/-- A simple cycle in the incidence graph's labeled base graph. Only
positive endpoint incidences are required. Label injectivity follows. -/
structure Compatible (inc : A → B → Prop) (conf : A → A → Prop)
    (x : Fin k → B) (e : Fin k → A) : Prop where
  /-- The cycle has length at least three. -/
  size : 3 ≤ k
  /-- Distinct cycle positions have distinct base vertices. -/
  vertices : ∀ i j, x i = x j → i = j
  /-- The label at each position is incident to that vertex and its cyclic successor. -/
  ends : ∀ i, inc (e i) (x i) ∧ inc (e i) (x (step i))
  /-- No ordered pair of distinct cycle positions carries conflicting labels. -/
  avoids : ∀ i j, i ≠ j → ¬ conf (e i) (e j)

/-- A label cannot have four pairwise distinct neighbors in the host.
If one neighbor is a label, the other three would all be endpoints. -/
theorem label_no_four (hc : AtMostTwo inc) (hm : Matching conf)
    (a : A) (s t u₁ u₂ : B ⊕ A)
    (hs : Adj inc conf (.inr a) s) (ht : Adj inc conf (.inr a) t)
    (h₁ : Adj inc conf (.inr a) u₁) (h₂ : Adj inc conf (.inr a) u₂)
    (hst : s ≠ t) (hs₁ : s ≠ u₁) (hs₂ : s ≠ u₂)
    (ht₁ : t ≠ u₁) (ht₂ : t ≠ u₂) (h₁₂ : u₁ ≠ u₂) : False := by
  have other : ∀ (b : A) {r : B ⊕ A}, conf a b → Adj inc conf (.inr a) r →
      r ≠ .inr b → ∃ x : B, r = .inl x := by
    intro b r hb hr hne
    cases r with
    | inl x => exact ⟨x, rfl⟩
    | inr d => exact False.elim (hne (congrArg Sum.inr (hm.unique a d b hr hb)))
  have three : ∀ {r q z : B ⊕ A},
      Adj inc conf (.inr a) r → Adj inc conf (.inr a) q → Adj inc conf (.inr a) z →
      r ≠ q → r ≠ z → q ≠ z →
      (∃ x : B, r = .inl x) → (∃ y : B, q = .inl y) → (∃ d : B, z = .inl d) →
      False := by
    rintro r q z hr hq hz hrq hrz hqz ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨d, rfl⟩
    have hxy : x ≠ y := fun he => hrq (congrArg Sum.inl he)
    rcases hc a x y d hr hq hxy hz with he | he
    · exact hrz (congrArg Sum.inl he.symm)
    · exact hqz (congrArg Sum.inl he.symm)
  cases s with
  | inr b =>
    exact three ht h₁ h₂ ht₁ ht₂ h₁₂ (other b hs ht (Ne.symm hst))
      (other b hs h₁ (Ne.symm hs₁)) (other b hs h₂ (Ne.symm hs₂))
  | inl x =>
    cases t with
    | inr b =>
      exact three hs h₁ h₂ hs₁ hs₂ h₁₂ ⟨x, rfl⟩
        (other b ht h₁ (Ne.symm ht₁)) (other b ht h₂ (Ne.symm ht₂))
    | inl y =>
      cases u₁ with
      | inr b =>
        exact three hs ht h₂ hst hs₂ ht₂ ⟨x, rfl⟩ ⟨y, rfl⟩
          (other b h₁ h₂ (Ne.symm h₁₂))
      | inl z =>
        exact three hs ht h₁ hst hs₁ ht₁ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩

variable {c t : Fin k → B ⊕ A}

/-- A center sees its two neighboring centers and two distinct tips. -/
theorem center_inl (hc : AtMostTwo inc) (hm : Matching conf)
    (h : Sun (Adj inc conf) c t) (i : Fin k) : ∃ x : B, c i = .inl x := by
  cases hi : c i with
  | inl x => exact ⟨x, rfl⟩
  | inr a =>
    obtain ⟨p, hp, hpi, hps, his⟩ := around h.size i
    have h₁ := h.clique i p (Ne.symm hpi)
    have h₂ := h.clique i (step i) his
    have h₃ := adj_symm hm ((h.cross p i).mpr (Or.inr hp.symm))
    have h₄ := adj_symm hm ((h.cross i i).mpr (Or.inl rfl))
    rw [hi] at h₁ h₂ h₃ h₄
    exact False.elim (label_no_four hc hm a (c p) (c (step i)) (t p) (t i)
      h₁ h₂ h₃ h₄ (fun he => hps (h.centers p (step i) he))
      (h.separate p p) (h.separate p i) (h.separate (step i) p)
      (h.separate (step i) i) (fun he => hpi (h.tips p i he)))

/-- The preceding center is a nonneighbor of tip i, even when k = 3. -/
theorem tip_inr (hc : AtMostTwo inc) (hm : Matching conf)
    (h : Sun (Adj inc conf) c t) (i : Fin k) : ∃ a : A, t i = .inr a := by
  cases hi : t i with
  | inr a => exact ⟨a, rfl⟩
  | inl x =>
    obtain ⟨p, _, hpi, hps, _⟩ := around h.size i
    obtain ⟨y, hp⟩ := center_inl hc hm h p
    have hne := h.separate p i
    rw [hp, hi] at hne
    have ha : Adj inc conf (t i) (c p) := by
      rw [hi, hp]
      change x ≠ y
      exact fun he => hne (congrArg Sum.inl he.symm)
    exact False.elim (((h.cross i p).mp ha).elim hpi hps)

variable {x : Fin k → B} {e : Fin k → A}

/-- No label on the cycle can introduce extra tip-center edges. -/
theorem exact_inc (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (i j : Fin k) : inc (e i) (x j) ↔ j = i ∨ j = step i := by
  obtain ⟨_, _, _, _, hne⟩ := around h.size i
  have hxy : x i ≠ x (step i) := fun he => hne (h.vertices i (step i) he)
  obtain ⟨hl, hr⟩ := h.ends i
  constructor
  · intro hj
    rcases hc (e i) (x i) (x (step i)) (x j) hl hr hxy hj with he | he
    · exact Or.inl (h.vertices j i he)
    · exact Or.inr (h.vertices j (step i) he)
  · rintro (rfl | rfl)
    · exact hl
    · exact hr

/-- Reusing a label at a different index would give a cycle of length two. -/
theorem labels_injective (hc : AtMostTwo inc) (h : Compatible inc conf x e)
    (i j : Fin k) (he : e i = e j) : i = j := by
  have hj := (h.ends j).1
  rw [← he] at hj
  rcases (exact_inc hc h i j).mp hj with hji | hji
  · exact hji.symm
  · subst j
    have hs := (h.ends (step i)).2
    rw [← he] at hs
    obtain ⟨_, _, _, _, hne⟩ := around h.size (step i)
    exact False.elim (((exact_inc hc h i (step (step i))).mp hs).elim
      (step_twice_ne h.size i) (Ne.symm hne))

/-- The canonical embedding of ordered cycle data is a sun exactly when
the labels at distinct positions avoid all forbidden pairs. -/
theorem embedded_iff (hc : AtMostTwo inc) (x : Fin k → B) (e : Fin k → A) :
    Sun (Adj inc conf) (fun i => .inl (x i)) (fun i => .inr (e i)) ↔
      Compatible inc conf x e := by
  constructor
  · intro h
    refine ⟨h.size, ?_, ?_, h.independent⟩
    · intro i j he
      exact h.centers i j (congrArg Sum.inl he)
    · intro i
      exact ⟨(h.cross i i).mpr (Or.inl rfl), (h.cross i (step i)).mpr (Or.inr rfl)⟩
  · intro h
    refine ⟨h.size, ?_, ?_, ?_, ?_, h.avoids, ?_⟩
    · intro i j he
      exact h.vertices i j (Sum.inl.inj he)
    · intro i j he
      exact labels_injective hc h i j (Sum.inr.inj he)
    · intro i j he
      cases he
    · intro i j hij
      change x i ≠ x j
      exact fun he => hij (h.vertices i j he)
    · intro i j
      exact exact_inc hc h i j

/-- Every ordered sun is the canonical embedding of compatible cycle
data, with exactly the given order on both groups of vertices. -/
theorem ordered_iff (hc : AtMostTwo inc) (hm : Matching conf)
    (c t : Fin k → B ⊕ A) :
    Sun (Adj inc conf) c t ↔
      ∃ (x : Fin k → B) (e : Fin k → A), Compatible inc conf x e ∧
        c = (fun i => .inl (x i)) ∧ t = (fun i => .inr (e i)) := by
  constructor
  · intro h
    let x : Fin k → B := fun i => Classical.choose (center_inl hc hm h i)
    let e : Fin k → A := fun i => Classical.choose (tip_inr hc hm h i)
    have hx : c = (fun i => .inl (x i)) :=
      funext (fun i => Classical.choose_spec (center_inl hc hm h i))
    have he : t = (fun i => .inr (e i)) :=
      funext (fun i => Classical.choose_spec (tip_inr hc hm h i))
    refine ⟨x, e, ?_, hx, he⟩
    apply (embedded_iff (conf := conf) hc x e).mp
    rw [← hx, ← he]
    exact h
  · rintro ⟨x, e, h, rfl, rfl⟩
    exact (embedded_iff hc x e).mpr h

/-- The size parameter is unchanged in both directions. -/
theorem sun_iff_compatible (hc : AtMostTwo inc) (hm : Matching conf) (k : Nat) :
    (∃ c t : Fin k → B ⊕ A, Sun (Adj inc conf) c t) ↔
      ∃ (x : Fin k → B) (e : Fin k → A), Compatible inc conf x e := by
  constructor
  · rintro ⟨c, t, h⟩
    obtain ⟨x, e, hxe, _, _⟩ := (ordered_iff hc hm c t).mp h
    exact ⟨x, e, hxe⟩
  · rintro ⟨x, e, h⟩
    exact ⟨(fun i => .inl (x i)), (fun i => .inr (e i)), (embedded_iff hc x e).mpr h⟩

end SunCycle
