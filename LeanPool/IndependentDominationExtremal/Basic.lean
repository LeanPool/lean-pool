/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Finite sums and the graph parameters used in the bound

An enumeration is a list `L` of all vertices without repetitions.  All
algebraic sum identities also hold on lists containing repetitions.  We
introduce the two enumeration hypotheses only where a vertex is counted
exactly once, or when a maximum on the list must be a global maximum.

Sets are predicates on the original vertex type.  In particular a proof
about an induced graph can use the same list, restricting each summand
by `gate`.  For a symmetric relation `H`, the unrestricted sum of its
degrees counts both orientations of every edge.
-/

@[expose] public section
namespace MaxInd

variable {V W : Type}

/-- A natural-number contribution which is zero outside its support. -/
noncomputable def gate (p : Prop) (a : Nat) : Nat := by
  classical
  exact if p then a else 0

/-- Sum over the original enumeration, in list order. -/
noncomputable def tot (L : List V) (f : V → Nat) : Nat :=
  (L.map f).sum

/-- Cardinality relative to the given enumeration. -/
noncomputable def sz (L : List V) (P : V → Prop) : Nat :=
  tot L (fun x => gate (P x) 1)

/-- No ordered pair of vertices in the set is adjacent. -/
def independent (A : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ x y, S x → S y → ¬ A x y

/-- For a simple undirected graph, independence plus domination of
each outside vertex is equivalent to inclusion-maximal independence. -/
def maximalIndependent (A : V → V → Prop) (S : V → Prop) : Prop :=
  independent A S ∧ ∀ x, ¬ S x → ∃ y, S y ∧ A x y

/-- An independent pair exists in `B`, and no triple of distinct
vertices in `B` is independent.  The first conjunct rules out α < 2. -/
def alphaTwo (A : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ u v, B u ∧ B v ∧ u ≠ v ∧ ¬ A u v) ∧
  (∀ x y z, B x → B y → B z →
    x ≠ y → y ≠ z → x ≠ z → A x y ∨ A y z ∨ A x z)

/-! ## Indicator identities -/

@[simp] theorem gate_yes {p : Prop} (h : p) (a : Nat) :
    gate p a = a := by
  simp [gate, h]

@[simp] theorem gate_no {p : Prop} (h : ¬ p) (a : Nat) :
    gate p a = 0 := by
  simp [gate, h]

@[simp] theorem gate_zero (p : Prop) : gate p 0 = 0 := by
  by_cases h : p
  · exact gate_yes h 0
  · exact gate_no h 0

theorem gate_le (p : Prop) (a : Nat) : gate p a ≤ a := by
  by_cases h : p <;> simp [gate, h]

theorem gate_mono {p q : Prop} {a b : Nat} (hp : p → q) (h : a ≤ b) :
    gate p a ≤ gate q b := by
  by_cases ha : p
  · rw [gate_yes ha, gate_yes (hp ha)]
    exact h
  · rw [gate_no ha]
    exact Nat.zero_le _

theorem gate_and (p q : Prop) (a : Nat) :
    gate (p ∧ q) a = gate p (gate q a) := by
  by_cases h : p <;> by_cases k : q <;> simp [gate, h, k]

theorem gate_add (p : Prop) (a b : Nat) :
    gate p (a + b) = gate p a + gate p b := by
  by_cases h : p <;> simp [gate, h]

theorem gate_mul_left (p : Prop) (a b : Nat) :
    gate p (a * b) = a * gate p b := by
  by_cases h : p <;> simp [gate, h]

theorem gate_mul_right (p : Prop) (a b : Nat) :
    gate p (a * b) = gate p a * b := by
  by_cases h : p <;> simp [gate, h]

/-! ## List sums

The `_mem` lemmas only require pointwise hypotheses on the list.
Their shorter counterparts accept hypotheses on the full vertex type.
-/

@[simp] theorem tot_nil (f : V → Nat) : tot [] f = 0 := by
  simp [tot]

@[simp] theorem tot_cons (x : V) (L : List V) (f : V → Nat) :
    tot (x :: L) f = f x + tot L f := by
  simp [tot]

theorem tot_congr (L : List V) {f g : V → Nat} (h : ∀ x, f x = g x) :
    tot L f = tot L g := by
  rw [funext h]

theorem tot_mono_mem (L : List V) {f g : V → Nat}
    (h : ∀ x ∈ L, f x ≤ g x) : tot L f ≤ tot L g := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [tot_cons, tot_cons]
    exact Nat.add_le_add (h x (List.mem_cons.mpr (.inl rfl)))
      (ih (fun y hy => h y (List.mem_cons.mpr (.inr hy))))

theorem tot_mono (L : List V) {f g : V → Nat} (h : ∀ x, f x ≤ g x) :
    tot L f ≤ tot L g :=
  tot_mono_mem L (fun x _ => h x)

theorem tot_add (L : List V) (f g : V → Nat) :
    tot L (fun x => f x + g x) = tot L f + tot L g := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [tot_cons, ih]
    omega

theorem tot_const (L : List V) (a : Nat) :
    tot L (fun _ => a) = L.length * a := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [tot_cons, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

@[simp] theorem tot_zero (L : List V) : tot L (fun _ => 0) = 0 := by
  rw [tot_const, Nat.mul_zero]

theorem tot_mul_left (L : List V) (a : Nat) (f : V → Nat) :
    tot L (fun x => a * f x) = a * tot L f := by
  induction L with
  | nil => simp
  | cons x L ih => rw [tot_cons, ih, tot_cons, Nat.mul_add]

theorem tot_mul_right (L : List V) (f : V → Nat) (a : Nat) :
    tot L (fun x => f x * a) = tot L f * a := by
  induction L with
  | nil => simp
  | cons x L ih => rw [tot_cons, ih, tot_cons, Nat.add_mul]

/-- Switch summation order. The two lists may have different types. -/
theorem tot_swap (L : List V) (K : List W) (f : V → W → Nat) :
    tot L (fun x => tot K (fun y => f x y)) =
      tot K (fun y => tot L (fun x => f x y)) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [tot_cons, tot_add, ih]

/-- A gate constant in the summation variable can be pulled out. -/
theorem tot_gate_const (L : List V) (p : Prop) (f : V → Nat) :
    tot L (fun x => gate p (f x)) = gate p (tot L f) := by
  by_cases h : p <;> simp [gate, h]

/-- Sum of a fixed value over the vertices satisfying a predicate. -/
theorem tot_gate (L : List V) (P : V → Prop) (a : Nat) :
    tot L (fun x => gate (P x) a) = sz L P * a := by
  unfold sz
  rw [← tot_mul_right]
  apply tot_congr
  intro x
  by_cases h : P x <;> simp [gate, h]

/-! ## Cardinalities -/

theorem sz_congr (L : List V) {P Q : V → Prop} (h : ∀ x, P x ↔ Q x) :
    sz L P = sz L Q := by
  rw [funext (fun x => propext (h x))]

theorem sz_mono (L : List V) {P Q : V → Prop} (h : ∀ x, P x → Q x) :
    sz L P ≤ sz L Q := by
  unfold sz
  apply tot_mono
  intro x
  exact gate_mono (h x) (Nat.le_refl 1)

@[simp] theorem sz_univ (L : List V) : sz L (fun _ => True) = L.length := by
  simp [sz, gate, tot_const]

@[simp] theorem sz_empty (L : List V) : sz L (fun _ => False) = 0 := by
  simp [sz, gate]

theorem sz_le_length (L : List V) (P : V → Prop) : sz L P ≤ L.length := by
  have h := sz_mono L (P := P) (Q := fun _ => True) (fun _ _ => True.intro)
  rw [sz_univ] at h
  exact h

/-- Partition a predicate by a second predicate, with no subtraction. -/
theorem sz_split (L : List V) (P Q : V → Prop) :
    sz L (fun x => P x ∧ Q x) + sz L (fun x => P x ∧ ¬ Q x) = sz L P := by
  unfold sz
  rw [← tot_add]
  apply tot_congr
  intro x
  by_cases h : Q x <;> by_cases k : P x <;> simp [gate, h, k]

theorem sz_compl (L : List V) (P : V → Prop) :
    sz L P + sz L (fun x => ¬ P x) = L.length := by
  simpa using sz_split L (fun _ => True) P

theorem sz_or_le (L : List V) (P Q : V → Prop) :
    sz L (fun x => P x ∨ Q x) ≤ sz L P + sz L Q := by
  unfold sz
  rw [← tot_add]
  apply tot_mono
  intro x
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [gate, hp, hq]

/-- Exact additivity for disjoint supports. -/
theorem sz_or (L : List V) (P Q : V → Prop) (h : ∀ x, P x → ¬ Q x) :
    sz L (fun x => P x ∨ Q x) = sz L P + sz L Q := by
  unfold sz
  rw [← tot_add]
  apply tot_congr
  intro x
  by_cases hp : P x
  · simp [gate, hp, h x hp]
  · by_cases hq : Q x <;> simp [gate, hp, hq]

theorem sz_singleton_absent (L : List V) (a : V) (ha : a ∉ L) :
    sz L (fun x => x = a) = 0 := by
  unfold sz
  induction L with
  | nil => simp
  | cons x L ih =>
    have hxa : x ≠ a := fun h => ha (List.mem_cons.mpr (.inl h.symm))
    have hat : a ∉ L := fun h => ha (List.mem_cons.mpr (.inr h))
    rw [tot_cons, gate_no hxa, ih hat, Nat.zero_add]

theorem sz_singleton_mem (L : List V) (hn : L.Nodup) (a : V) (ha : a ∈ L) :
    sz L (fun x => x = a) = 1 := by
  induction L with
  | nil => cases ha
  | cons x L ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with h | h
    · subst x
      have h0 := sz_singleton_absent L a hx
      unfold sz at h0 ⊢
      rw [tot_cons, gate_yes (rfl : a = a), h0, Nat.add_zero]
    · have hxa : x ≠ a := fun e => hx (e.symm ▸ h)
      have h1 := ih ht h
      unfold sz at h1 ⊢
      rw [tot_cons, gate_no hxa, h1, Nat.zero_add]

/-- In a complete enumeration each singleton contributes exactly one. -/
theorem sz_singleton (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L) (a : V) :
    sz L (fun x => x = a) = 1 :=
  sz_singleton_mem L hn a (hc a)

theorem sz_pos (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {P : V → Prop} {a : V} (ha : P a) : 0 < sz L P := by
  have h := sz_mono L (P := fun x => x = a) (Q := P)
    (fun _ he => he.symm ▸ ha)
  rw [sz_singleton L hn hc a] at h
  exact h

/-! ## Existence of a maximizer

The seed may be taken from the independent pair in `alphaTwo`. The
function being maximized may be a degree restricted to an empty set.
This avoids any nonemptiness assumption on the induced vertex set.
-/

theorem exists_upper_on (L : List V) (seed : V) (f : V → Nat) :
    ∃ x, ∀ y ∈ L, f y ≤ f x := by
  induction L with
  | nil =>
    refine ⟨seed, ?_⟩
    intro y hy
    cases hy
  | cons a L ih =>
    obtain ⟨x, hx⟩ := ih
    rcases Nat.le_total (f a) (f x) with h | h
    · refine ⟨x, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact h
      · exact hx y hy
    · refine ⟨a, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact Nat.le_refl _
      · exact Nat.le_trans (hx y hy) h

theorem exists_max (L : List V) (hc : ∀ x, x ∈ L) (seed : V) (f : V → Nat) :
    ∃ x, ∀ y, f y ≤ f x := by
  obtain ⟨x, hx⟩ := exists_upper_on L seed f
  exact ⟨x, fun y => hx y (hc y)⟩

end MaxInd
