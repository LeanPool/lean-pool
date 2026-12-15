/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Ring.Parity

/-! Zero-based Jordan–Wigner indices and physical spin sites. -/

@[expose] public section

namespace C113

open scoped BigOperators

/-- The phase-free binary label of one Jordan–Wigner Majorana at a physical site.
The labels of I, X, Z, and Y are respectively (0,0), (1,0), (0,1), and (1,1).
Labels add when Pauli matrices are multiplied modulo scalar phases. -/
def majoranaPauliLabel (r s : ℕ) : ZMod 2 × ZMod 2 :=
  ((if r = 2 * s then 1 else 0) + (if r = 2 * s + 1 then 1 else 0),
    if 2 * s + 1 ≤ r then 1 else 0)

/-- The physical Pauli label of a Jordan–Wigner monomial, modulo a phase. -/
def jwPauliLabel (Q : Finset ℕ) (s : ℕ) : ZMod 2 × ZMod 2 :=
  (∑ r ∈ Q, (majoranaPauliLabel r s).1, ∑ r ∈ Q, (majoranaPauliLabel r s).2)

private def bit (Q : Finset ℕ) (r : ℕ) : ZMod 2 :=
  if r ∈ Q then 1 else 0

private def tailParity (Q : Finset ℕ) (r : ℕ) : ZMod 2 :=
  ∑ t ∈ Q, if r ≤ t then 1 else 0

private theorem tailParity_step (Q : Finset ℕ) (r : ℕ) :
    tailParity Q r = bit Q r + tailParity Q (r + 1) := by
  unfold tailParity
  have h : (fun t : ℕ ↦ (if r ≤ t then 1 else 0 : ZMod 2)) =
      fun t ↦ (if t = r then 1 else 0) + (if r + 1 ≤ t then 1 else 0) := by
    funext t
    by_cases hr : t = r
    · subst t
      simp
    · by_cases htr : r ≤ t
      · have hs : r + 1 ≤ t := by omega
        simp [hr, htr, hs]
      · have hs : ¬ r + 1 ≤ t := by omega
        simp [hr, htr, hs]
  rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rfl

private theorem tailParity_eq_card (Q : Finset ℕ) (r : ℕ)
    (h : ∀ t ∈ Q, r ≤ t) : tailParity Q r = (Q.card : ZMod 2) := by
  unfold tailParity
  calc
    _ = ∑ _t ∈ Q, (1 : ZMod 2) := Finset.sum_congr rfl (fun t ht ↦ ite_eq_left (h t ht))
    _ = _ := by simp

private theorem tailParity_eq_zero (Q : Finset ℕ) (r : ℕ)
    (h : ∀ t ∈ Q, t < r) : tailParity Q r = 0 := by
  unfold tailParity
  exact Finset.sum_eq_zero (fun t ht ↦ ite_eq_right (not_le.mpr (h t ht)))

private theorem tailParity_zero_index (Q : Finset ℕ) :
    tailParity Q 0 = (Q.card : ZMod 2) :=
  tailParity_eq_card Q 0 (fun t _ ↦ Nat.zero_le t)

private theorem label_eq (Q : Finset ℕ) (s : ℕ) :
    jwPauliLabel Q s = (bit Q (2 * s) + bit Q (2 * s + 1), tailParity Q (2 * s + 1)) := by
  unfold jwPauliLabel majoranaPauliLabel
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', bit, tailParity]

private theorem tailParity_site_step (Q : Finset ℕ) (s : ℕ) :
    tailParity Q (2 * s) = (jwPauliLabel Q s).1 + tailParity Q (2 * (s + 1)) := by
  rw [tailParity_step Q (2 * s), tailParity_step Q (2 * s + 1), label_eq]
  have h : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
  rw [h, add_assoc]

private theorem label_eq_left (Q : Finset ℕ) (s : ℕ) :
    (jwPauliLabel Q s).2 = tailParity Q (2 * s) + bit Q (2 * s) := by
  rw [label_eq, tailParity_step Q (2 * s)]
  simpa [add_comm] using
    (CharTwo.add_cancel_left (bit Q (2 * s)) (tailParity Q (2 * s + 1))).symm

private theorem label_eq_right (Q : Finset ℕ) (s : ℕ) :
    (jwPauliLabel Q s).2 = bit Q (2 * s + 1) + tailParity Q (2 * (s + 1)) := by
  rw [label_eq, tailParity_step Q (2 * s + 1)]
  have h : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
  rw [h]

private theorem even_cast (m : ℕ) (h : Even m) : (m : ZMod 2) = 0 := by
  rw [CharTwo.natCast_eq_ite, ite_eq_left h]

private theorem odd_cast (m : ℕ) (h : Odd m) : (m : ZMod 2) = 1 := by
  rw [CharTwo.natCast_eq_ite, ite_eq_right (Nat.not_even_iff_odd.mpr h)]

private theorem bit_eq_zero (Q : Finset ℕ) (r : ℕ) : bit Q r = 0 ↔ r ∉ Q := by
  by_cases h : r ∈ Q <;> simp [bit, h]

private theorem bit_eq_one (Q : Finset ℕ) (r : ℕ) : bit Q r = 1 ↔ r ∈ Q := by
  by_cases h : r ∈ Q <;> simp [bit, h]

private theorem bit_eq_card_iff (Q : Finset ℕ) (r : ℕ) :
    bit Q r = (Q.card : ZMod 2) ↔ (r ∈ Q ↔ Odd Q.card) := by
  rcases Nat.even_or_odd Q.card with he | ho
  · rw [even_cast _ he, bit_eq_zero]
    simp [Nat.not_odd_iff_even.mpr he]
  · rw [odd_cast _ ho, bit_eq_one]
    simp [ho]

private theorem tailParity_before_eq_card (Q : Finset ℕ) (a : ℕ)
    (h : ∀ s < a, (jwPauliLabel Q s).1 = 0) :
    ∀ s ≤ a, tailParity Q (2 * s) = (Q.card : ZMod 2) := by
  intro s hs
  induction s with
  | zero => simpa using tailParity_zero_index Q
  | succ s ih =>
    have hp := ih (by omega)
    rw [tailParity_site_step Q s, h s (by omega), zero_add] at hp
    exact hp

/-- The phase-free label is the identity at all physical spin sites outside
the half-open interval from a to b. -/
def JWSupportedOn (Q : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ s, jwPauliLabel Q s ≠ 0 → a ≤ s ∧ s < b

/-- A site containing only one of its two Majoranas is in the spin support. -/
theorem jw_site_of_single {Q : Finset ℕ} {s : ℕ}
    (h : (2 * s ∈ Q ∧ 2 * s + 1 ∉ Q) ∨ (2 * s ∉ Q ∧ 2 * s + 1 ∈ Q)) :
    jwPauliLabel Q s ≠ 0 := by
  intro hz
  have hx := congrArg Prod.fst hz
  rw [label_eq] at hx
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [bit, h₁, h₂] at hx

/-- The last occupied Majorana site is in the physical spin support. -/
theorem jw_last_site {Q : Finset ℕ} {s : ℕ}
    (hm : 2 * s ∈ Q ∨ 2 * s + 1 ∈ Q) (h : ∀ r ∈ Q, r < 2 * (s + 1)) :
    jwPauliLabel Q s ≠ 0 := by
  by_cases h₁ : 2 * s ∈ Q
  · by_cases h₂ : 2 * s + 1 ∈ Q
    · intro hz
      have hz₂ := congrArg Prod.snd hz
      rw [label_eq_right, tailParity_eq_zero _ _ h] at hz₂
      simp [bit, h₂] at hz₂
    · exact jw_site_of_single (Or.inl ⟨h₁, h₂⟩)
  · exact jw_site_of_single (Or.inr ⟨h₁, hm.resolve_left h₁⟩)

/-- In even degree, the first occupied Majorana site is in the spin support. -/
theorem jw_first_site_even {Q : Finset ℕ} {s : ℕ} (he : Even Q.card)
    (hm : 2 * s ∈ Q ∨ 2 * s + 1 ∈ Q) (h : ∀ r ∈ Q, 2 * s ≤ r) :
    jwPauliLabel Q s ≠ 0 := by
  by_cases h₁ : 2 * s ∈ Q
  · intro hz
    have hz₂ := congrArg Prod.snd hz
    rw [label_eq_left, tailParity_eq_card _ _ h, even_cast _ he] at hz₂
    simp [bit, h₁] at hz₂
  · exact jw_site_of_single (Or.inr ⟨h₁, hm.resolve_left h₁⟩)

private theorem jw_last_index_site {Q : Finset ℕ} (h : Q.Nonempty) :
    jwPauliLabel Q (Q.max' h / 2) ≠ 0 := by
  apply jw_last_site
  · have hm := Q.max'_mem h
    have hs : Q.max' h = 2 * (Q.max' h / 2) ∨ Q.max' h = 2 * (Q.max' h / 2) + 1 := by
      omega
    rcases hs with hd | hd
    · exact Or.inl (Eq.mp (congrArg (fun r ↦ r ∈ Q) hd) hm)
    · exact Or.inr (Eq.mp (congrArg (fun r ↦ r ∈ Q) hd) hm)
  · intro r hr
    have hle : r ≤ Q.max' h := Q.le_max' r hr
    omega

/-- A monomial has physical spin support in the interval from a to b exactly
when it uses no Majorana at or above 2b and has the full lower prefix in odd
degree, or the empty lower prefix in even degree. -/
theorem jw_supportedOn_iff (Q : Finset ℕ) {a b : ℕ} :
    JWSupportedOn Q a b ↔
      ((∀ r ∈ Q, r < 2 * b) ∧ ∀ r < 2 * a, r ∈ Q ↔ Odd Q.card) := by
  constructor
  · intro hs
    have hz (s : ℕ) (h : s < a) : jwPauliLabel Q s = 0 := by
      by_contra hn
      exact (Nat.not_le_of_gt h) (hs s hn).1
    refine ⟨?_, ?_⟩
    · intro r hr
      have hne : Q.Nonempty := ⟨r, hr⟩
      have hb := (hs _ (jw_last_index_site hne)).2
      have hrle : r ≤ Q.max' hne := Q.le_max' r hr
      omega
    · intro r hr
      let s := r / 2
      have hsa : s < a := by dsimp [s]; omega
      have ht := tailParity_before_eq_card Q a (fun t ht ↦ by rw [hz t ht]; rfl)
        s hsa.le
      have hx := congrArg Prod.fst (hz s hsa)
      rw [label_eq] at hx
      have hx₀ : bit Q (2 * s) + bit Q (2 * s + 1) = 0 := hx
      have heq := CharTwo.add_eq_zero.mp hx₀
      have hzt := congrArg Prod.snd (hz s hsa)
      rw [label_eq_left, ht] at hzt
      have hb : (Q.card : ZMod 2) + bit Q (2 * s) = 0 := hzt
      have heq' := (CharTwo.add_eq_zero.mp hb).symm
      apply (bit_eq_card_iff Q r).mp
      have hpar : r = 2 * s ∨ r = 2 * s + 1 := by dsimp [s]; omega
      rcases hpar with hd | hd
      · rw [hd, heq']
      · rw [hd, ← heq, heq']
  · rintro ⟨hb, hp⟩ s hs
    have bits (t : ℕ) (ht : t < a) :
        bit Q (2 * t) = (Q.card : ZMod 2) ∧ bit Q (2 * t + 1) = (Q.card : ZMod 2) :=
      ⟨(bit_eq_card_iff Q _).mpr (hp _ (by omega)),
        (bit_eq_card_iff Q _).mpr (hp _ (by omega))⟩
    have hx (t : ℕ) (ht : t < a) : (jwPauliLabel Q t).1 = 0 := by
      rw [label_eq]
      change bit Q (2 * t) + bit Q (2 * t + 1) = 0
      rw [(bits t ht).1, (bits t ht).2, CharTwo.add_self_eq_zero]
    constructor
    · by_contra! hsa
      apply hs
      apply Prod.ext
      · exact hx s hsa
      · rw [label_eq_left, tailParity_before_eq_card Q a hx s hsa.le,
          (bits s hsa).1, CharTwo.add_self_eq_zero]
        rfl
    · by_contra! hsb
      apply hs
      have h₁ : 2 * s ∉ Q := fun h ↦ by have := hb _ h; omega
      have h₂ : 2 * s + 1 ∉ Q := fun h ↦ by have := hb _ h; omega
      rw [label_eq, tailParity_eq_zero _ _ (fun t ht ↦ by have := hb _ ht; omega)]
      simp [bit, h₁, h₂]

/-- A monomial fits a width bound when its physical spin support lies in some
interval of that width. -/
def JWFitsWidth (Q : Finset ℕ) (k : ℕ) : Prop :=
  ∃ a, JWSupportedOn Q a (a + k)

theorem jw_forbidden_of_two_sites {Q : Finset ℕ} {s t k : ℕ}
    (hs : jwPauliLabel Q s ≠ 0) (ht : jwPauliLabel Q t ≠ 0) (hst : s + k ≤ t) :
    ¬ JWFitsWidth Q k := by
  rintro ⟨a, ha⟩
  have hlo := (ha s hs).1
  have hhi := (ha t ht).2
  omega

/-- Support condition behind the ordered forbidden tuples in (A.5).
Both site indices are physical, and the first can be anywhere in the chain. -/
theorem jw_even_window_forbidden {Q : Finset ℕ} {s k : ℕ} (he : Even Q.card)
    (hleft : 2 * s ∈ Q ∨ 2 * s + 1 ∈ Q) (hmin : ∀ r ∈ Q, 2 * s ≤ r)
    {r : ℕ} (hr : r ∈ Q) (hrdist : 2 * (s + k) ≤ r) :
    ¬ JWFitsWidth Q k := by
  have hne : Q.Nonempty := ⟨r, hr⟩
  have hmax : r ≤ Q.max' hne := Q.le_max' r hr
  exact jw_forbidden_of_two_sites (jw_first_site_even he hleft hmin)
    (jw_last_index_site hne) (by omega)

/-- Every odd output confined in Majorana coordinates to sites at or above
k carries a physical Jordan–Wigner string from site zero. -/
theorem jw_odd_left_boundary_forbidden {Q : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (ho : Odd Q.card) (h : ∀ r ∈ Q, 2 * k ≤ r) :
    ¬ JWFitsWidth Q k := by
  have hne : Q.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at ho
    simp at ho
  have hs : jwPauliLabel Q 0 ≠ 0 := by
    intro hz
    have e := congrArg Prod.snd hz
    rw [label_eq, tailParity_eq_card _ _ (fun r hr ↦ by have := h r hr; omega),
      odd_cast _ ho] at e
    simp at e
  apply jw_forbidden_of_two_sites hs (jw_last_index_site hne)
  have hlo := h _ (Q.max'_mem hne)
  omega

/-- The forced output index set in (A.6), with zero-based indexing. -/
def jwPrefixSwap (a k : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (Finset.range (2 * a - 1) ∪ U) ∪ {2 * (a + k)}

/-- The forced swap places spin support at the two neighbors, regardless of
the sites occupied by U inside the input interval. -/
theorem jw_prefixSwap_supports_neighbors {U : Finset ℕ} {a k : ℕ} (ha : 0 < a)
    (hU : ∀ r ∈ U, 2 * a ≤ r ∧ r < 2 * (a + k)) :
    jwPauliLabel (jwPrefixSwap a k U) (a - 1) ≠ 0 ∧
      jwPauliLabel (jwPrefixSwap a k U) (a + k) ≠ 0 := by
  constructor
  · apply jw_site_of_single
    left
    refine ⟨?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    · simp only [jwPrefixSwap, Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
      rintro ((hr | hu) | he)
      · omega
      · have := (hU _ hu).1
        omega
      · omega
  · apply jw_site_of_single
    left
    refine ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
    simp only [jwPrefixSwap, Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
    rintro ((hr | hu) | he)
    · omega
    · have := (hU _ hu).2
      omega
    · omega

/-- The odd-interior prefix-swap output in (A.6) is forbidden. -/
theorem jw_prefixSwap_forbidden {U : Finset ℕ} {a k : ℕ} (ha : 0 < a)
    (hU : ∀ r ∈ U, 2 * a ≤ r ∧ r < 2 * (a + k)) :
    ¬ JWFitsWidth (jwPrefixSwap a k U) k := by
  obtain ⟨hl, hr⟩ := jw_prefixSwap_supports_neighbors ha hU
  exact jw_forbidden_of_two_sites hl hr (by omega)

/-- The spin Pauli labels determine the occupied Majorana indices on a finite chain. -/
theorem jw_labels_injective_on_lt {n : ℕ} (Q R : Finset ℕ)
    (hQ : ∀ r ∈ Q, r < 2 * n) (hR : ∀ r ∈ R, r < 2 * n)
    (hlabels : ∀ s < n, jwPauliLabel Q s = jwPauliLabel R s) :
    Q = R := by
  have tailEq (d : ℕ) : ∀ s, s + d = n → tailParity Q (2 * s) = tailParity R (2 * s) := by
    induction d with
    | zero =>
      intro s h
      have hs : s = n := by omega
      rw [hs, tailParity_eq_zero _ _ hQ, tailParity_eq_zero _ _ hR]
    | succ d ih =>
      intro s h
      rw [tailParity_site_step Q, tailParity_site_step R, hlabels s (by omega),
        ih (s + 1) (by omega)]
  have bits (s : ℕ) (hs : s < n) :
      bit Q (2 * s) = bit R (2 * s) ∧ bit Q (2 * s + 1) = bit R (2 * s + 1) := by
    have hfirst := congrArg Prod.snd (hlabels s hs)
    simp only [label_eq_left, tailEq (n - s) s (by omega)] at hfirst
    have hb : bit Q (2 * s) = bit R (2 * s) := add_left_cancel hfirst
    have hsecond := congrArg Prod.fst (hlabels s hs)
    simp only [label_eq, hb] at hsecond
    exact ⟨hb, add_left_cancel hsecond⟩
  ext r
  by_cases hr : r < 2 * n
  · have hsr : r / 2 < n := by omega
    have hp : r = 2 * (r / 2) ∨ r = 2 * (r / 2) + 1 := by omega
    have hb : bit Q r = bit R r := by
      obtain h | h := hp
      · exact Eq.mp (congrArg (fun t ↦ bit Q t = bit R t) h.symm) (bits _ hsr).1
      · exact Eq.mp (congrArg (fun t ↦ bit Q t = bit R t) h.symm) (bits _ hsr).2
    rw [← bit_eq_one, ← bit_eq_one, hb]
  · exact iff_of_false (fun h ↦ hr (hQ _ h)) (fun h ↦ hr (hR _ h))

end C113

end
