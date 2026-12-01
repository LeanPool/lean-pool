/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-!
# Short factors and constant runs in periodic contexts

Literal occurrence lemmas used in the rank-one gluing argument.
-/

@[expose] public section

namespace ART

/-- After deleting the first letter of an ambient word containing three
copies of a nonempty block, its last two copies still occur literally. -/
theorem infix_double_of_infix_triple_cons {α : Type*} (a E : List α) (c : α)
    (ha : a ≠ []) (h : a ++ a ++ a <:+: c :: E) : a ++ a <:+: E := by
  obtain ⟨L, R, hword⟩ := h
  have hprefix : L ++ a ≠ [] := by
    intro hnil
    exact ha (List.append_eq_nil_iff.mp hnil).2
  cases hp : L ++ a with
  | nil => exact False.elim (hprefix hp)
  | cons d P =>
    have heq : (d :: P) ++ (a ++ a) ++ R = c :: E := by
      simpa only [← hp, List.append_assoc] using hword
    have htail := congrArg List.tail heq
    exact ⟨P, R, by simpa only [List.cons_append, List.tail_cons] using htail⟩

/-- A factor no longer than its period fits into two copies, including its
starting phase. -/
theorem infix_double_of_short_periodic_factor {α : Type*} (a u : List α) (N : ℕ)
    (hu : u <:+: (List.replicate N a).flatten) (hlen : u.length ≤ a.length) :
    u <:+: a ++ a := by
  obtain ⟨P, Q, ha, hp⟩ := exists_cyclic_cut_of_replicate_infix a u N hu
  have hcut : Q ++ P <+: (List.replicate (N + 1) (Q ++ P)).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix (Q ++ P) (show 1 ≤ N + 1 by omega)
  have hup : u <+: Q ++ P := List.prefix_of_prefix_length_le hp hcut (by
    simpa only [ha, List.length_append, Nat.add_comm] using hlen)
  exact hup.isInfix.trans ⟨P, Q, by simp only [ha, List.append_assoc]⟩

/-- If a factor avoids every cyclic cut of the period, it lies at one fixed
end or inside two adjacent copies. No run can join the two fixed ends across
an entire period. -/
theorem infix_context_or_double_of_avoids_period {α : Type*}
    (L a R u : List α) (N : ℕ) (hN : 0 < N)
    (hu : u <:+: L ++ (List.replicate N a).flatten ++ R)
    (havoid : ∀ P Q : List α, a = P ++ Q → ¬Q ++ P <:+: u) :
    u <:+: L ++ a ∨ u <:+: a ++ R ∨ u <:+: a ++ a := by
  have hnaper : ¬a <:+: u := by
    simpa only [List.nil_append, List.append_nil] using havoid [] a rfl
  have hfirst : a <+: (List.replicate N a).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix a (show 1 ≤ N by omega)
  have hlast : a <:+ L ++ (List.replicate N a).flatten := by
    rw [show N = (N - 1) + 1 by omega, List.replicate_succ', List.flatten_append,
      List.flatten_singleton]
    simpa only [List.append_assoc] using
      (List.suffix_append (L ++ (List.replicate (N - 1) a).flatten) a)
  rcases List.infix_append_iff.mp hu with hleft | hright | hcross
  · rcases List.infix_append_iff.mp hleft with hL | hperiod | hcross
    · exact Or.inl (hL.trans List.infix_append_left)
    · have hshort : u.length < a.length := by
        by_contra hlen
        obtain ⟨P, Q, ha, hprefix⟩ :=
          exists_cyclic_cut_prefix_of_long_factor a u N hperiod (by omega)
        exact havoid P Q ha hprefix.isInfix
      exact Or.inr (Or.inr (infix_double_of_short_periodic_factor a u N hperiod hshort.le))
    · obtain ⟨u₁, u₂, hsplit, hu₁, hu₂⟩ := hcross
      have hshort : u₂.length < a.length := by
        by_contra hlen
        have hap : a <+: u₂ := List.prefix_of_prefix_length_le hfirst hu₂ (by omega)
        apply hnaper
        rw [hsplit]
        exact hap.isInfix.trans List.infix_append_right
      have hu₂a : u₂ <+: a := List.prefix_of_prefix_length_le hu₂ hfirst hshort.le
      obtain ⟨P, hP⟩ := hu₁
      obtain ⟨Q, hQ⟩ := hu₂a
      exact Or.inl ⟨P, Q, by simp only [hsplit, ← hP, ← hQ, List.append_assoc]⟩
  · exact Or.inr (Or.inl (hright.trans List.infix_append_right))
  · obtain ⟨u₁, u₂, hsplit, hu₁, hu₂⟩ := hcross
    have hshort : u₁.length < a.length := by
      by_contra hlen
      have has : a <:+ u₁ := List.suffix_of_suffix_length_le hlast hu₁ (by omega)
      apply hnaper
      rw [hsplit]
      exact has.isInfix.trans List.infix_append_left
    have hu₁a : u₁ <:+ a := List.suffix_of_suffix_length_le hu₁ hlast hshort.le
    obtain ⟨P, hP⟩ := hu₁a
    obtain ⟨Q, hQ⟩ := hu₂
    exact Or.inr (Or.inl ⟨P, Q, by simp only [hsplit, ← hP, ← hQ, List.append_assoc]⟩)

/-- A constant run contains no cyclic cut of a nonconstant period. -/
theorem cyclic_cut_not_infix_replicate_of_not_constant {α : Type*}
    (a : List α) (c : α) (k : ℕ) (hnon : ¬∀ x ∈ a, x = c)
    (P Q : List α) (ha : a = P ++ Q) : ¬Q ++ P <:+: List.replicate k c := by
  intro hsub
  apply hnon
  intro x hx
  have hxcut : x ∈ Q ++ P := by
    simpa only [ha, List.mem_append, or_comm] using hx
  exact List.eq_of_mem_replicate (hsub.subset hxcut)

/-- Bounded constant runs glue across arbitrarily many copies of a nonconstant
period. It suffices to check the two fixed ends and one repeated seam. -/
theorem bounded_runs_periodic_context {α : Type*} (L a R : List α) (B N : ℕ)
    (hN : 0 < N) (hnon : ∀ c, ¬∀ x ∈ a, x = c)
    (hleft : ∀ c k, List.replicate k c <:+: L ++ a → k ≤ B)
    (hperiod : ∀ c k, List.replicate k c <:+: a ++ a → k ≤ B)
    (hright : ∀ c k, List.replicate k c <:+: a ++ R → k ≤ B)
    (c : α) (k : ℕ) (hsub : List.replicate k c <:+:
      L ++ (List.replicate N a).flatten ++ R) : k ≤ B := by
  rcases infix_context_or_double_of_avoids_period L a R (List.replicate k c) N hN hsub
    (cyclic_cut_not_infix_replicate_of_not_constant a c k (hnon c)) with
      hL | hR | hmiddle
  · exact hleft c k hL
  · exact hright c k hR
  · exact hperiod c k hmiddle

end ART
