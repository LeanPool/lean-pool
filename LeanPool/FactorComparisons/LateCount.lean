/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.LateWitness

/-!
# Counting late residuals

Two empty-word outcomes per tail class, with the unique coprime exception.
-/

@[expose] public section

namespace MarkerWindows

variable {p k R n : ℕ}

/-- Tail labels and empty-suffix answers, removing the coprime exception. -/
def labels (p k : ℕ) (i : Fin n) : Finset (Fin n × Bool) :=
  if p.Coprime k then Finset.univ.erase (i, false) else Finset.univ

theorem labels_card (p k : ℕ) (i : Fin n) :
    Nat.card ↥(labels p k i) = 2 * n - (if p.Coprime k then 1 else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, labels]
  split
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Nat.mul_comm]
  simp [Nat.mul_comm]

theorem has_label (p k : ℕ) (i j : Fin n) (b : Bool) :
    (j, b) ∈ labels p k i ↔ (p.Coprime k → j = i → b = true) := by
  rw [labels]
  split
  · rename_i h
    rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _), imp_iff_right h]
    cases b <;> simp
  · rename_i h
    exact iff_of_true (Finset.mem_univ _) (fun f => (h f).elim)

theorem tail_counts (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R) :
    Counts (tailH p k) (total p k (va p) k R) :=
  history_count (by omega) hk (aNest (by omega) hk) R (by omega)
    (aTop (by omega) (big.trans (Nat.le_mul_of_pos_left _ (by omega))))

/-- Number predicted for the union of all late residuals. -/
def lateNumber (p k R : ℕ) := 2 * total p k (va p) k R - (if p.Coprime k then 1 else 0)

theorem late_size (hp : 3 ≤ p) (hk : 2 ≤ k) (big : p ≤ k ^ R) :
    Nat.card (Set.range (later p k)) = lateNumber p k R := by
  classical
  have pp : 0 < p := by omega
  obtain ⟨f, s, e⟩ := (tail_counts hp hk big).tag
  let tag (u : Late p k) : ↥(labels p k (f 0)) :=
    ⟨(f (delta p u.1 u.2.1), decide (starts p u.1 u.2.1 u.2.2.val)), by
      rw [has_label]
      intro cp h
      apply decide_eq_true
      exact (starts_iff _ _ _ _).mpr (Or.inl (tailZero pp hk cp big _ _ ((e _ _).mp h)))⟩
  have ker (u v : Late p k) : tag u = tag v ↔ later p k u = later p k v := by
    rw [later, later, late_split hp hk _ _ _ _ u.2.2.property v.2.2.property]
    simp only [tag, Subtype.mk.injEq, Prod.mk.injEq, e, decide_eq_decide, and_comm]
  have onto : Function.Surjective tag := by
    rintro ⟨⟨i, l⟩, m⟩
    rw [has_label] at m
    obtain ⟨x, rfl⟩ := s i
    let j := x % modn p k
    have jx : j ≡ x [MOD modn p k] := Nat.mod_mod _ _
    have lt : j < modn p k := Nat.mod_lt _ (mp pp _)
    obtain ⟨a, b, r, z⟩ : ∃ a b, (starts p a b (cutoff p k) ↔ l = true) ∧
        delta p a b ≡ j [MOD modn p k] := by
      cases l with
      | true =>
        obtain ⟨a, b, h, g⟩ := accepts_cut hp hk j lt
        exact ⟨a, b, iff_of_true h rfl, g⟩
      | false =>
        have nz (cp : p.Coprime k) (q : j = 0) : False := by
          have q' : x ≡ 0 [MOD modn p k] := q
          exact Bool.false_ne_true (m cp ((e x 0).mpr (respects pp q')))
        obtain ⟨a, b, h, g⟩ := rejects_cut hp j lt nz
        exact ⟨a, b, iff_of_false h Bool.false_ne_true, g⟩
    refine ⟨(a, b, ⟨cutoff p k, cut_large hp hk⟩), Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (e _ x).mpr (respects pp (z.trans jx))
    change decide (starts p a b (cutoff p k)) = l
    cases l
    · exact decide_eq_false (fun h => Bool.false_ne_true (r.mp h))
    exact decide_eq_true (r.mpr rfl)
  rw [rank_range _ _ onto ker, labels_card, lateNumber]

end MarkerWindows
