/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Interior
public import LeanPool.SetsOfUniqueness.Splitting

/-!
# The Union theorem (PROOF.md, 9)

The union of countably many Borel sets of uniqueness is a set of uniqueness; this is the statement
of `UnionChallenge.lean`. One further set of uniqueness may be arbitrary. If a nonzero series
converges to `0` outside the union, a closed subset of the union carries a nonzero pseudofunction
(8.4), and by the splitting theorem (9.4), used once for each Borel set, so does a closed subset of
the arbitrary set.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- Countably many Borel sets `E n`, no closed subset of which carries a nonzero pseudofunction, are
avoided at once: every `S` supported in a closed set `P` is a limit of pseudofunctions supported in
closed subsets of `P \ ⋃ n, E n`. -/
theorem dense_split_iUnion (E : ℕ → Set 𝕋) (hE : ∀ n, MeasurableSet[borel 𝕋] (E n))
    (hU : ∀ (n : ℕ) (T : PF) (F : Set 𝕋), IsClosed F → F ⊆ E n → SuppIn T F → T = 0)
    (P : Set 𝕋) (hP : IsClosed P) (S : PF) (hS : SuppIn S P) (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : PF) (F : Set 𝕋), IsClosed F ∧ F ⊆ P \ ⋃ n, E n ∧ SuppIn T F ∧ ‖T - S‖ ≤ ε := by
  -- the states: a pseudofunction with a closed set that carries it
  let X := {q : PF × Set 𝕋 // IsClosed q.2 ∧ SuppIn q.1 q.2}
  have hstep : ∀ (n : ℕ) (q : X), ∃ r : X, r.val.2 ⊆ q.val.2 \ E n ∧
      ‖r.val.1 - q.val.1‖ ≤ ε / 2 * (1 / 2) ^ n := by
    intro n q
    obtain ⟨T, F, hF, hFs, hT,
        hTS⟩ := dense_split q.val.2 (E n) q.property.1 (hE n) (hU n) q.val.1 q.property.2
      (ε / 2 * (1 / 2) ^ n) (by positivity)
    exact ⟨⟨(T, F), hF, hT⟩, hFs, hTS⟩
  choose f hf1 hf2 using hstep
  let q : ℕ → X := fun n => Nat.rec ⟨(S, P), hP, hS⟩ (fun n q => f n q) n
  have hq : ∀ n, q (n + 1) = f n (q n) := fun n => rfl
  have hdist : ∀ n, dist (q n).val.1 (q (n + 1)).val.1 ≤ ε / 2 * (1 / 2) ^ n := fun n => by
    rw [dist_comm, dist_eq_norm, hq]; exact hf2 n (q n)
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (ε / 2) (by norm_num) hdist)
  have hanti : Antitone fun n => (q n).val.2 := antitone_nat_of_succ_le fun n => by
    rw [hq]; exact fun x hx => (hf1 n (q n) hx).1
  refine ⟨T, ⋂ n, (q n).val.2, isClosed_iInter fun n => (q n).property.1, fun x hx => ⟨?_, ?_⟩,
    suppIn_iInter_of_tendsto (fun n => (q n).val.1) T _ (fun n => (q n).property.1) hanti
      (fun n => (q n).property.2) hT, ?_⟩
  · exact mem_iInter.mp hx 0
  · rintro hxE
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxE
    have := mem_iInter.mp hx (n + 1)
    rw [hq] at this
    exact (hf1 n (q n) this).2 hn
  · have := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (ε / 2) (by norm_num) hdist hT
    rw [dist_comm, dist_eq_norm] at this
    calc ‖T - S‖ ≤ ε / 2 / (1 - 1 / 2) := this
      _ = ε := by ring

/-- The Union theorem in its strong form: the union of countably many Borel sets of uniqueness and
one arbitrary set of uniqueness is a set of uniqueness. -/
theorem isSetOfUniqueness_union_iUnion_of_borel (E' : Set 𝕋) (hE' : IsSetOfUniqueness E')
    (E : ℕ → Set 𝕋) (hB : ∀ n, MeasurableSet[borel 𝕋] (E n))
    (hU : ∀ n, IsSetOfUniqueness (E n)) : IsSetOfUniqueness (E' ∪ ⋃ n, E n) := by
  intro c h
  by_contra hc
  obtain ⟨R, P, hR0, hP, hPE, hR⟩ := exists_suppIn_of_tendsto c hc _ h
  obtain ⟨T, F, hF, hFs, hT, hTR⟩ := dense_split_iUnion E hB
    (fun n T F hF hFE hT => eq_zero_of_suppIn T F hF ((hU n).mono hFE) hT) P hP R hR
    (‖R‖ / 2) (by positivity)
  have hT0 : T = 0 := eq_zero_of_suppIn T F hF
    (hE'.mono fun x hx => (hPE (hFs hx).1).resolve_right (hFs hx).2) hT
  rw [hT0, zero_sub, norm_neg] at hTR
  linarith [norm_pos_iff.mpr hR0]

/-- The Union theorem: a union of countably many Borel sets of uniqueness is a set of uniqueness. -/
theorem isSetOfUniqueness_iUnion_of_borel (E : ℕ → Set 𝕋)
    (hB : ∀ n, MeasurableSet[borel 𝕋] (E n)) (hU : ∀ n, IsSetOfUniqueness (E n)) :
    IsSetOfUniqueness (⋃ n, E n) :=
  (isSetOfUniqueness_union_iUnion_of_borel (E 0) (hU 0) E hB hU).mono subset_union_right

end Uniq
