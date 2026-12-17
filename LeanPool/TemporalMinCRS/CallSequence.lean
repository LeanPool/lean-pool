/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.TemporalMinCRS.Basic

/-! # Knowledge propagation along ordered lists of calls -/

@[expose] public section

namespace TemporalMinCRS

/-- A call list on `Fin n` is valid when none of its unordered pairs is a loop. -/
def ValidCalls {n : ℕ} (L : List (Sym2 (Fin n))) : Prop :=
  ∀ p ∈ L, ¬ p.IsDiag

/-- Single phone-call update on a knowledge map `K : Fin n → Finset (Fin n)`. -/
def callStep {n : ℕ} (p : Sym2 (Fin n)) (K : Fin n → Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  if v ∈ p then (Finset.univ.filter (· ∈ p)).biUnion K else K v

/-- Knowledge state after executing the ordered call list `L`, starting from `v ↦ {v}`. -/
def foldCalls {n : ℕ} (L : List (Sym2 (Fin n))) : Fin n → Finset (Fin n) :=
  L.foldl (fun K p => callStep p K) (fun v => {v})

theorem validCalls_nil {n : ℕ} : ValidCalls ([] : List (Sym2 (Fin n))) := by
  intro _ h
  cases h

theorem validCalls_append {n : ℕ} {L₁ L₂ : List (Sym2 (Fin n))} :
    ValidCalls (L₁ ++ L₂) ↔ ValidCalls L₁ ∧ ValidCalls L₂ := by
  simp only [ValidCalls, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun ⟨h₁, h₂⟩ p hp => hp.elim (h₁ p) (h₂ p)⟩

theorem validCalls_take {n : ℕ} {L : List (Sym2 (Fin n))} (hL : ValidCalls L) (r : ℕ) :
    ValidCalls (L.take r) :=
  fun p hp => hL p (List.mem_of_mem_take hp)

theorem callStep_mk {n : ℕ} (a b : Fin n) (K : Fin n → Finset (Fin n)) (v : Fin n) :
    callStep s(a, b) K v = if v = a ∨ v = b then K a ∪ K b else K v := by
  unfold callStep
  simp only [Sym2.mem_iff]
  split_ifs with hv
  · ext u
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨x, rfl | rfl, hu⟩
      · exact Or.inl hu
      · exact Or.inr hu
    · rintro (hu | hu)
      · exact ⟨a, Or.inl rfl, hu⟩
      · exact ⟨b, Or.inr rfl, hu⟩
  · rfl

theorem callStep_of_not_mem {n : ℕ} (p : Sym2 (Fin n)) (K : Fin n → Finset (Fin n))
    {v : Fin n} (hv : v ∉ p) : callStep p K v = K v := by
  simp [callStep, hv]

theorem mem_callStep_iff {n : ℕ} (p : Sym2 (Fin n)) (K : Fin n → Finset (Fin n))
    (u v : Fin n) :
    u ∈ callStep p K v ↔ (v ∈ p ∧ ∃ x ∈ p, u ∈ K x) ∨ (v ∉ p ∧ u ∈ K v) := by
  unfold callStep
  split_ifs with hv
  · simp [hv]
  · simp [hv]

theorem subset_callStep_self {n : ℕ} (p : Sym2 (Fin n)) (K : Fin n → Finset (Fin n))
    (v : Fin n) : K v ⊆ callStep p K v := by
  unfold callStep
  split_ifs with hv
  · intro u hu
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, hu⟩
  · exact fun _ hu => hu

theorem callStep_mono {n : ℕ} (p : Sym2 (Fin n)) {K₁ K₂ : Fin n → Finset (Fin n)}
    (h : ∀ u, K₁ u ⊆ K₂ u) (v : Fin n) : callStep p K₁ v ⊆ callStep p K₂ v := by
  unfold callStep
  split_ifs with hv
  · intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨x, hx, hux⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, h x hux⟩
  · exact h v

@[simp]
theorem foldCalls_nil {n : ℕ} (v : Fin n) :
    foldCalls ([] : List (Sym2 (Fin n))) v = {v} := rfl

@[simp]
theorem foldCalls_snoc {n : ℕ} (L : List (Sym2 (Fin n))) (p : Sym2 (Fin n)) :
    foldCalls (L ++ [p]) = callStep p (foldCalls L) := by
  simp [foldCalls]

theorem foldl_callStep_mono {n : ℕ} (L : List (Sym2 (Fin n)))
    {K₁ K₂ : Fin n → Finset (Fin n)} (h : ∀ u, K₁ u ⊆ K₂ u) :
    ∀ v, L.foldl (fun K p => callStep p K) K₁ v ⊆
         L.foldl (fun K p => callStep p K) K₂ v := by
  induction L generalizing K₁ K₂ with
  | nil => exact h
  | cons p tl ih => exact ih (fun u => callStep_mono p h u)

theorem subset_foldl_callStep {n : ℕ} (L : List (Sym2 (Fin n)))
    (K : Fin n → Finset (Fin n)) (v : Fin n) :
    K v ⊆ L.foldl (fun acc p => callStep p acc) K v := by
  induction L generalizing K with
  | nil => exact fun _ hu => hu
  | cons p tl ih =>
    exact fun u hu => ih (callStep p K) (subset_callStep_self p K v hu)

theorem foldCalls_prefix_mono {n : ℕ} (L₁ L₂ : List (Sym2 (Fin n))) (v : Fin n) :
    foldCalls L₁ v ⊆ foldCalls (L₁ ++ L₂) v := by
  unfold foldCalls
  rw [List.foldl_append]
  exact subset_foldl_callStep L₂ _ v

theorem foldCalls_take_mono {n : ℕ} (L : List (Sym2 (Fin n))) {i j : ℕ} (hij : i ≤ j)
    (v : Fin n) : foldCalls (L.take i) v ⊆ foldCalls (L.take j) v := by
  have htake : L.take j = L.take i ++ (L.drop i).take (j - i) := by
    rw [← List.take_add, Nat.add_sub_of_le hij]
  rw [htake]
  exact foldCalls_prefix_mono _ _ v

theorem self_mem_foldCalls {n : ℕ} (L : List (Sym2 (Fin n))) (v : Fin n) :
    v ∈ foldCalls L v := by
  have h := foldCalls_prefix_mono ([] : List (Sym2 (Fin n))) L v
  rw [List.nil_append] at h
  exact h (Finset.mem_singleton_self v)

end TemporalMinCRS

end
