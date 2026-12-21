/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TicketProfilePattern

/-! # Ticket All Patterns -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {T L F V : Type*} [Fintype T] [DecidableEq T] [DecidableEq L] [Field F]
  [AddCommGroup V] [Module F V]

/-- The exact chronological dependence mask, read from left to right. -/
def dependenceMask (dep : List T → T → Bool) (pre : List T) : List T → List Bool
  | [] => []
  | t :: tail => dep pre t :: dependenceMask dep (pre ++ [t]) tail

omit [Fintype T] [DecidableEq T] in
theorem dependenceMask_length (dep : List T → T → Bool) (pre q : List T) :
    (dependenceMask dep pre q).length = q.length := by
  induction q generalizing pre with
  | nil => rfl
  | cons t tail ih => simp [dependenceMask, ih]

theorem mem_dependentSuffixes_iff_mask (dep : List T → T → Bool) (pre q : List T)
    (bits : List Bool) :
    q ∈ dependentSuffixes dep pre bits ↔ dependenceMask dep pre q = bits := by
  induction bits generalizing pre q with
  | nil => cases q <;> simp [mem_dependentSuffixes_nil, dependenceMask]
  | cons b bs ih => cases q <;> simp [mem_dependentSuffixes_cons, dependenceMask, ih]

/-- List masks of prescribed length, as a finite image without duplicates. -/
def lengthMasks (k : ℕ) : Finset (List Bool) :=
  (univ : Finset (Fin k → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩

theorem mem_lengthMasks (k : ℕ) (bits : List Bool) : bits ∈ lengthMasks k ↔ bits.length = k :=
  by
  simp only [lengthMasks, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · intro h
    subst k
    exact ⟨bits.get, List.ofFn_get bits⟩

@[simp]
theorem lengthMasks_card (k : ℕ) : (lengthMasks k).card = 2 ^ k := by simp [lengthMasks]

/-- Set of all actual ordered tickets solving their scalar-weighted low sum. -/
def ticketEquation (v : T → V) (s : T → F) (h : V) (k : ℕ) : Finset (Fin k → T) := by
  classical exact univ.filter (fun x => (∑ i, s (x i) • v (x i)) = h)

theorem ticketMaskSolutions_combined (p : T → L) (v₀ : L → V) (s : T → F) (h : V)
    (bits : List Bool) (hs : ∀ q : L, Set.InjOn s (↑(profileTicketFiber p q))) (E : ℝ)
    (hE : 0 ≤ E)
    (hAtom :
      ∀ q : L,
        (profileTicketFiber p q).Nonempty → (1 : ℝ) / ((profileTicketFiber p q).card : ℝ) ≤ E)
    (hcap :
      ∀ pre,
        pre.length < bits.length →
          ((univ.filter (fun t => dependentTicket (F := F) (v₀ ∘ p) h pre t = true)).card :
              ℝ) ≤
            E * (Fintype.card T : ℝ)) :
    ((ticketMaskSolutions (v₀ ∘ p) s h bits).card : ℝ) ≤
      (Fintype.card T : ℝ) ^ bits.length * E ^ (bits.length + if h = 0 then 0 else 1) :=
  by
  let r := bits.length + (if h = 0 then 0 else 1) - bits.count true
  have h0 : bits.count true ≤ bits.length := List.count_le_length
  have hR : r + bits.count true = bits.length + (if h = 0 then 0 else 1) :=
    by
    dsimp [r]
    omega
  have h1 := ticketMaskHigh_count p v₀ s h bits hs E hE hAtom r hR
  have h2 := ticketMaskWords_card_le (F := F) (v₀ ∘ p) h bits E hE hcap
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (pow_nonneg hE _)).trans_eq ?_)
  rw [← hR, pow_add]
  ring

theorem ticketEquation_mask_slice (v : T → V) (s : T → F) (h : V) (bits : List Bool) :
    (ticketEquation v s h bits.length).filter
        (fun x => dependenceMask (dependentTicket (F := F) v h) [] (List.ofFn x) = bits) =
      ticketMaskSolutions v s h bits :=
  by
  classical
  ext x
  simp only [ticketEquation, ticketMaskSolutions, ticketMaskWords, mem_filter, mem_univ,
    true_and, mem_dependentSuffixes_iff_mask, and_comm]

omit [DecidableEq T] in
/-- The full two-scale ordered-ticket inequality, including the nonzero-marker bonus.
The low cap is only needed on prefixes shorter than the original list of k tickets. -/
theorem ticketEquation_two_scale (p : T → L) (v₀ : L → V) (s : T → F) (h : V) (k : ℕ)
    (hs : ∀ q : L, Set.InjOn s (↑(profileTicketFiber p q))) (E : ℝ) (hE : 0 ≤ E)
    (hAtom :
      ∀ q : L,
        (profileTicketFiber p q).Nonempty → (1 : ℝ) / ((profileTicketFiber p q).card : ℝ) ≤ E)
    (hcap :
      ∀ pre,
        pre.length < k →
          ((univ.filter (fun t => dependentTicket (F := F) (v₀ ∘ p) h pre t = true)).card :
              ℝ) ≤
            E * (Fintype.card T : ℝ)) :
    ((ticketEquation (v₀ ∘ p) s h k).card : ℝ) ≤
      (2 : ℝ) ^ k * (Fintype.card T : ℝ) ^ k * E ^ (k + if h = 0 then 0 else 1) :=
  by
  classical
  let g : (Fin k → T) → List Bool := fun x =>
    dependenceMask (dependentTicket (F := F) (v₀ ∘ p) h) [] (List.ofFn x)
  have hg :
    (↑(ticketEquation (v₀ ∘ p) s h k) : Set (Fin k → T)).MapsTo g (↑(lengthMasks k)) :=
    by
    intro x _
    exact (mem_lengthMasks _ _).mpr (by simp [g, dependenceMask_length])
  rw [card_eq_sum_card_fiberwise hg, Nat.cast_sum]
  calc
    _ ≤ ∑ b ∈ lengthMasks k, (Fintype.card T : ℝ) ^ k * E ^ (k + if h = 0 then 0 else 1) :=
      by
      apply sum_le_sum
      intro b hb
      have hbk := (mem_lengthMasks _ _).mp hb
      subst k
      change
        ((((ticketEquation (v₀ ∘ p) s h b.length).filter
                (fun x =>
                  dependenceMask (dependentTicket (F := F) (v₀ ∘ p) h) [] (List.ofFn x) =
                    b)).card) :
            ℝ) ≤
          _
      rw [ticketEquation_mask_slice]
      exact ticketMaskSolutions_combined p v₀ s h b hs E hE hAtom hcap
    _ = _ := by simp [sum_const, nsmul_eq_mul, Nat.cast_pow, mul_assoc]

end
end U1.Chi
