/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ValuationResidueSpan

/-! # Low Ticket Pattern -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Cons embedding used to enumerate exact finite ticket suffixes. -/
def consTicket (x : T) : List T ↪ List T :=
  ⟨List.cons x, fun _ _ e => (List.cons.inj e).2⟩

/-- Suffixes matching a prescribed dependence pattern when each decision sees only
the earlier tickets and the next ticket. The prefix is carried forward exactly. -/
def dependentSuffixes (dep : List T → T → Bool) (pre : List T) : List Bool → Finset (List T)
  | [] => {[]}
  | b :: bs =>
    (univ.filter fun t => dep pre t = b).biUnion
      (fun t => (dependentSuffixes dep (pre ++ [t]) bs).map (consTicket t))

theorem mem_dependentSuffixes_nil (dep : List T → T → Bool) (pre : List T) (q : List T) :
    q ∈ dependentSuffixes dep pre [] ↔ q = [] := by simp [dependentSuffixes]

theorem mem_dependentSuffixes_cons (dep : List T → T → Bool) (pre : List T) (b : Bool)
    (bs : List Bool) (q : List T) :
    q ∈ dependentSuffixes dep pre (b :: bs) ↔
      ∃ t tail,
        dep pre t = b ∧ tail ∈ dependentSuffixes dep (pre ++ [t]) bs ∧ q = t :: tail :=
  by
  simp only [dependentSuffixes, mem_biUnion, mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨t, ht, tail, htail, rfl⟩
    exact ⟨t, tail, ht, htail, rfl⟩
  · rintro ⟨t, tail, ht, htail, rfl⟩
    exact ⟨t, ht, tail, htail, rfl⟩

theorem dependentSuffixes_all_length (dep : List T → T → Bool) (pre : List T)
    (bits : List Bool) (q : List T) (hq : q ∈ dependentSuffixes dep pre bits) :
    q.length = bits.length := by
  induction bits generalizing pre q with
  | nil => simp [(mem_dependentSuffixes_nil dep pre q).mp hq]
  | cons b bs
    ih =>
    obtain ⟨t, tail, ht, htail, rfl⟩ := (mem_dependentSuffixes_cons dep pre b bs q).mp hq
    simp [ih (pre ++ [t]) tail htail]

theorem dependentSuffixes_cons_card (dep : List T → T → Bool) (pre : List T) (b : Bool)
    (bs : List Bool) :
    (dependentSuffixes dep pre (b :: bs)).card =
      ∑ t ∈ univ.filter (fun t => dep pre t = b),
        (dependentSuffixes dep (pre ++ [t]) bs).card :=
  by
  rw [dependentSuffixes, card_biUnion]
  · simp
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨l, hl, hlq⟩ := mem_map.mp hq
    obtain ⟨r, hr, hrq⟩ := mem_map.mp hq'
    exact hij ((List.cons.inj (hlq.trans hrq.symm)).1)

/-- Chronological low-stage bound. If every past span leaves at most a fraction D
of dependent next tickets, a prescribed pattern with j dependent steps has mass ≤ D^j
under uniform independent tickets. Unconstrained trials cost only the ambient size. -/
theorem dependentSuffixes_bounded_card_le (dep : List T → T → Bool) (D : ℝ) (hD : 0 ≤ D)
    (k : ℕ)
    (hcap :
      ∀ pre,
        pre.length < k →
          ((univ.filter (fun t => dep pre t = true)).card : ℝ) ≤ D * (Fintype.card T : ℝ))
    (pre : List T) (bits : List Bool) (hLen : pre.length + bits.length ≤ k) :
    ((dependentSuffixes dep pre bits).card : ℝ) ≤
      (Fintype.card T : ℝ) ^ bits.length * D ^ (bits.count true) :=
  by
  induction bits generalizing pre with
  | nil => simp [dependentSuffixes]
  | cons b bs ih =>
    rw [dependentSuffixes_cons_card, Nat.cast_sum]
    let H := (Fintype.card T : ℝ) ^ bs.length * D ^ (bs.count true)
    have hH : 0 ≤ H := by unfold H; positivity
    have hs :
      (∑ t ∈ univ.filter (fun t => dep pre t = b),
          ((dependentSuffixes dep (pre ++ [t]) bs).card : ℝ)) ≤
        ((univ.filter (fun t => dep pre t = b)).card : ℝ) * H :=
      by
      rw [← nsmul_eq_mul, ← sum_const]
      exact
        sum_le_sum fun t _ =>
          ih (pre ++ [t])
            (by
              simp only [List.length_append, List.length_singleton]
              simp only [List.length_cons] at hLen; omega)
    cases b with
    |
      false =>
      have ht :
        ((univ.filter (fun t => dep pre t = false)).card : ℝ) ≤ (Fintype.card T : ℝ) := by
        exact_mod_cast card_le_univ (univ.filter (fun t => dep pre t = false))
      refine hs.trans ((mul_le_mul_of_nonneg_right ht hH).trans_eq ?_)
      simp only [List.length_cons, List.count_cons, show (false == true) = false from rfl,
        Bool.false_eq_true, ite_false, pow_succ]
      unfold H
      ring
    |
      true =>
      refine
        hs.trans
          ((mul_le_mul_of_nonneg_right
                (hcap pre (by simp only [List.length_cons] at hLen; omega)) hH).trans_eq
            ?_)
      simp only [List.length_cons, List.count_cons, beq_self_eq_true, ite_true, pow_succ]
      unfold H
      ring

/-- Chronological low-stage bound. If every past span leaves at most a fraction D
of dependent next tickets, a prescribed pattern with j dependent steps has mass ≤ D^j
under uniform independent tickets. Unconstrained trials cost only the ambient size. -/
theorem dependentSuffixes_card_le (dep : List T → T → Bool) (D : ℝ) (hD : 0 ≤ D)
    (hcap :
      ∀ pre, ((univ.filter (fun t => dep pre t = true)).card : ℝ) ≤ D * (Fintype.card T : ℝ))
    (pre : List T) (bits : List Bool) :
    ((dependentSuffixes dep pre bits).card : ℝ) ≤
      (Fintype.card T : ℝ) ^ bits.length * D ^ (bits.count true) :=
  by
  exact
    dependentSuffixes_bounded_card_le dep D hD (pre.length + bits.length) (fun q _ => hcap q)
      pre bits (Nat.le_refl _)

theorem dependentSuffixes_probability_le (dep : List T → T → Bool) [Nonempty T] (D : ℝ)
    (hD : 0 ≤ D)
    (hcap :
      ∀ pre, ((univ.filter (fun t => dep pre t = true)).card : ℝ) ≤ D * (Fintype.card T : ℝ))
    (pre : List T) (bits : List Bool) :
    ((dependentSuffixes dep pre bits).card : ℝ) / (Fintype.card T : ℝ) ^ bits.length ≤
      D ^ (bits.count true) :=
  by
  have h : 0 < (Fintype.card T : ℝ) ^ bits.length := by positivity
  apply (div_le_iff₀ h).2
  rw [mul_comm]
  exact dependentSuffixes_card_le dep D hD hcap pre bits

end
end U1.Chi
