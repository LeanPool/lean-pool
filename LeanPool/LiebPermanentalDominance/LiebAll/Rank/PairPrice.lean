/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Differences

/-! # Degree-three and degree-five prices -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The charge from the third and fifth finite-difference coefficients. -/
@[expose] def pairCost (q : ℕ) (d e : ℚ) (i : ℕ) (F : ℕ → ℚ) : ℚ :=
  diff q i 3 F / ((i-3).factorial : ℚ) / d +
  diff q i 5 F / ((i-5).factorial : ℚ) / e

/-- Checks the paired charge for all proper-strip endpoint configurations. -/
@[expose] def pairProper (q : ℕ) (d e : ℚ) : Bool :=
  (List.range q).all fun i => (List.range (i+1)).all fun l =>
    let F := fun a => (endsProd (q-10) (2*q-2) l (i-l) a : ℚ)
    decide (pairCost q d e i F ≤ F (10+q) / up 10 i - (-1)^i * F 0 / down q i)

/-- Checks the paired charge for full strips extending the fixed subset within the interval. -/
@[expose] def pairFullCheck (q : ℕ) (d e : ℚ) (lo hi : ℕ) (T : Finset ℕ) (c : ℚ) : Bool :=
  (List.range (q-T.card+1)).all fun l =>
    let F := fun a => evals T a * (endsProd lo hi l (q-T.card-l) a : ℚ)
    decide (pairCost q d e q F ≤ (1-c) * (F (10+q) / up 10 q))

/-- The full-strip pair check specialized to width sixteen and the fixed third and fifth charges. -/
@[expose] def pairFull := pairFullCheck 16 615 125000

theorem pairProper_eq : pairProper 16 615 125000 = true := by decide +kernel

theorem pairProper_fourteen : pairProper 14 608 134000 = true := by decide +kernel

theorem pairCost_affine (q : ℕ) (d e : ℚ) (i : ℕ) (F : ℕ → ℚ) (l x h : ℕ) :
    ((h : ℚ)-l) * pairCost q d e i (fun a => F a * ((a : ℚ)+x)) =
    ((h : ℚ)-x) * pairCost q d e i (fun a => F a * ((a : ℚ)+l)) +
    ((x : ℚ)-l) * pairCost q d e i (fun a => F a * ((a : ℚ)+h)) := by
  unfold pairCost
  linear_combination diff_affine q i 3 F l x h / ((i-3).factorial : ℚ) / d +
    diff_affine q i 5 F l x h / ((i-5).factorial : ℚ) / e

theorem pairCost_eq {q : ℕ} (d e : ℚ) (hr : 10 < q) {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S) :
    pairCost q d e S.card (evals (S.image (shift q))) =
      newtonCoeff q 3 S / d + newtonCoeff q 5 S / e := by
  unfold pairCost
  rw [diff_eq hr hc hw hs, diff_eq hr hc hw hs,
    mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]

theorem pair_proper_bound {q : ℕ} {d e : ℚ} (hr : 10 < q)
    (hcheck : pairProper q d e = true) {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (hi : S.card < q) :
    newtonCoeff q 3 S / d + newtonCoeff q 5 S / e ≤ mixedGap q 10 S := by
  let i := S.card
  let P := fun F : ℕ → ℚ => pairCost q d e i F ≤ F (10+q) / up 10 i - (-1)^i * F 0 / down q i
  have hc' := card_image_of_injOn (shift_inj hr hc hw hs)
  have hp : P (evals (S.image (shift q))) := by
    apply of_endpoints _ (shift_bounds hr hc hw hs)
    · intro l h he
      rw [hc'] at he
      have H := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp hcheck i (List.mem_range.mpr hi)) l
        (List.mem_range.mpr (by unfold i; omega)))
      rw [show i-l = h by unfold i; omega] at H
      exact H
    intro F l x h hl hh h₁ h₂
    have hx : (l : ℚ) < x := by exact_mod_cast hl
    have hy : (x : ℚ) < h := by exact_mod_cast hh
    unfold P at *
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (hx.trans hy))
    linear_combination ((h : ℚ)-x)*h₁ + ((x : ℚ)-l)*h₂ + pairCost_affine q d e i F l x h
  rw [← pairCost_eq d e hr hc hw hs, mixedGap_shift hr hc hw hs, hc']
  simp only [P, i, evals, Nat.cast_zero, zero_add] at hp ⊢
  exact hp

theorem pair_full_bound {q : ℕ} {d e : ℚ} {lo hi : ℕ} {S T : Finset ℕ} {c : ℚ}
    (ht : T ⊆ S) (hi' : S \ T ⊆ Icc lo hi) (hs : S.card = q)
    (hc : pairFullCheck q d e lo hi T c = true) :
    pairCost q d e q (evals S) ≤ (1-c) * (evals S (10+q) / up 10 q) := by
  let P := fun F : ℕ → ℚ =>
    pairCost q d e q (fun a => evals T a * F a) ≤ (1-c) * (evals T (10+q) * F (10+q) / up 10 q)
  have hp : P (evals (S \ T)) := by
    apply of_endpoints (lo := lo) (hi := hi) _ (fun _ h => mem_Icc.mp (hi' h))
    · intro l h he
      rw [card_sdiff_of_subset ht, hs] at he
      have H := of_decide_eq_true (List.all_eq_true.mp hc l (List.mem_range.mpr (by omega)))
      rw [show q-T.card-l = h by omega] at H
      exact H
    intro F l x h hl hh h₁ h₂
    have hx : (l : ℚ) < x := by exact_mod_cast hl
    have hy : (x : ℚ) < h := by exact_mod_cast hh
    simp only [P, ← mul_assoc] at h₁ h₂ ⊢
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (hx.trans hy))
    linear_combination ((h : ℚ)-x)*h₁ + ((x : ℚ)-l)*h₂ +
      pairCost_affine q d e q (fun a => evals T a * F a) l x h
  have he (a : ℕ) : evals T a * evals (S \ T) a = evals S a := by
    rw [mul_comm]; exact prod_sdiff ht
  simpa only [P, he] using hp

end LiebAll.Rank
