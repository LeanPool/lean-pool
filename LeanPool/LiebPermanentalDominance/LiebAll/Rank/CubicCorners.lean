/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jet

/-! # Endpoint reduction with the third Newton price -/
public section
namespace LiebAll.Rank
open Finset Polynomial

/-- The generating polynomial for the endpoint configuration of a strip. -/
noncomputable def endsPoly (lo hi l h q : ℕ) :=
  (∏ j ∈ range l, lin (q+(lo+j))) * ∏ j ∈ range h, lin (q+(hi-j))

/-- Extends initial low-degree coefficients by multiplying in n more linear factors. -/
@[expose] def extend (j : Jet) (f : ℕ → ℕ) : ℕ → Jet
  | 0 => j
  | n+1 => (extend j f n).push (f n)

/-- The first three nonconstant coefficients of the endpoint generating polynomial. -/
@[expose] def endsJet (lo hi l h q : ℕ) :=
  extend (Jet.indices (fun j => q+(lo+j)) l) (fun j => q+(hi-j)) h

theorem ends_models (lo hi l h q : ℕ) :
    (endsJet lo hi l h q).Models (endsPoly lo hi l h q) := by
  unfold endsJet endsPoly
  induction h with
  | zero => simpa [extend] using Jet.models_indices (fun j => q+(lo+j)) l
  | succ h ih => rw [extend, prod_range_succ, ← mul_assoc]; exact ih.push _

private def fits (lo hi l h a q i w z : ℕ) (A B C : ℚ) (S : Finset ℕ) : Prop :=
  A * endsProd lo hi l h a * (∏ x ∈ S, ((a : ℚ) + x)) -
  B * endsProd lo hi l h 0 * (∏ x ∈ S, (x : ℚ)) -
  C * cost i w z (endsPoly lo hi l h q * poly q S) ≥ 0

private theorem fits_of_ends {lo hi l h a q i w z : ℕ} {A B C : ℚ} {S : Finset ℕ}
    (hb : ∀ x ∈ S, lo + l ≤ x ∧ x + h ≤ hi)
    (hc : ∀ u v : ℕ, l ≤ u → h ≤ v → u + v = S.card + l + h →
      fits lo hi u v a q i w z A B C ∅) :
    fits lo hi l h a q i w z A B C S := by
  induction S using Finset.strongInductionOn generalizing l h with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact hc l h le_rfl le_rfl (by simp)
    let L := lo + l
    let H := hi - h
    have step (x : ℕ) (hx : x ∈ S) (hl : ∀ t ∈ S.erase x, L < t) :
        fits lo hi (l+1) h a q i w z A B C (S.erase x) := by
      apply ih _ (erase_ssubset hx)
      · intro t ht
        have := hl t ht
        have := (hb t (mem_erase.mp ht).2).2
        unfold L at *
        omega
      intro u v hu hv huv
      have := card_erase_add_one hx
      exact hc u v (by omega) hv (by omega)
    have step' (x : ℕ) (hx : x ∈ S) (hh : ∀ t ∈ S.erase x, t < H) :
        fits lo hi l (h+1) a q i w z A B C (S.erase x) := by
      apply ih _ (erase_ssubset hx)
      · intro t ht
        have := hh t ht
        have := (hb t (mem_erase.mp ht).2).1
        unfold H at *
        omega
      intro u v hu hv huv
      have := card_erase_add_one hx
      exact hc u v hu (by omega) (by omega)
    let F (T : Finset ℕ) (x : ℕ) :=
      A * endsProd lo hi l h a * ((a : ℚ) + x) * (∏ y ∈ T, ((a : ℚ) + y)) -
      B * endsProd lo hi l h 0 * x * (∏ y ∈ T, (y : ℚ)) -
      C * cost i w z (endsPoly lo hi l h q * poly q T * lin (q+x))
    have key (x : ℕ) (hx : x ∈ S) : 0 ≤ F (S.erase x) x → fits lo hi l h a q i w z A B C S := by
      unfold fits F
      rw [← mul_prod_erase S _ hx, ← mul_prod_erase S (fun y => (y : ℚ)) hx,
        show poly q S = poly q (S.erase x) * lin (q+x) by
          unfold poly
          rw [← mul_prod_erase S _ hx, mul_comm]]
      simp only [mul_assoc, ge_iff_le, imp_self]
    have left (x : ℕ) (hx : x ∈ S) (hl : ∀ t ∈ S.erase x, L < t) :
        0 ≤ F (S.erase x) L := by
      have h₁ := step x hx hl
      simpa only [fits, F, L, endsProd, endsPoly, prod_range_succ, block, Nat.cast_mul,
        Nat.cast_add,
        Nat.cast_zero, add_zero, zero_add, ge_iff_le, mul_assoc, mul_comm, mul_left_comm, add_assoc,
        add_comm, add_left_comm] using h₁
    have right (x : ℕ) (hx : x ∈ S) (hh : ∀ t ∈ S.erase x, t < H) :
        0 ≤ F (S.erase x) H := by
      have h₁ := step' x hx hh
      simpa only [fits, F, H, endsProd, endsPoly, prod_range_succ, block, Nat.cast_mul,
        Nat.cast_add,
        Nat.cast_zero, add_zero, zero_add, ge_iff_le, mul_assoc, mul_comm, mul_left_comm, add_assoc,
        add_comm, add_left_comm] using h₁
    by_cases hl : L ∈ S
    · exact key _ hl (left _ hl fun t ht => lt_of_le_of_ne (hb t (mem_erase.mp ht).2).1
        (mem_erase.mp ht).1.symm)
    have hH (t : ℕ) (ht : t ∈ S) : t ≤ H := Nat.le_sub_of_add_le (hb t ht).2
    by_cases hh : H ∈ S
    · exact key _ hh (right _ hh fun t ht => lt_of_le_of_ne (hH t (mem_erase.mp ht).2)
        (mem_erase.mp ht).1)
    obtain ⟨x, hx⟩ := hne
    apply key x hx
    have hl' (t : ℕ) (ht : t ∈ S) : L < t :=
      lt_of_le_of_ne (hb t ht).1 fun e => hl (e.symm ▸ ht)
    have hh' (t : ℕ) (ht : t ∈ S) : t < H :=
      lt_of_le_of_ne (hH t ht) fun e => hh (e ▸ ht)
    have h₁ := left x hx fun t ht => hl' t (mem_erase.mp ht).2
    have h₂ := right x hx fun t ht => hh' t (mem_erase.mp ht).2
    have hxL : (L : ℚ) < x := by exact_mod_cast hl' x hx
    have hxH : (x : ℚ) < H := by exact_mod_cast hh' x hx
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (hxL.trans hxH))
    unfold F at *
    have hc' := cost_affine i w z q L x H (endsPoly lo hi l h q * poly q (S.erase x))
    linear_combination (H - (x : ℚ)) * h₁ + ((x : ℚ) - L) * h₂ + C * hc'



/-- Checks the cubic allowance for a proper strip at an endpoint configuration. -/
@[expose] def cubicCorner (q r D u v i l : ℕ) : Bool :=
  let hi := 2*q-2
  let lo := q-r
  let h := i-l
  let a := down q i * D * endsProd lo hi l h (r+q)
  let b := up r i * D * endsProd lo hi l h 0
  let c := (up r i * down q i : ℕ) * (endsJet lo hi l h q).price i u v
  if i % 2 = 0 then decide ((b : ℤ) + c ≤ a) else decide (c ≤ (a : ℤ) + b)

/-- Checks the cubic allowance across all endpoint configurations of a proper strip. -/
@[expose] def cubicCheck (q r D u v : ℕ) : Bool :=
  (List.range q).all fun i => (List.range (i+1)).all fun l => cubicCorner q r D u v i l

theorem cubic_bound {S : Finset ℕ} {q r D u v : ℕ}
    (hc : cubicCheck q r D u v = true) (hr : 0 < r) (hD : 0 < D)
    (hi : S.card < q) (hb : ∀ x ∈ S, q - r ≤ x ∧ x ≤ 2 * q - 2) :
    cost S.card u v (poly q S) / D ≤
      (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r S.card -
      (-1 : ℚ)^S.card * (∏ x ∈ S, (x : ℚ)) / down q S.card := by
  let i := S.card
  let A : ℚ := down q i * (D : ℚ)
  let B : ℚ := (-1)^i * (up r i : ℚ) * D
  let C : ℚ := up r i * (down q i : ℚ)
  have h : fits (q-r) (2*q-2) 0 0 (r+q) q i u v A B C S := by
    apply fits_of_ends (by simpa using hb)
    intro l k _ _ hl
    have heq : i - l = k := by unfold i; omega
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi)) l
      (List.mem_range.mpr (by unfold i; omega))
    simp only [cubicCorner, heq] at hh
    simp only [fits, A, B, C, prod_empty, poly, mul_one, ge_iff_le, cost]
    split at hh
    · rename_i he
      have heven : Even i := Nat.even_iff.mpr he
      rw [heven.neg_one_pow]
      have hq' := Int.cast_le (R := ℚ) |>.mpr (of_decide_eq_true hh)
      push_cast at hq'
      rw [(ends_models _ _ _ _ _).price] at hq'
      linarith only [hq']
    · rename_i he
      have hodd : Odd i := Nat.odd_iff.mpr (by omega)
      rw [hodd.neg_one_pow]
      have hq' := Int.cast_le (R := ℚ) |>.mpr (of_decide_eq_true hh)
      push_cast at hq'
      rw [(ends_models _ _ _ _ _).price] at hq'
      linarith only [hq']
  simp only [fits, A, B, C, endsProd, endsPoly, range_zero, prod_empty, one_mul, block,
    mul_one, Nat.cast_one, ge_iff_le, i] at h
  have hu := up_pos hr S.card
  have hd := down_pos hi.le
  field_simp
  linarith only [h]

end LiebAll.Rank
