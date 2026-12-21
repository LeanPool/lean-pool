/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Corners

/-!
# Endpoint reduction for an arbitrary predicate on shifted product evaluations

The predicate only needs to be closed under one-factor interpolation.
-/

public section
namespace LiebAll.Rank
open Finset

/-- Evaluates the strip's monic product of affine factors at a natural shift. -/
@[expose] def evals (S : Finset ℕ) (a : ℕ) := ∏ x ∈ S, ((a : ℚ)+x)

private def fits (lo hi l h : ℕ) (P : (ℕ → ℚ) → Prop) (S : Finset ℕ) :=
  P (fun a => (endsProd lo hi l h a : ℚ) * evals S a)

private theorem fits_of_ends {lo hi l h : ℕ} {P : (ℕ → ℚ) → Prop} {S : Finset ℕ}
    (hp : ∀ (f : ℕ → ℚ) (L x H : ℕ), L < x → x < H →
      P (fun a => f a * ((a : ℚ) + L)) → P (fun a => f a * ((a : ℚ) + H)) →
      P (fun a => f a * ((a : ℚ) + x)))
    (hb : ∀ x ∈ S, lo + l ≤ x ∧ x + h ≤ hi)
    (hc : ∀ u v : ℕ, l ≤ u → h ≤ v → u + v = S.card + l + h →
      fits lo hi u v P ∅) :
    fits lo hi l h P S := by
  induction S using Finset.strongInductionOn generalizing l h with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact hc l h le_rfl le_rfl (by simp)
    let L := lo + l
    let H := hi - h
    have step (x : ℕ) (hx : x ∈ S) (hl : ∀ t ∈ S.erase x, L < t) :
        fits lo hi (l+1) h P (S.erase x) := by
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
        fits lo hi l (h+1) P (S.erase x) := by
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
      P (fun a => (endsProd lo hi l h a : ℚ) * evals T a * ((a : ℚ)+x))
    have key (x : ℕ) (hx : x ∈ S) : F (S.erase x) x → fits lo hi l h P S := by
      have he (a : ℕ) : evals S a = evals (S.erase x) a * ((a : ℚ)+x) := by
        unfold evals
        exact (prod_erase_mul _ _ hx).symm
      simp only [F, fits, he, mul_assoc, imp_self]
    have left (x : ℕ) (hx : x ∈ S) (hl : ∀ t ∈ S.erase x, L < t) :
        F (S.erase x) L := by
      simpa only [F, fits, L, endsProd, block, Nat.cast_mul, Nat.cast_add,
        mul_assoc, mul_comm, mul_left_comm] using step x hx hl
    have right (x : ℕ) (hx : x ∈ S) (hh : ∀ t ∈ S.erase x, t < H) :
        F (S.erase x) H := by
      simpa only [F, fits, H, endsProd, block, Nat.cast_mul, Nat.cast_add,
        mul_assoc, mul_comm, mul_left_comm] using step' x hx hh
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
    exact hp (fun a => (endsProd lo hi l h a : ℚ) * evals (S.erase x) a)
      L x H (hl' x hx) (hh' x hx) h₁ h₂

theorem of_endpoints {lo hi : ℕ} {P : (ℕ → ℚ) → Prop} {S : Finset ℕ}
    (hp : ∀ (f : ℕ → ℚ) (L x H : ℕ), L < x → x < H →
      P (fun a => f a * ((a : ℚ) + L)) → P (fun a => f a * ((a : ℚ) + H)) →
      P (fun a => f a * ((a : ℚ) + x)))
    (hb : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (hc : ∀ l h : ℕ, l + h = S.card → P (fun a => (endsProd lo hi l h a : ℚ))) :
    P (evals S) := by
  have h : fits lo hi 0 0 P S := by
    apply fits_of_ends hp (by simpa using hb)
    intro l h _ _ he
    simpa only [fits, evals, prod_empty, mul_one] using hc l h (by omega)
  simpa only [fits, endsProd, block, mul_one, Nat.cast_one, one_mul] using h

end LiebAll.Rank
