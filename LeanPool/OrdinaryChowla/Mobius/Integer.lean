/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mobius
public import LeanPool.OrdinaryChowla.Affine

/-! # Mixed Möbius and Liouville correlations with integer intercepts

One translation of the averaging variable makes every intercept nonnegative.
The same translation preserves the determinants of the original forms.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Chowla

private def translatedIntercept (a : ℕ) (b : ℤ) (t : ℕ) : ℕ :=
  ((a : ℤ) * t + b).toNat

private theorem translatedIntercept_cast {a t : ℕ} {b : ℤ} (ha : 0 < a)
    (ht : b.natAbs ≤ t) :
    (translatedIntercept a b t : ℤ) = (a : ℤ) * t + b := by
  apply Int.toNat_of_nonneg
  have h : (b.natAbs : ℤ) ≤ (a : ℤ) * t := by
    rw [← Nat.cast_mul]
    exact Int.ofNat_le.mpr (ht.trans (Nat.le_mul_of_pos_left t ha))
  omega

private theorem translate_form {a t : ℕ} {b : ℤ} (ha : 0 < a) (ht : b.natAbs ≤ t)
    (n : ℕ) :
    ((a : ℤ) * (n + t : ℕ) + b).toNat = a * n + translatedIntercept a b t := by
  have h : (a : ℤ) * (n + t : ℕ) + b = (↑(a * n + translatedIntercept a b t) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, translatedIntercept_cast ha ht]
    ring
  rw [h, Int.toNat_natCast]

/-- The mixed affine conclusion with arbitrary integer intercepts.
The `toNat` convention makes each factor with a nonpositive argument zero. -/
theorem AffineChowla.mobius_int (h : AffineChowla) {k m : ℕ} (hk : 0 < k)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i)
    (s : Finset (Fin k)) (r : Fin k → ℕ) (hr : ∀ i ∈ s, Odd (r i))
    (a' : Fin m → ℕ) (b' : Fin m → ℤ) (ha' : ∀ j, 0 < a' j)
    (e : Fin m → ℕ) (he : ∀ j, Even (e j)) (hepos : ∀ j, 0 < e j)
    (c : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N => mean N (fun n => c n *
      (∏ i, if i ∈ s then Mobius (((a i : ℤ) * n + b i).toNat) ^ r i
              else L (((a i : ℤ) * n + b i).toNat)) *
      ∏ j, Mobius (((a' j : ℤ) * n + b' j).toNat) ^ e j)) atTop (𝓝 0) := by
  let t := (∑ i, (b i).natAbs) + ∑ j, (b' j).natAbs
  have ht (i : Fin k) : (b i).natAbs ≤ t :=
    (Finset.single_le_sum (f := fun j => (b j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  have ht' (j : Fin m) : (b' j).natAbs ≤ t :=
    (Finset.single_le_sum (f := fun i => (b' i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  let β := fun i => translatedIntercept (a i) (b i) t
  let β' := fun j => translatedIntercept (a' j) (b' j) t
  have hβ (i : Fin k) : (β i : ℤ) = (a i : ℤ) * t + b i :=
    translatedIntercept_cast (ha i) (ht i)
  have hdet (i j : Fin k) (hne : i ≠ j) : a i * β j ≠ a j * β i := by
    intro heq
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [Nat.cast_mul, hβ] at hcast
    apply hab i j hne
    apply add_left_cancel (a := (a i : ℤ) * a j * t)
    calc
      _ = (a i : ℤ) * (a j * (t : ℤ) + b j) := by ring
      _ = (a j : ℤ) * (a i * (t : ℤ) + b i) := hcast
      _ = _ := by ring
  have hc' : Function.Periodic (fun n => c (n + t)) d := by
    intro n
    change c (n + d + t) = c (n + t)
    rw [Nat.add_right_comm]
    exact hc _
  have hmain (i : Fin k) (n : ℕ) :
      ((a i : ℤ) * (n + t : ℕ) + b i).toNat = a i * n + β i :=
    translate_form (ha i) (ht i) n
  have hextra (j : Fin m) (n : ℕ) :
      ((a' j : ℤ) * (n + t : ℕ) + b' j).toNat = a' j * n + β' j :=
    translate_form (ha' j) (ht' j) n
  apply Affine.mean_zero_of_translate t
  simp only [hmain, hextra]
  exact h.mobius hk a β ha hdet s r hr a' β' ha' e he hepos (fun n => c (n + t)) d hd hc'

/-- The all-Möbius conclusion with arbitrary integer intercepts. -/
theorem AffineChowla.all_mobius_int (h : AffineChowla) {k : ℕ} (hk : 0 < k)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i)
    (c : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N => mean N (fun n => c n *
      ∏ i, Mobius (((a i : ℤ) * n + b i).toNat))) atTop (𝓝 0) := by
  simpa using h.mobius_int (m := 0) hk a b ha hab Finset.univ (fun _ => 1)
    (fun _ _ => odd_one) (fun _ => 1) (fun _ => 0) (fun _ => Nat.one_pos)
    (fun _ => 2) (fun _ => even_two) (fun _ => Nat.zero_lt_succ 1) c d hd hc

end Chowla
