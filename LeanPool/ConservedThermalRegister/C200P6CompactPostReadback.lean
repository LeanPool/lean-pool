/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200PostWire
public import LeanPool.ConservedThermalRegister.C200P6CompactDPArithmetic

/-! # storage and readout Compact Post Readback -/

@[expose] public section

namespace C200.P6.Public.Post
open Finset
open C200.Coding.InnerBits hiding value
open C200.P6.Denotation

theorem bits_eq_word (w n : ℕ) : bits w n = word w n :=
  Denotation.dpBits_native w n

theorem value_eq (a : List Bool) : value a = C200.Coding.InnerBits.value a :=
  Denotation.dpValue_native a

theorem word_mod (w n : ℕ) : word w n = word w (n % 2 ^ w) := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [word]
    rw [ih (n / 2), ih (n % 2 ^ (w + 1) / 2)]
    rw [pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul_right_div_self]
    rw [Nat.mod_mod]
    have d : 2 ∣ 2 * 2 ^ w := ⟨2 ^ w, rfl⟩
    rw [Nat.mod_mod_of_dvd n d]

private theorem eq_of_width_value {a b : List Bool} (len : a.length = b.length)
    (v : C200.Coding.InnerBits.value a = C200.Coding.InnerBits.value b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons x a ih =>
    cases b with
    | nil => simp at len
    | cons y b =>
      have hx : x.toNat ≤ 1 := by cases x <;> decide
      have hy : y.toNat ≤ 1 := by cases y <;> decide
      have e : x.toNat = y.toNat := by simp only [C200.Coding.InnerBits.value] at v; omega
      have xy : x = y := by cases x <;> cases y <;> simp_all
      subst y
      have same : a = b :=
        ih (by simpa using len) (by simp only [C200.Coding.InnerBits.value] at v; omega)
      rw [same]

theorem pad_eq_bits (w : ℕ) (a : List Bool) :
    pad w a = bits w (C200.Coding.InnerBits.value a) :=
  by
  rw [bits_eq_word, word_mod]
  have h :=
    word_spec w (C200.Coding.InnerBits.value a % 2 ^ w) (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact eq_of_width_value ((pad_spec ..).1.trans h.2.symm) ((pad_spec ..).2.trans h.1.symm)

/-- Width and fee track each executed multiplication branch. -/
theorem mulProfile_exact (a b : List Bool) :
    mulProfile a b.length = ((times a b).1.length, (times a b).2) :=
  Denotation.productMeter_exact a b

theorem dotProfile_exact {A : Type*} (W : ℕ) (a b : A → List Bool) (xs : List A) :
    dotProfile W a (fun i => (b i).length) xs =
      ((dotBits W a b xs).1.length, (dotBits W a b xs).2) :=
  by
  induction xs with
  | nil => rfl
  | cons x xs
    ih =>
    have unfoldStep :
      dotProfile W a (fun i => (b i).length) (x :: xs) =
        (let (w, c) := dotProfile W a (fun i => (b i).length) xs
        let p := mulProfile (a x) (b x).length
        let width := max p.1 w
        (min (width + 1) W, c + p.2 + 6 * width + W + 1)) :=
      rfl
    rw [unfoldStep, ih, mulProfile_exact]
    simp only [dotBits, mac, List.length_take, (plus_spec ..).2.1, (plus_spec ..).2.2]
    congr 1
    all_goals omega

private theorem dot_congr_value {A : Type*} (W : ℕ) (a b : A → List Bool) (xs : List A) :
    Nat.ModEq (2 ^ W) (C200.Coding.InnerBits.value (dotBits W a b xs).1)
      (xs.map
          (fun i =>
            C200.Coding.InnerBits.value (a i) * C200.Coding.InnerBits.value (b i))).sum :=
  by
  induction xs with
  | nil => rfl
  | cons i xs
    ih =>
    have mac_mod :
      Nat.ModEq (2 ^ W)
        (C200.Coding.InnerBits.value (mac W (a i) (b i) (dotBits W a b xs).1).1)
        (C200.Coding.InnerBits.value (a i) * C200.Coding.InnerBits.value (b i) +
          C200.Coding.InnerBits.value (dotBits W a b xs).1) :=
      by
      simp only [mac, mask_value, (plus_spec ..).1, (times_value_width ..).1,
        Bool.toNat_false, add_zero, Nat.ModEq, Nat.mod_mod]
    exact mac_mod.trans ((Nat.ModEq.refl _).add ih)

theorem gatedSum_exact (W n : ℕ) (a : Fin n → List Bool) (g : Fin n → Bool × ℕ) :
    gatedSum W n a g = sumIfW W n a g :=
  by
  let b := fun i => [(g i).1]
  let xs := List.finRange n
  have data := dot_congr_value W a b xs
  have fees := congrArg Prod.snd (dotProfile_exact W a b xs)
  have sumEq :
    (xs.map
          (fun i =>
            C200.Coding.InnerBits.value (a i) * C200.Coding.InnerBits.value (b i))).sum =
      ∑ i, if (g i).1 then value (a i) else 0 :=
    by
    change ((List.ofFn (fun i : Fin n => i)).map _).sum = _
    simp only [List.map_ofFn, Fin.sum_ofFn]
    apply sum_congr rfl
    intro i _
    cases eq : (g i).1 <;> simp [b, eq, C200.Coding.InnerBits.value, value_eq]
  rw [sumEq] at data
  apply Prod.ext
  · change bits W _ = pad W (dotBits W a b xs).1
    rw [pad_eq_bits, bits_eq_word, bits_eq_word,
      word_mod W (C200.Coding.InnerBits.value (dotBits W a b xs).1),
      word_mod W (∑ i, if (g i).1 then value (a i) else 0)]
    exact congrArg (word W) data.symm
  · change (dotProfile W a (fun _ => 1) xs).2 + _ + _ + _ = (dotBits W a b xs).2 + _ + _ + _
    change (dotProfile W a (fun _ => 1) xs).2 = (dotBits W a b xs).2 at fees
    rw [fees]

end C200.P6.Public.Post
