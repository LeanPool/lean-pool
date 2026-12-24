/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Word
public import LeanPool.OrdinaryChowla.Law.Reads
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Public data for a finite exterior prediction

At fixed d one residue and one cut in the list of centers suffice for each
residue or time test. The sign tests use ordinary integer sites, including
negative offsets. This argument works exactly on the finite integer grid.
-/

@[expose] public section
open Finset Chowla.Law
noncomputable section
namespace Chowla.Sample

/-- Liouville sign at the shifted position with negative indices truncated to zero. -/
def signAt (n : ℕ) (j : ℤ) : ℝ := L ((n : ℤ) + j).toNat

/-- The public label and queried signs determine the observation at marked positions. -/
def Public (J : Finset ℚ) (g : Obs) (r : ℕ) : Prop :=
  ∀ H d : ℕ, 0 < d → d ≤ H → Clears J d →
    ∃ label : ℕ → ℕ → Fin ((H + 1) ^ r),
      ∀ X n Y m i : ℕ, i < H → d ∣ n + i → d ∣ m + i →
        label X n = label Y m →
        (∀ j ∈ queries J i d, signAt n j = signAt m j) →
          g X ((n + i) / d) = g Y ((m + i) / d)

variable {J : Finset ℚ} {g : Obs}

private theorem cut_mem {H i : ℕ} {P : ℕ → Prop} [DecidablePred P] (hi : i < H)
    (h : ∀ i j, i ≤ j → P j → P i) :
    P i ↔ i < ((range H).filter P).card := by
  constructor
  · intro hp
    have sub : range (i + 1) ⊆ (range H).filter P := fun j hj =>
      mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hi),
        h j i (Nat.le_of_lt_succ (mem_range.mp hj)) hp⟩
    simpa only [card_range, Nat.succ_le_iff] using card_le_card sub
  · contrapose!
    intro hp
    have sub : (range H).filter P ⊆ range i := by
      intro j hj
      exact mem_range.mpr (lt_of_not_ge fun he => hp (h i j he (mem_filter.mp hj).2))
    simpa using card_le_card sub

private theorem threshold_public (J : Finset ℚ) (a b : ℕ) (c : ℤ) :
    Public J (fun X n => if (a : ℤ) * n ≤ (b : ℤ) * X + c then 1 else 0) 1 := by
  intro H d _ _ _
  let P := fun (X n i : ℕ) => (a : ℤ) * ((n + i) / d : ℕ) ≤ (b : ℤ) * X + c
  have down (X n i j : ℕ) (h : i ≤ j) (hp : P X n j) : P X n i := by
    apply le_trans _ hp
    exact mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.add_le_add_left h n))) (by omega)
  let C := fun X n => ((range H).filter (P X n)).card
  have hc (X n : ℕ) : C X n < (H + 1) ^ 1 := by
    rw [pow_one]
    exact Nat.lt_succ_of_le ((card_filter_le ..).trans_eq (card_range H))
  refine ⟨fun X n => ⟨C X n, hc X n⟩, ?_⟩
  intro X n Y m i hi _ _ he _
  have e : C X n = C Y m := congrArg Fin.val he
  have e' : P X n i ↔ P Y m i :=
    (cut_mem hi (down X n)).trans ((iff_of_eq (congrArg (i < ·) e)).trans
      (cut_mem hi (down Y m)).symm)
  exact if_congr e' rfl rfl

private theorem residue_public (J : Finset ℚ) (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
    Public J (fun _ n => F (n%q)) (q + 1) := by
  intro H d hd hdH _
  have hb : d * q ≤ (H + 1) ^ (q + 1) := by
    have hq' : q ≤ (H + 1) ^ q := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ, Nat.mul_comm d]
    exact Nat.mul_le_mul hq' (by omega)
  refine ⟨fun _ n => ⟨n % (d * q), (Nat.mod_lt _ (Nat.mul_pos hd hq)).trans_le hb⟩, ?_⟩
  intro _ n _ m i _ _ _ he _
  have e : n % (d * q) = m % (d * q) := congrArg Fin.val he
  apply congrArg F
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    ← Nat.mod_add_mod, e, Nat.mod_add_mod]

private theorem nat_mul_toNat (d : ℕ) (u : ℤ) :
    ((d : ℤ) * u).toNat = d * u.toNat := by
  rcases le_total 0 u with hu | hu
  · rw [Int.toNat_mul (Int.natCast_nonneg _) hu, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos hu, Nat.mul_zero,
        Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hu)]

private theorem sign_expand {d i n a : ℕ} {c : ℤ} (hc : (c : ℚ) / a ∈ J)
    (ha : 0 < a) (h : Clears J d) (hd : d ∣ n + i) :
    L d * L ((a : ℤ) * ((n + i) / d : ℕ) + c).toNat =
      L a * signAt n ((i : ℤ) + offset d ((c : ℚ) / a)) := by
  have e : (d : ℤ) * c = (a : ℤ) * offset d ((c : ℚ) / a) := by
    have hq : (d : ℚ) * c = (a : ℚ) * (offset d ((c : ℚ) / a) : ℚ) := by
      rw [h _ hc, mul_left_comm, mul_div_cancel₀ _ (by positivity : (a : ℚ) ≠ 0)]
    exact_mod_cast hq
  have eq : (d : ℤ) * ((a : ℤ) * ((n + i) / d : ℕ) + c) =
      (a : ℤ) * ((n : ℤ) + (i + offset d ((c : ℚ) / a))) := by
    rw [mul_add, mul_left_comm (d : ℤ), ← Int.natCast_mul, Nat.mul_div_cancel' hd,
      Int.natCast_add, e]
    ring
  rw [signAt, ← L_mul, ← L_mul, ← nat_mul_toNat, ← nat_mul_toNat, eq]

theorem public_of_reads (hg : Reads J g) : ∃ r, Public J g r := by
  induction hg with
  | const a =>
    refine ⟨0, fun _ _ _ _ _ => ⟨fun _ _ => ⟨0, by simp⟩, ?_⟩⟩
    intros
    rfl
  | residue q hq F => exact ⟨_, residue_public J q hq F⟩
  | threshold a b c => exact ⟨_, threshold_public J a b c⟩
  | sign a c ha hc =>
    refine ⟨0, fun H d hd _ hs => ⟨fun _ _ => ⟨0, by simp⟩, ?_⟩⟩
    intro _ n _ m i _ hn hm _ he
    have hL : L d ≠ 0 := by
      intro e
      simpa only [e, abs_zero, zero_ne_one] using abs_L_eq hd
    apply mul_left_cancel₀ hL
    rw [sign_expand hc ha hs hn, sign_expand hc ha hs hm, he _ (mem_image.mpr ⟨_, hc, rfl⟩)]
  | map _ F ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r, fun H d hd hH hc => ?_⟩
    obtain ⟨p, hp⟩ := hr H d hd hH hc
    exact ⟨p, fun X n Y m i hi hn hm he hs => congrArg F (hp X n Y m i hi hn hm he hs)⟩
  | map₂ _ _ F ih ig =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := ig
    refine ⟨r + s, fun H d hd hH hc => ?_⟩
    obtain ⟨p, hp⟩ := hr H d hd hH hc
    obtain ⟨q, hq⟩ := hs H d hd hH hc
    let e : (Fin ((H + 1) ^ r) × Fin ((H + 1) ^ s)) ≃ Fin ((H + 1) ^ (r + s)) :=
      Fintype.equivFinOfCardEq
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add])
    refine ⟨fun X n => e (p X n, q X n), ?_⟩
    intro X n Y m i hi hn hm he hsign
    have h₁ := congrArg Prod.fst (e.injective he)
    have h₂ := congrArg Prod.snd (e.injective he)
    exact congrArg₂ F (hp X n Y m i hi hn hm h₁ hsign) (hq X n Y m i hi hn hm h₂ hsign)

end Chowla.Sample
