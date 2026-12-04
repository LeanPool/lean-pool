/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate32CyclicSevenTail
public import LeanPool.Freely290.Candidate32CompactAuxiliary2562
public import LeanPool.Freely290.Candidate32PrimeSource

/-! # Candidate 32 cyclic deep aux tail

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 32 deep seven word. -/
def candidate32DeepSevenWord : ℕ :=
  freelyPackedNat%[
      0xf,
      0x7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7,
      0xb37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b,
      0x37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b3,
      0x7fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37,
      0xfbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37f,
      0xbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fb,
      0xfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbf,
      0xbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfb,
      0xb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb,
      0x7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7,
      0xf7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f,
      0x7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7,
      0xff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7f,
      0xf3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff,
      0x3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3,
      0xfb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3f,
      0xb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb,
      0x77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb7,
      0x7bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77,
      0xbf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77bf7b37fbfbb7f7ff3fb77b
    ]
private def candidate32DeepExtraSmall : ℕ :=
  freelyPackedNat%[
      0x2000000204080020400000000010200001000408,
      0x0020008102040810004001020008000040800000000020400102040000004001
    ]
/-- The packed integer data used for candidate 32 deep extra word. -/
def candidate32DeepExtraWord : ℕ :=
  freelyPackedNat%[
      0x40000004081000408000000000204000020008100040010204081020008002,
      0x0400100000810000000000408002040800000080020008000000810200081000,
      0x0000000408000040010200080020408102040010004080020000102000000000,
      0x0810004081000000100040010000001020400102000000000081000008002040,
      0x0100040810204080020008100040000204000000000102000810200000020008,
      0x0020000002040800204000000000102000010004080020008102040810004001,
      0x0200080000408000000000204001020400000040010004000000408100040800,
      0x0000000204000020008100040010204081020008002040010000081000000000,
      0x0408002040800000080020008000000810200081000000000040800004001020,
      0x0080020408102040010004080020000102000000000081000408100000010004,
      0x0010000001020400102000000000081000008002040010004081020408002000,
      0x8100040000204000000000102000810200000020008002000000204080020400,
      0x0000000102000010004080020008102040810004001020008000040800000000,
      0x0204001020400000040010004000000408100040800000000020400002000810,
      0x0040010204081020008002040010000081000000000040800204080000008002,
      0x0008000000810200081000000000040800004001020008002040810204001000,
      0x4080020000102000000000081000408100000010004001000000102040010200,
      0x0000000081000008002040010004081020408002000810004000020400000000,
      0x0102000810200000020008002000000204080020400000000010200001000408,
      0x0020008102040810004001020008000040800000000020400102040000004001
    ]

/-- The packed integer data used for candidate 32 deep aux word. -/
def candidate32DeepAuxWord : ℕ :=
  candidate32DeepSevenWord ||| candidate32DeepExtraWord

private theorem candidate32DeepSmall :
    ∀ s : Fin 427,
      candidate32DeepExtraSmall.testBit s.val =
        ([0, 42, 126, 147, 168, 210, 231, 357, 378, 441, 483, 504, 546, 588, 609, 630,
                651, 672, 693, 735, 777, 798, 840, 903, 924, 1050, 1071, 1113, 1134, 1155,
                1239] :
              List ℕ).contains
          (3 * s.val % 1281) :=
  by decide +kernel

theorem candidate32DeepAux_rep (k : ℕ) (src : Represents oneTwoTwoCross (3 * k))
    (hk : candidate32DeepAuxWord.testBit (k % 5124) = true) :
    Represents oneTwoFiveNeighborThirtyTwo k :=
  by
  have hs :=
    periodicWordWindow (word := candidate32DeepSevenWord) (small :=
      candidate32CyclicSevenWord) (width := 84) (limit := 5124) (by decide)
      (by decide +kernel) (by decide +kernel) (k % 5124) (Nat.mod_lt _ (by decide))
  have ha :=
    periodicWordWindow (word := candidate32DeepExtraWord) (small :=
      candidate32DeepExtraSmall) (width := 427) (limit := 5124) (by decide)
      (by decide +kernel) (by decide +kernel) (k % 5124) (Nat.mod_lt _ (by decide))
  rw [candidate32DeepAuxWord, Nat.testBit_or, Bool.or_eq_true, hs, ha] at hk
  rcases hk with h | h
  · have hl :=
      candidate32CyclicSevenWord_hit ((k % 5124) % 84) (Nat.mod_lt _ (by decide)) h
    apply candidate32SevenLocal_rep (r := k) (v := 0) _ (by simp) src
    unfold Candidate32SevenLocal
    simp only [Nat.cast_zero, sub_zero]
    omega
  · let j : Fin 427 := ⟨(k % 5124) % 427, Nat.mod_lt _ (by decide)⟩
    have hx :
      ([0, 42, 126, 147, 168, 210, 231, 357, 378, 441, 483, 504, 546, 588, 609, 630, 651,
                672, 693, 735, 777, 798, 840, 903, 924, 1050, 1071, 1113, 1134, 1155,
                1239] :
              List ℕ).contains
          (3 * j.val % 1281) =
        true :=
      (candidate32DeepSmall j).symm.trans h
    have hg :
      PrimeCosetLocalGood
          [0, 42, 126, 147, 168, 210, 231, 357, 378, 441, 483, 504, 546, 588, 609, 630,
            651, 672, 693, 735, 777, 798, 840, 903, 924, 1050, 1071, 1113, 1134, 1155,
            1239]
          1281 ((3 * k : ℕ) : ℤ) =
        true :=
      by
      unfold PrimeCosetLocalGood
      have heq : ((((3 * k : ℕ) : ℤ) % ((1281 : ℕ) : ℤ)).toNat) = 3 * j.val % 1281 := by
        dsimp only [j]; omega
      rw [heq]
      exact hx
    obtain ⟨v, hv⟩ := candidate32CompactAuxiliary2562_represents hg src
    rw [integerMatrix_scalar_apply] at hv
    change 3 * oneTwoFiveNeighborThirtyTwo v = _ at hv
    push_cast at hv
    exact ⟨v, by linarith only [hv]⟩

/-- The candidate 32 cyclic deep aux tail data used to prove representability. -/
def candidate32CyclicDeepAuxTail (c : OneTwoFiveNeighborThirtyTwoUpgradeCode) (e t : ℕ)
    (J : Fin 3 → ℤ) (data : Candidate32PrimitiveData c e t J) (bound : ℕ)
    (shifts : List ℕ)
    (cost :
      shifts.all
          (fun h ↦
            decide
              (Candidate32PrimeSource (-((t * h ^ 2 : ℕ) : ℤ)) ∧
                (t * h ^ 2 + 168) / 169 ≤ bound)) =
        true)
    (covered :
      cyclicNormShiftCover 5124 candidate32DeepAuxWord (fun h ↦ t * h ^ 2) shifts =
        2 ^ 5124 - 1) :
    PeriodicShiftTailRepresentation (oneTwoFiveNeighborThirtyTwoUpgradeMatrix c)
    where
  period := 1
  period_pos := by decide
  cost := fun _ ↦ bound
  represents n _
    hn :=
    by
    obtain ⟨h, hh, hit⟩ :=
      exists_norm_shift_of_cover (by decide : 0 < 5124) _ shifts covered (169 * n)
    obtain ⟨hp, hcost⟩ := of_decide_eq_true (List.all_eq_true.mp cost h hh)
    let v := t * h ^ 2
    let k := 169 * n - v
    have hv : v ≤ 169 * n := by change (v + 168) / 169 ≤ bound at hcost; omega
    have he : (k : ℤ) = 169 * (n : ℤ) - (v : ℤ) :=
      by
      dsimp only [k]
      rw [Nat.cast_sub hv]
      push_cast; rfl
    have hg : Candidate32PrimeSource (k : ℤ) :=
      by
      unfold Candidate32PrimeSource at hp ⊢
      change (3 * (-(v : ℤ))) % 169 ∉ _ at hp
      rwa [show (3 * (k : ℤ)) % 169 = (3 * (-(v : ℤ))) % 169 by omega]
    have hx : candidate32DeepAuxWord.testBit (k % 5124) = true :=
      by
      change
        candidate32DeepAuxWord.testBit (((((169 * n : ℕ) : ℤ) - (v : ℤ)) % 5124).toNat) =
          true at hit
      have eq : (((((169 * n : ℕ) : ℤ) - (v : ℤ)) % 5124).toNat) = k % 5124 := by omega
      exact eq ▸ hit
    obtain ⟨z, hz⟩ := candidate32DeepAux_rep k (candidate32PrimeSource_rep hg) hx
    apply candidate32_represents_primitive_coset data (h : ℤ) z
    rw [hz, he]
    dsimp only [v]
    push_cast
    ring

end Freely290
