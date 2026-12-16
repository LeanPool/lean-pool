/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GateCounts
public import LeanPool.EffectiveBGT.RelativeVolume

/-! Logarithmic class at quasipolynomial resolution. The choice of
length is made on the number of labels, independent of the number
of elements with any given label. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Local Local.Paths
open scoped Pointwise

open Classical in
/-- The length bound at level `i` for the quantitative layer tests. -/
def length (r i : ℕ) := (r + 2) * 8 ^ i

open Classical in
theorem length_min (r i) : r + 2 ≤ length r i :=
  Nat.le_mul_of_pos_right _ (by positivity)

open Classical in
theorem length_mono {i j : ℕ} (r) (h : i ≤ j) :
    length r i ≤ length r j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

namespace Patch.Within
variable {G H : Type} [Group H] {L : Local G} {K K' : Local.Budget} {D A U X : Finset G}
  {R : Regular L D K} {ρ : ℝ} {P : Patch R ρ H}
  {M N r n m i j k J : ℕ} {h : L.Covered K' A} (V : P.Within h)
include V

open Classical in
omit V in
theorem mono_size (h : L.Covered K' A) (l : m ≤ n) :
    (P.labels A M N m 2).card ≤ (P.labels A M N n 2).card := by
  exact card_le_card (image_mono _ (mono h l le_rfl (by decide)))

open Classical in
theorem grows_of {t : ℕ} {E : Finset P.W} (q : P.Ready r M N)
    (small : E ⊆ P.S)
    (grow : ∀ {n} {Y : Finset P.W}, n ≤ M → Y ⊆ P.S ^ n → 1 ≤ n → r ≤ n →
      2 ^ t * mass (P.label N) Y ≤ mass (P.label N) (Y * E * Y))
    (cube : (X : Set G) ⊆ L.power A 3)
    (cov : L.pair A A ⊆ L.pair X A) (card : X.card ≤ k)
    (lim : length r i ≤ M) :
    2 ^ t * (P.labels A M N (length r i) 2).card ≤
      k ^ 7 * (P.labels A M N (length r (i + 1)) 2).card := by
  let n := length r i
  have large := length_min r i
  let Y := P.gate A M N n 2
  have c := grow lim (Y := Y) gate_cost (by omega) (by omega)
  have t : Y * E * Y ⊆ P.gate A M N (n + 1 + n) 8 := by
    apply Subset.trans _ (V.multiply (i := 2 + 4) (j := 2) (by decide))
    apply mul_subset_mul _ (Subset.refl _)
    exact (mul_subset_mul (Subset.refl _) (small.trans (V.start q))).trans
      (V.multiply (by decide))
  have b := V.colors (M := M) (N := N) (m := n + 1 + n) cube cov card (le_refl 7)
  have l : n + 1 + n + (n + 1 + n) ≤ length r (i + 1) := by
    rw [length, pow_succ, ← mul_assoc]
    change n + 1 + n + (n + 1 + n) ≤ n * 8
    change r + 2 ≤ n at large
    omega
  exact (c.trans (mass_mono _ t)).trans (b.trans
    (Nat.mul_le_mul_left _ (mono_size h l)))

open Classical in
theorem grows (q : P.Ready r M N) (cube : (X : Set G) ⊆ L.power A 3)
    (cov : L.pair A A ⊆ L.pair X A) (card : X.card ≤ k)
    (lim : length r i ≤ M) :
    2 ^ steps (P.T N) r * (P.labels A M N (length r i) 2).card ≤
      k ^ 7 * (P.labels A M N (length r (i + 1)) 2).card := by
  exact V.grows_of (t := steps (P.T N) r) q q.digit (fun l a p le => q.growth l a p le) cube cov
      card lim

open Classical in
theorem growth_bound [Fintype (Local.Window L A)] {t : ℕ} {E : Finset P.W} (q : P.Ready r M N)
    (small : E ⊆ P.S)
    (grow : ∀ {n} {Y : Finset P.W}, n ≤ M → Y ⊆ P.S ^ n → 1 ≤ n → r ≤ n →
      2 ^ t * mass (P.label N) Y ≤ mass (P.label N) (Y * E * Y))
    (cube : (X : Set G) ⊆ L.power A 3)
    (cov : L.pair A A ⊆ L.pair X A) (card : X.card ≤ k)
    (pj : 0 < J) (lim : length r J + 1 ≤ M)
    (sub : (U : Set G) ⊆ R.inner (1 * ρ)) (ne : U.Nonempty)
    (vol : Fintype.card (Local.Window L A) * k ^ 3 ≤ 2 ^ J * U.card) :
    2 ^ t ≤ 2 * k ^ 7 := by
  let f := fun i => (P.labels A M N (length r i) 2).card
  have c := V.compare q lim sub
  have b := V.colors (M := M) (N := N) (m := 1) cube cov card (by decide : 3 ≤ 7)
  have e : (P.labels A M N 1 4).card ≤ k ^ 3 * f 0 :=
    b.trans (Nat.mul_le_mul_left _ (mono_size h (by have := length_min r 0; omega)))
  have cap : f J ≤ 2 ^ J * f 0 := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
    calc
      _ ≤ _ := c
      _ ≤ _ := Nat.mul_le_mul_left _ e
      _ = Fintype.card (Local.Window L A) * k ^ 3 * f 0 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ vol
      _ = _ := by ring
  obtain ⟨i, hi, tight⟩ := Gap.ratio_from f pj cap
  have p :=
    V.grows_of q small grow cube cov card ((length_mono r hi.le).trans (by omega : length r J ≤ M))
  have bound : 2 ^ t * f i ≤ k ^ 7 * (2 * f i) :=
    p.trans (Nat.mul_le_mul_left _ tight)
  have fine : 0 < f i := by
    have ux := R.unit P.h (by have := P.pos; positivity : 0 ≤ 1 * ρ)
    have m := (q.start ux).extend (by have := length_min r i; omega : 1 ≤ length r i)
    exact card_pos.mpr ⟨_, mem_labels.mpr ⟨_,
      pad h (letter h.1.1 h) (by decide) (by decide), _, m, rfl⟩⟩
  rw [← mul_assoc] at bound
  exact (Nat.le_of_mul_le_mul_right bound fine).trans_eq (by ring)

open Classical in
theorem class_bound [Fintype (Local.Window L A)] (q : P.Ready r M N)
    (cube : (X : Set G) ⊆ L.power A 3)
    (cov : L.pair A A ⊆ L.pair X A) (card : X.card ≤ k)
    (pj : 0 < J) (lim : length r J + 1 ≤ M)
    (sub : (U : Set G) ⊆ R.inner (1 * ρ)) (ne : U.Nonempty)
    (vol : Fintype.card (Local.Window L A) * k ^ 3 ≤ 2 ^ J * U.card) :
    2 ^ (steps (P.T N) r + 1) ≤ 4 * k ^ 7 := by
  have w := V.growth_bound (t := steps (P.T N) r) q q.digit (fun l a p le => q.growth l a p le)
    cube cov card pj lim sub ne vol
  rw [pow_succ]
  exact (Nat.mul_le_mul_right 2 w).trans_eq (by ring)

end Patch.Within
end BGT.Layers
