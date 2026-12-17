/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202AlgebraicModel

public import LeanPool.NoisyCubicShell.U1.TriangleLinearWeight

/-! # Triangle Pair Fibers -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section


/-- Values of the four parity-child coefficient rows in terms of the two coarse parent rows.
-/
def childBit (A B : ℕ → Bit) (i : Fin 4) (k : ℕ) : Bit :=
  match i.val with
  | 0 => A k
  | 1 => B k
  | 2 => A k + A (k + 1) + B k
  | _ => A (k + 1) + B k + B (k + 1)

theorem childBit_sub (A B C D : ℕ → Bit) (i : Fin 4) (k : ℕ) :
    childBit (fun i => A i - C i) (fun i => B i - D i) i k =
      childBit A B i k - childBit C D i k :=
  by fin_cases i <;> simp [childBit] <;> ring

/-- First seed coordinate used in backward reconstruction. The (1,3) child pair instead
uses the leftmost first-row bit, its only unrecorded boundary bit. -/
def pairSeedIndex (M : ℕ) (i j : Fin 4) : ℕ :=
  if i = (1 : Fin 4) ∧ j = (3 : Fin 4) then 0 else M + 1

theorem pair_back_step (A B : ℕ → Bit) (i j : Fin 4) (hij : i < j)
    (he : ¬(i = (1 : Fin 4) ∧ j = (3 : Fin 4))) (k : ℕ) (hi : childBit A B i k = 0)
    (hj : childBit A B j k = 0) (ha : A (k + 1) = 0) (hb : B (k + 1) = 0) :
    A k = 0 ∧ B k = 0 :=
  by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num at he
  all_goals simp_all [childBit]

theorem child_pair_zero_from_seed (A B : ℕ → Bit) (M : ℕ) (i j : Fin 4) (hij : i < j)
    (hi : ∀ k ≤ M, childBit A B i k = 0) (hj : ∀ k ≤ M, childBit A B j k = 0)
    (ha : A (pairSeedIndex M i j) = 0) (hb : B (M + 1) = 0) :
    ∀ k ≤ M + 1, A k = 0 ∧ B k = 0 :=
  by
  by_cases he : i = (1 : Fin 4) ∧ j = (3 : Fin 4)
  · obtain ⟨rfl, rfl⟩ := he
    have bh (k : ℕ) (hk : k ≤ M + 1) : B k = 0 :=
      by
      by_cases q : k ≤ M
      · simpa [childBit] using hi k q
      · have : k = M + 1 := by omega
        simpa [this] using hb
    intro k hk
    refine ⟨?_, bh k hk⟩
    cases k with
    | zero => simpa [pairSeedIndex] using ha
    | succ l =>
      have hl := hj l (by omega)
      simpa [childBit, bh l (by omega), bh (l + 1) (by omega)] using hl
  · have hd : A (M + 1) = 0 := by simpa [pairSeedIndex, he] using ha
    have Bwd : ∀ t : ℕ, t ≤ M + 1 → A (M + 1 - t) = 0 ∧ B (M + 1 - t) = 0 :=
      by
      intro t
      induction t with
      | zero => intro _; simpa using And.intro hd hb
      | succ t ih =>
        intro ht
        have hm : M + 1 - (t + 1) ≤ M := by omega
        have hh : M + 1 - (t + 1) + 1 = M + 1 - t := by omega
        have ⟨h₁, h₂⟩ := ih (by omega)
        exact pair_back_step A B i j hij he _ (hi _ hm) (hj _ hm) (by rwa [hh]) (by rwa [hh])
    intro k hk
    have hq := Bwd (M + 1 - k) (by omega)
    convert hq using 3 <;> omega

/-- A finite parent of two coefficient vectors of length M+2. -/
abbrev Parent (M : ℕ) :=
  (Fin (M + 2) → Bit) × (Fin (M + 2) → Bit)

/-- The M+1 coefficients reported by a parity child. -/
abbrev Child (M : ℕ) :=
  Fin (M + 1) → Bit

/-- Extend finite coefficient data by zero solely to simplify indexing. In-range coefficients
are unaffected; the pair reads never query outside the parent length. -/
def finitelySupported {L : ℕ} (a : Fin L → Bit) (k : ℕ) : Bit :=
  if h : k < L then a ⟨k, h⟩ else 0

theorem finitelySupported_in (L : ℕ) (a : Fin L → Bit) (k : Fin L) :
    finitelySupported a k.val = a k := by simp [finitelySupported, k.isLt]

/-- Coefficient readback from the chosen child. -/
def childRead {M : ℕ} (P : Parent M) (i : Fin 4) : Child M := fun k =>
  childBit (finitelySupported P.1) (finitelySupported P.2) i k.val

/-- The two boundary bits which, together with the two child words, determine the parent. -/
def pairSeed {M : ℕ} (P : Parent M) (i j : Fin 4) : Bit × Bit :=
  (finitelySupported P.1 (pairSeedIndex M i j), finitelySupported P.2 (M + 1))

theorem parent_eq_of_children_and_seed (M : ℕ) (P Q : Parent M) (i j : Fin 4) (hij : i < j)
    (hi : childRead P i = childRead Q i) (hj : childRead P j = childRead Q j)
    (hs : pairSeed P i j = pairSeed Q i j) : P = Q :=
  by
  let A := fun k => finitelySupported P.1 k - finitelySupported Q.1 k
  let B := fun k => finitelySupported P.2 k - finitelySupported Q.2 k
  have he (l : Fin 4) (hl : childRead P l = childRead Q l) (k : ℕ) (hk : k ≤ M) :
    childBit A B l k = 0 := by
    have e := congrFun hl ⟨k, by omega⟩
    unfold childRead at e
    simp only [A, B, childBit_sub, e, sub_self]
  have hz :=
    child_pair_zero_from_seed A B M i j hij (he i hi) (he j hj)
      (sub_eq_zero.mpr (congrArg Prod.fst hs)) (sub_eq_zero.mpr (congrArg Prod.snd hs))
  ext k
  · exact sub_eq_zero.mp (by simpa [A, finitelySupported_in] using (hz k.val (by omega)).1)
  · exact sub_eq_zero.mp (by simpa [B, finitelySupported_in] using (hz k.val (by omega)).2)

/-- The exact parity coefficient model has at most four parents with any two prescribed child
coefficient words; this is stronger than the manuscript's sufficient bound of sixteen. -/
theorem parity_pair_fiber_le_four (M : ℕ) (i j : Fin 4) (hij : i < j) (u v : Child M) :
    (univ.filter (fun P : Parent M => childRead P i = u ∧ childRead P j = v)).card ≤ 4 := by
  classical
  let S := univ.filter (fun P : Parent M => childRead P i = u ∧ childRead P j = v)
  let f := fun P : Parent M => pairSeed P i j
  have inj : Set.InjOn f ↑S := by
    intro P hP Q hQ hPQ
    have hp := (mem_filter.mp hP).2
    have hq := (mem_filter.mp hQ).2
    exact
      parent_eq_of_children_and_seed M P Q i j hij (hp.1.trans hq.1.symm)
        (hp.2.trans hq.2.symm) hPQ
  have hc : (S.image f).card ≤ Fintype.card (Bit × Bit) := card_le_univ _
  rw [card_image_of_injOn inj] at hc
  simpa [Fintype.card_prod, ZMod.card, S] using hc

end
end U1.OpenFace
