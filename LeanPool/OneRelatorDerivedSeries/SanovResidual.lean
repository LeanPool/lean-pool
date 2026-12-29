/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.OneRelatorDerivedSeries.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-! # Residual solvability of the free product of a cyclic group and the integers -/

@[expose] public section

namespace LNB2501C273.SanovResidual

open scoped commutatorElement
open Matrix

/-! ### Part 1: Sanov's representation `F₂ ↪ SL₂(ℤ)` and residual solvability of `F₂` -/

/-- The group of integer two-by-two matrices of determinant one. -/
abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Sanov's upper unipotent generator, with off-diagonal entry two. -/
def matA : SL2Z := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two]⟩
/-- Sanov's lower unipotent generator, with off-diagonal entry two. -/
def matB : SL2Z := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

lemma matA_npow_val (n : ℕ) : (matA ^ n : SL2Z).val = !![1, 2 * (n : ℤ); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matA, Matrix.mul_apply]; ring

lemma matB_npow_val (n : ℕ) : (matB ^ n : SL2Z).val = !![1, 0; 2 * (n : ℤ), 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matB, Matrix.mul_apply]; ring

lemma matA_zpow_val (k : ℤ) : (matA ^ k : SL2Z).val = !![1, 2 * k; 0, 1] := by
  cases k with
  | ofNat n => simpa using matA_npow_val n
  | negSucc n =>
    rw [zpow_negSucc, SpecialLinearGroup.coe_inv, matA_npow_val, Matrix.adjugate_fin_two_of]
    simp [Int.negSucc_eq]
    omega

lemma matB_zpow_val (k : ℤ) : (matB ^ k : SL2Z).val = !![1, 0; 2 * k, 1] := by
  cases k with
  | ofNat n => simpa using matB_npow_val n
  | negSucc n =>
    rw [zpow_negSucc, SpecialLinearGroup.coe_inv, matB_npow_val, Matrix.adjugate_fin_two_of]
    simp [Int.negSucc_eq]
    omega

/-- The free-group homomorphism sending the generators to Sanov's matrices. -/
def sanovHom : FreeGroup (Fin 2) →* SL2Z :=
  FreeGroup.lift (fun i => if i = 0 then matA else matB)

/-- Action of `SL₂(ℤ)` on `ℤ × ℤ`. -/
def actSL (M : SL2Z) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M.val 0 0 * v.1 + M.val 0 1 * v.2, M.val 1 0 * v.1 + M.val 1 1 * v.2)

lemma actSL_one (v : ℤ × ℤ) : actSL 1 v = v := by
  rcases v with ⟨p, q⟩
  simp [actSL]

lemma actSL_mul (M N : SL2Z) (v : ℤ × ℤ) : actSL (M * N) v = actSL M (actSL N v) := by
  rcases v with ⟨p, q⟩
  simp only [actSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

lemma actSL_matA_zpow (k : ℤ) (v : ℤ × ℤ) :
    actSL (matA ^ k) v = (v.1 + 2 * k * v.2, v.2) := by
  rcases v with ⟨p, q⟩
  simp [actSL, matA_zpow_val]

lemma actSL_matB_zpow (k : ℤ) (v : ℤ × ℤ) :
    actSL (matB ^ k) v = (v.1, v.2 + 2 * k * v.1) := by
  rcases v with ⟨p, q⟩
  simp [actSL, matB_zpow_val]; ring

lemma ping_pong_step {a b k : ℤ} (hk : k ≠ 0) (hab : |b| > |a|) :
    |a + 2 * k * b| > |b| := by
  have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have h2kb : 2 * |b| ≤ |2 * k * b| := by
    have : |2 * k * b| = 2 * |k| * |b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    rw [this]
    have hb0 : 0 ≤ |b| := abs_nonneg b
    have h1 : 2 * 1 ≤ 2 * |k| := by omega
    have h2 := Int.mul_le_mul_of_nonneg_right h1 hb0
    linarith
  have htri : |2 * k * b| - |a| ≤ |a + 2 * k * b| := by
    have h1 := abs_sub_abs_le_abs_sub (2 * k * b) (-a)
    rw [abs_neg, sub_neg_eq_add, add_comm] at h1
    exact h1
  omega

/-- Convert a list of free-group letters on `Fin 2` into alternating syllables `(gen, exp)`. -/
def toSylls : List (Fin 2 × Bool) → List (Fin 2 × ℤ)
  | [] => []
  | (i, b) :: rest =>
    let d : ℤ := if b then 1 else -1
    match toSylls rest with
    | (j, k) :: tail =>
      if j = i then (i, d + k) :: tail else (i, d) :: (j, k) :: tail
    | [] => [(i, d)]

/-- Evaluate a list of generator and exponent pairs in the free group. -/
def evalSylls : List (Fin 2 × ℤ) → FreeGroup (Fin 2)
  | [] => 1
  | (i, k) :: rest => FreeGroup.of i ^ k * evalSylls rest

/-- The syllables have nonzero exponents and distinct adjacent generators. -/
def IsValidSylls : List (Fin 2 × ℤ) → Prop
  | [] => True
  | [(_, k)] => k ≠ 0
  | (i, k) :: (j, m) :: rest => k ≠ 0 ∧ i ≠ j ∧ IsValidSylls ((j, m) :: rest)

lemma evalSylls_toSylls (L : List (Fin 2 × Bool)) :
    evalSylls (toSylls L) = FreeGroup.mk L := by
  induction L with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, b⟩
    have hmk : FreeGroup.mk ((i, b) :: rest) =
        FreeGroup.of i ^ (if b then (1 : ℤ) else -1) * FreeGroup.mk rest := by
      cases b
      · change FreeGroup.mk ([(i, false)] ++ rest) = (FreeGroup.of i)⁻¹ * FreeGroup.mk rest
        rw [← FreeGroup.mul_mk]; rfl
      · change FreeGroup.mk ([(i, true)] ++ rest) = FreeGroup.of i * FreeGroup.mk rest
        rw [← FreeGroup.mul_mk]; rfl
    rw [hmk, ← ih]
    simp only [toSylls]
    cases hs : toSylls rest with
    | nil => simp [evalSylls]
    | cons hd2 tail =>
      rcases hd2 with ⟨j, k⟩
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, evalSylls]
        rw [zpow_add, mul_assoc]
      · simp only [hji, ↓reduceIte, evalSylls]

/-- No adjacent inverse pairs implies `FreeGroup.reduce` is the identity. -/
lemma reduce_eq_self_of_no_adj {α : Type*} [DecidableEq α] :
    ∀ L : List (α × Bool),
      (∀ L₁ L₂ x b, L ≠ L₁ ++ (x, b) :: (x, !b) :: L₂) → FreeGroup.reduce L = L
  | [], _ => rfl
  | [hd], _ => rfl
  | (x, b) :: (y, c) :: rest, hno => by
    have hrest : FreeGroup.reduce ((y, c) :: rest) = (y, c) :: rest :=
      reduce_eq_self_of_no_adj ((y, c) :: rest) fun L₁ L₂ z d heq =>
        hno ((x, b) :: L₁) L₂ z d (by simpa using congrArg (List.cons (x, b)) heq)
    rw [FreeGroup.reduce.cons, hrest]
    dsimp only
    split_ifs with h
    · exfalso
      rcases h with ⟨hxy, hbc⟩
      subst hxy
      have hc : c = !b := by cases b <;> cases c <;> simp at hbc ⊢
      subst hc
      exact hno [] rest x b rfl
    · rfl

lemma reduced_cons_cons {α : Type*} [DecidableEq α] {x y : α} {b c : Bool}
    {rest : List (α × Bool)}
    (hred : FreeGroup.reduce ((x, b) :: (y, c) :: rest) = (x, b) :: (y, c) :: rest) :
    (x = y → b = c) ∧ FreeGroup.reduce ((y, c) :: rest) = (y, c) :: rest := by
  constructor
  · intro hxy
    subst hxy
    by_contra hbc
    have hc : c = !b := by cases b <;> cases c <;> simp at hbc ⊢
    subst hc
    exact FreeGroup.reduce.not (L₂ := []) (L₃ := rest) hred
  · refine reduce_eq_self_of_no_adj _ fun L₁ L₂ z d heq => ?_
    have h' : FreeGroup.reduce ((x, b) :: (y, c) :: rest) =
        ((x, b) :: L₁) ++ (z, d) :: (z, !d) :: L₂ := by
      rw [hred, heq]; rfl
    exact FreeGroup.reduce.not h'

lemma toSylls_of_reduced :
    ∀ (L : List (Fin 2 × Bool)),
      FreeGroup.reduce L = L →
      ∀ i b rest, L = (i, b) :: rest →
        ∃ k tail, toSylls L = (i, k) :: tail ∧
          (b = true → 0 < k) ∧ (b = false → k < 0) ∧
          IsValidSylls ((i, k) :: tail)
  | [], _, _, _, _, h => by cases h
  | [(i, b)], _, i', b', rest, h => by
    injection h with h1 h2
    injection h1 with hi hb
    subst hi; subst hb; subst h2
    refine ⟨if b then 1 else -1, [], rfl, ?_, ?_, ?_⟩
    · intro hb; simp [hb]
    · intro hb; simp [hb]
    · cases b <;> simp [IsValidSylls]
  | (i, b) :: (j, c) :: rest, hred, i', b', rest', h => by
    injection h with h1 h2
    injection h1 with hi hb
    subst hi; subst hb; subst h2
    have ⟨hij_sign, hred_tail⟩ := reduced_cons_cons hred
    obtain ⟨k', tail', hts, hpos, hneg, hval⟩ :=
      toSylls_of_reduced ((j, c) :: rest) hred_tail j c rest rfl
    change ∃ k tail, (let d : ℤ := if b then 1 else -1;
      match toSylls ((j, c) :: rest) with
      | (j', k') :: tail' => if j' = i then (i, d + k') :: tail' else (i, d) :: (j', k') :: tail'
      | [] => [(i, d)]) = (i, k) :: tail ∧ _
    rw [hts]
    dsimp only
    by_cases hji : j = i
    · subst hji
      have hbc : b = c := hij_sign rfl
      subst hbc
      refine ⟨(if b then 1 else -1) + k', tail', by simp, ?_, ?_, ?_⟩
      · intro hb; have := hpos hb; simp [hb]; omega
      · intro hb; have := hneg hb; simp [hb]; omega
      · cases tail' with
        | nil =>
          cases b
          · have := hneg rfl; simp [IsValidSylls]; omega
          · have := hpos rfl; simp [IsValidSylls]; omega
        | cons hd3 tail3 =>
          rcases hd3 with ⟨j3, k3⟩
          rcases hval with ⟨_, hj3, hval3⟩
          refine ⟨?_, hj3, hval3⟩
          cases b
          · have := hneg rfl; simp; omega
          · have := hpos rfl; simp; omega
    · refine ⟨if b then 1 else -1, (j, k') :: tail', by simp [hji], ?_, ?_, ?_⟩
      · intro hb; simp [hb]
      · intro hb; simp [hb]
      · refine ⟨by cases b <;> simp, Ne.symm hji, hval⟩

lemma ping_pong_sylls :
    ∀ (L : List (Fin 2 × ℤ)),
      IsValidSylls L →
      ∀ i k rest, L = (i, k) :: rest →
        ∃ v₀ : ℤ × ℤ,
          let v := actSL (sanovHom (evalSylls L)) v₀
          (i = 0 → |v.1| > |v.2|) ∧ (i = 1 → |v.2| > |v.1|) ∧
          max |v.1| |v.2| > max |v₀.1| |v₀.2|
  | [], _, _, _, _, h => by cases h
  | [(i, k)], hval, i', k', rest, h => by
    injection h with h1 h2
    injection h1 with hi hk
    subst hi; subst hk; subst h2
    have hk0 : k ≠ 0 := hval
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · refine ⟨(0, 1), ?_⟩
      have hact : actSL (sanovHom (evalSylls [(0, k)])) (0, 1) = (2 * k, 1) := by
        simp [evalSylls, sanovHom, actSL_matA_zpow]
      dsimp only
      rw [hact]
      refine ⟨fun _ => by simp; omega, fun h => absurd h (by decide), ?_⟩
      simp; omega
    · refine ⟨(1, 0), ?_⟩
      have hact : actSL (sanovHom (evalSylls [(1, k)])) (1, 0) = (1, 2 * k) := by
        simp [evalSylls, sanovHom, actSL_matB_zpow]
      dsimp only
      rw [hact]
      refine ⟨fun h => absurd h (by decide), fun _ => by simp; omega, ?_⟩
      simp; omega
  | (i, k) :: (j, m) :: rest, hval, i', k', rest', h => by
    injection h with h1 h2
    injection h1 with hi hk
    subst hi; subst hk; subst h2
    rcases hval with ⟨hk0, hij, hval_rest⟩
    obtain ⟨v₀, hj0, hj1, hmax⟩ := ping_pong_sylls ((j, m) :: rest) hval_rest j m rest rfl
    refine ⟨v₀, ?_⟩
    set v₁ := actSL (sanovHom (evalSylls ((j, m) :: rest))) v₀
    have hi_cases : i = 0 ∨ i = 1 := by omega
    have hj_cases : j = 0 ∨ j = 1 := by omega
    have heval : actSL (sanovHom (evalSylls ((i, k) :: (j, m) :: rest))) v₀ =
        actSL (if i = 0 then matA ^ k else matB ^ k) v₁ := by
      change actSL (sanovHom (FreeGroup.of i ^ k * evalSylls ((j, m) :: rest))) v₀ = _
      rw [map_mul, actSL_mul, map_zpow]
      rcases hi_cases with rfl | rfl <;> simp [sanovHom, v₁]
    dsimp only
    rw [heval]
    rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
    · exact absurd rfl hij
    · simp only [↓reduceIte, actSL_matA_zpow]
      have hgt : |v₁.2| > |v₁.1| := hj1 rfl
      have hstep : |v₁.1 + 2 * k * v₁.2| > |v₁.2| := ping_pong_step hk0 hgt
      refine ⟨fun _ => hstep, fun h => absurd h (by decide), ?_⟩
      have hm1 : max |v₁.1| |v₁.2| = |v₁.2| := max_eq_right (le_of_lt hgt)
      have hm2 : max |v₁.1 + 2 * k * v₁.2| |v₁.2| = |v₁.1 + 2 * k * v₁.2| :=
        max_eq_left (le_of_lt hstep)
      omega
    · simp only [Fin.reduceEq, ↓reduceIte, actSL_matB_zpow]
      have hgt : |v₁.1| > |v₁.2| := hj0 rfl
      have hstep : |v₁.2 + 2 * k * v₁.1| > |v₁.1| := ping_pong_step hk0 hgt
      refine ⟨fun h => absurd h (by decide), fun _ => hstep, ?_⟩
      have hm1 : max |v₁.1| |v₁.2| = |v₁.1| := max_eq_left (le_of_lt hgt)
      have hm2 : max |v₁.1| |v₁.2 + 2 * k * v₁.1| = |v₁.2 + 2 * k * v₁.1| :=
        max_eq_right (le_of_lt hstep)
      omega
    · exact absurd rfl hij

lemma sanovHom_injective : Function.Injective sanovHom := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  have hword_ne : w.toWord ≠ [] := by
    intro heq
    exact hne (FreeGroup.toWord_eq_nil_iff.1 heq)
  cases htw : w.toWord with
  | nil => exact hword_ne htw
  | cons hd rest =>
    rcases hd with ⟨i, b⟩
    have hred : FreeGroup.reduce ((i, b) :: rest) = (i, b) :: rest := by
      rw [← htw]; exact FreeGroup.reduce_toWord w
    obtain ⟨k, tail, hts, _, _, hval⟩ := toSylls_of_reduced ((i, b) :: rest) hred i b rest rfl
    obtain ⟨v₀, _, _, hmax⟩ := ping_pong_sylls ((i, k) :: tail) hval i k tail rfl
    have heq : evalSylls ((i, k) :: tail) = w := by
      rw [← hts, evalSylls_toSylls, ← htw, FreeGroup.mk_toWord]
    rw [heq, hw, actSL_one] at hmax
    omega

/-! ### Part 2: Principal congruence subgroups `Γ(m) ≤ SL₂(ℤ)` -/

/-- Every entry of the difference from the identity is divisible by `m`. -/
def CongMod (m : ℤ) (M : SL2Z) : Prop :=
  m ∣ (M.val 0 0 - 1) ∧ m ∣ M.val 0 1 ∧ m ∣ M.val 1 0 ∧ m ∣ (M.val 1 1 - 1)

lemma sl2z_inv_entries (M : SL2Z) :
    (M⁻¹ : SL2Z).val = !![M.val 1 1, -M.val 0 1; -M.val 1 0, M.val 0 0] := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- The principal congruence subgroup of level `m` in `SL₂(ℤ)`. -/
def congSubgroup (m : ℤ) : Subgroup SL2Z where
  carrier := {M | CongMod m M}
  one_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  mul_mem' := by
    rintro M N ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ ⟨⟨e, he⟩, ⟨f, hf⟩, ⟨g, hg⟩, ⟨h, hh⟩⟩
    have hM00 : M.val 0 0 = 1 + m * a := by linarith
    have hM11 : M.val 1 1 = 1 + m * d := by linarith
    have hN00 : N.val 0 0 = 1 + m * e := by linarith
    have hN11 : N.val 1 1 = 1 + m * h := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨a + e + m * (a * e + b * g), ?_⟩
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hM00, hb, hN00, hg]; ring
    · refine ⟨f + b + m * (a * f + b * h), ?_⟩
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hM00, hb, hf, hN11]; ring
    · refine ⟨c + g + m * (c * e + d * g), ?_⟩
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hc, hM11, hN00, hg]; ring
    · refine ⟨d + h + m * (c * f + d * h), ?_⟩
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hc, hM11, hf, hN11]; ring
  inv_mem' := by
    rintro M ⟨h00, h01, h10, h11⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sl2z_inv_entries] <;> simp [h00, h01, h10, h11]

lemma commutator_mem_congSubgroup_sq {m : ℤ} {M N : SL2Z}
    (hM : M ∈ congSubgroup m) (hN : N ∈ congSubgroup m) :
    ⁅M, N⁆ ∈ congSubgroup (m ^ 2) := by
  rcases hM with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  rcases hN with ⟨⟨e, he⟩, ⟨f, hf⟩, ⟨g, hg⟩, ⟨h, hh⟩⟩
  have hM00 : M.val 0 0 = 1 + m * a := by linarith
  have hM11 : M.val 1 1 = 1 + m * d := by linarith
  have hN00 : N.val 0 0 = 1 + m * e := by linarith
  have hN11 : N.val 1 1 = 1 + m * h := by linarith
  set P : SL2Z := M⁻¹ * N⁻¹
  have hcomm_eq : (⁅M, N⁆ : SL2Z).val - 1 = (M.val * N.val - N.val * M.val) * P.val := by
    have hMN : (⁅M, N⁆ : SL2Z) = (M * N) * P := by
      simp [P, commutatorElement_def, mul_assoc]
    have hNM : (N * M) * P = 1 := by
      simp [P, mul_assoc]
    have hNM1 : N.val * M.val * P.val = 1 := by
      have := congrArg Subtype.val hNM
      simpa [SpecialLinearGroup.coe_mul] using this
    rw [hMN, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, sub_mul, hNM1]
  have hdiff : ∀ i j : Fin 2, m ^ 2 ∣ (M.val * N.val - N.val * M.val) i j := by
    intro i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · refine ⟨b * g - f * c, ?_⟩
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hM00, hb, hc, hN00, hf, hg]; ring
    · refine ⟨a * f + b * h - e * b - f * d, ?_⟩
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hM00, hb, hM11, hN00, hf, hN11]; ring
    · refine ⟨c * e + d * g - g * a - h * c, ?_⟩
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hM00, hc, hM11, hN00, hg, hN11]; ring
    · refine ⟨c * f - g * b, ?_⟩
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hb, hc, hM11, hf, hg, hN11]; ring
  have hprod : ∀ i j : Fin 2, m ^ 2 ∣ ((⁅M, N⁆ : SL2Z).val - 1) i j := by
    intro i j
    rw [hcomm_eq, Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (hdiff i 0) _) (dvd_mul_of_dvd_left (hdiff i 1) _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hprod 0 0
  · simpa using hprod 0 1
  · simpa using hprod 1 0
  · simpa using hprod 1 1

lemma derivedSeries_F2_le_cong (n : ℕ) :
    Subgroup.derivedSeries (FreeGroup (Fin 2)) n ≤
      (congSubgroup ((2 : ℤ) ^ (2 ^ n))).comap sanovHom := by
  induction n with
  | zero =>
    intro w _
    have hgen : ∀ i : Fin 2, sanovHom (FreeGroup.of i) ∈ congSubgroup 2 := by
      intro i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · refine ⟨⟨0, by simp [sanovHom, matA]⟩, ⟨1, by simp [sanovHom, matA]⟩,
          ⟨0, by simp [sanovHom, matA]⟩, ⟨0, by simp [sanovHom, matA]⟩⟩
      · refine ⟨⟨0, by simp [sanovHom, matB]⟩, ⟨0, by simp [sanovHom, matB]⟩,
          ⟨1, by simp [sanovHom, matB]⟩, ⟨0, by simp [sanovHom, matB]⟩⟩
    have hle : (⊤ : Subgroup (FreeGroup (Fin 2))) ≤ (congSubgroup 2).comap sanovHom := by
      rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact hgen i
    simpa using hle (Subgroup.mem_top w)
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    have hx' : sanovHom x ∈ congSubgroup ((2 : ℤ) ^ (2 ^ n)) := ih hx
    have hy' : sanovHom y ∈ congSubgroup ((2 : ℤ) ^ (2 ^ n)) := ih hy
    have hc := commutator_mem_congSubgroup_sq hx' hy'
    have hpow : ((2 : ℤ) ^ (2 ^ n)) ^ 2 = (2 : ℤ) ^ (2 ^ (n + 1)) := by
      rw [← pow_mul, pow_succ]
    rw [hpow] at hc
    change sanovHom ⁅x, y⁆ ∈ congSubgroup ((2 : ℤ) ^ (2 ^ (n + 1)))
    rw [map_commutatorElement]
    exact hc

lemma eq_zero_of_forall_pow_two_dvd {z : ℤ} (h : ∀ n : ℕ, (2 : ℤ) ^ (2 ^ n) ∣ z) : z = 0 := by
  by_contra hz
  have hpos : 0 < z.natAbs := Int.natAbs_pos.2 hz
  have hdvd : (2 : ℕ) ^ (2 ^ z.natAbs) ∣ z.natAbs := by
    have h1 := h z.natAbs
    rw [← Int.natAbs_dvd_natAbs] at h1
    simpa [Int.natAbs_pow] using h1
  have hle : 2 ^ (2 ^ z.natAbs) ≤ z.natAbs := Nat.le_of_dvd hpos hdvd
  have hlt1 : z.natAbs < 2 ^ z.natAbs := Nat.lt_two_pow_self
  have hlt2 : 2 ^ z.natAbs < 2 ^ (2 ^ z.natAbs) := Nat.lt_two_pow_self
  omega

theorem derivedOmega_freeGroup_fin2 : derivedOmega (FreeGroup (Fin 2)) = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [Subgroup.mem_bot]
  have hcong : ∀ n : ℕ, CongMod ((2 : ℤ) ^ (2 ^ n)) (sanovHom w) := fun n =>
    derivedSeries_F2_le_cong n (Subgroup.mem_iInf.1 hw n)
  have h00 : (sanovHom w).val 0 0 = 1 :=
    sub_eq_zero.1 (eq_zero_of_forall_pow_two_dvd fun n => (hcong n).1)
  have h01 : (sanovHom w).val 0 1 = 0 :=
    eq_zero_of_forall_pow_two_dvd fun n => (hcong n).2.1
  have h10 : (sanovHom w).val 1 0 = 0 :=
    eq_zero_of_forall_pow_two_dvd fun n => (hcong n).2.2.1
  have h11 : (sanovHom w).val 1 1 = 1 :=
    sub_eq_zero.1 (eq_zero_of_forall_pow_two_dvd fun n => (hcong n).2.2.2)
  have hone : sanovHom w = 1 := by
    ext i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [h00, h01, h10, h11]
  exact sanovHom_injective (hone.trans (map_one sanovHom).symm)

/-! ### Part 3: `Q = ⟨a, t | a² = 1⟩ ↪ F₂ ⋊ C₂` is residually solvable -/

/-- Involution swapping the two generators of `F₂`. -/
def swapF2 : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift (fun i => FreeGroup.of (if i = 0 then 1 else 0))

lemma swapF2_invol (u : FreeGroup (Fin 2)) : swapF2 (swapF2 u) = u := by
  have h : swapF2.comp swapF2 = MonoidHom.id (FreeGroup (Fin 2)) := by
    apply FreeGroup.ext_hom
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [swapF2]
  exact DFunLike.congr_fun h u

/-- The semidirect product `F₂ ⋊ C₂` with `C₂` acting by `swapF2`. -/
structure F2Semi where
  /-- The free-group component of the semidirect product. -/
  fst : FreeGroup (Fin 2)
  /-- The order-two component, with `true` denoting its nonidentity element. -/
  snd : Bool

namespace F2Semi

/-- Act on the free group by interchanging its generators when `b` is true. -/
def act (b : Bool) (u : FreeGroup (Fin 2)) : FreeGroup (Fin 2) :=
  if b then swapF2 u else u

lemma act_false (u : FreeGroup (Fin 2)) : act false u = u := rfl
lemma act_true (u : FreeGroup (Fin 2)) : act true u = swapF2 u := rfl

lemma act_mul (b : Bool) (u v : FreeGroup (Fin 2)) :
    act b (u * v) = act b u * act b v := by
  cases b <;> simp [act, map_mul]

lemma act_one (b : Bool) : act b 1 = 1 := by
  cases b <;> simp [act]

lemma act_inv (b : Bool) (u : FreeGroup (Fin 2)) : act b u⁻¹ = (act b u)⁻¹ := by
  cases b <;> simp [act]

lemma act_xor (b₁ b₂ : Bool) (u : FreeGroup (Fin 2)) :
    act (xor b₁ b₂) u = act b₁ (act b₂ u) := by
  cases b₁ <;> cases b₂ <;> simp [act, swapF2_invol]

instance : Group F2Semi where
  one := ⟨1, false⟩
  mul x y := ⟨x.fst * act x.snd y.fst, xor x.snd y.snd⟩
  inv x := ⟨act x.snd x.fst⁻¹, x.snd⟩
  mul_assoc x y z := by
    rcases x with ⟨u, bx⟩; rcases y with ⟨v, by_⟩; rcases z with ⟨w, bz⟩
    change (⟨(u * act bx v) * act (xor bx by_) w, xor (xor bx by_) bz⟩ : F2Semi) =
      ⟨u * act bx (v * act by_ w), xor bx (xor by_ bz)⟩
    congr 1
    · rw [act_mul, act_xor, mul_assoc]
    · exact Bool.xor_assoc bx by_ bz
  one_mul x := by
    rcases x with ⟨u, b⟩
    change (⟨1 * act false u, xor false b⟩ : F2Semi) = ⟨u, b⟩
    simp [act_false]
  mul_one x := by
    rcases x with ⟨u, b⟩
    change (⟨u * act b 1, xor b false⟩ : F2Semi) = ⟨u, b⟩
    simp [act_one]
  inv_mul_cancel x := by
    rcases x with ⟨u, b⟩
    change (⟨act b u⁻¹ * act b u, xor b b⟩ : F2Semi) = ⟨1, false⟩
    congr 1
    · rw [← act_mul, inv_mul_cancel, act_one]
    · exact Bool.xor_self b

lemma derivedSeries_le (n : ℕ) :
    ∀ x ∈ Subgroup.derivedSeries F2Semi (n + 1), x.snd = false ∧
      x.fst ∈ Subgroup.derivedSeries (FreeGroup (Fin 2)) n := by
  induction n with
  | zero =>
    intro x hx
    let K0 : Subgroup F2Semi :=
      { carrier := {y : F2Semi | y.snd = false}
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb => by
          change xor a.snd b.snd = false
          rw [ha, hb]; rfl
        inv_mem' := fun {a} ha => ha }
    have hle : Subgroup.derivedSeries F2Semi 1 ≤ K0 := by
      rw [Subgroup.derivedSeries_one, _root_.commutator_def, Subgroup.commutator_le]
      intro a _ b _
      change xor (xor (xor a.snd b.snd) a.snd) b.snd = false
      cases a.snd <;> cases b.snd <;> rfl
    exact ⟨hle hx, Subgroup.mem_top _⟩
  | succ n ih =>
    let K : Subgroup F2Semi :=
      { carrier := {y : F2Semi | y.snd = false ∧
          y.fst ∈ Subgroup.derivedSeries (FreeGroup (Fin 2)) (n + 1)}
        one_mem' := ⟨rfl, Subgroup.one_mem _⟩
        mul_mem' := fun {a b} ha hb => by
          refine ⟨?_, ?_⟩
          · change xor a.snd b.snd = false; rw [ha.1, hb.1]; rfl
          · change a.fst * act a.snd b.fst ∈ _; rw [ha.1,
                act_false]; exact Subgroup.mul_mem _ ha.2 hb.2
        inv_mem' := fun {a} ha => by
          refine ⟨ha.1, ?_⟩
          change act a.snd a.fst⁻¹ ∈ _; rw [ha.1, act_false]; exact Subgroup.inv_mem _ ha.2 }
    have hle : Subgroup.derivedSeries F2Semi (n + 2) ≤ K := by
      rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
      intro a ha b hb
      obtain ⟨ha2, ha1⟩ := ih a ha
      obtain ⟨hb2, hb1⟩ := ih b hb
      refine ⟨?_, ?_⟩
      · change xor (xor (xor a.snd b.snd) a.snd) b.snd = false; rw [ha2, hb2]; rfl
      · have hcomm : (⁅a, b⁆ : F2Semi).fst = ⁅a.fst, b.fst⁆ := by
          rcases a with ⟨au, ab⟩
          rcases b with ⟨bu, bb⟩
          simp only at ha2 hb2
          subst ha2; subst hb2
          change (au * act false bu) * act (xor false false) (act false au⁻¹) *
            act (xor (xor false false) false) (act false bu⁻¹) = ⁅au, bu⁆
          simp [act_false, commutatorElement_def]
        rw [hcomm, Subgroup.derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha1 hb1
    exact fun x hx => hle hx

lemma derivedOmega_eq_bot : derivedOmega F2Semi = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  have h1 : x.snd = false := (derivedSeries_le 0 x (Subgroup.mem_iInf.1 hx 1)).1
  have h2 : x.fst ∈ derivedOmega (FreeGroup (Fin 2)) :=
    Subgroup.mem_iInf.2 fun n => (derivedSeries_le n x (Subgroup.mem_iInf.1 hx (n + 1))).2
  rw [derivedOmega_freeGroup_fin2, Subgroup.mem_bot] at h2
  rcases x with ⟨u, b⟩
  simp only at h1 h2
  subst h1; subst h2
  rfl

end F2Semi

/-- The relator `a²` of `Q = ⟨a, t | a² = 1⟩ ≅ C₂ * ℤ`. -/
def aSqRelator : FreeGroup (Fin 2) := (FreeGroup.of 0) ^ (2 : ℕ)

/-- Embedding `Q = ⟨a, t | a² = 1⟩ → F₂ ⋊ C₂`. -/
def toF2Semi : OneRelatorGroup aSqRelator →* F2Semi :=
  PresentedGroup.toGroup
    (f := fun i : Fin 2 => if i = 0 then (⟨1, true⟩ : F2Semi) else ⟨FreeGroup.of 0, false⟩)
    (by
      intro r hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      simp only [aSqRelator, map_pow, FreeGroup.lift_apply_of, ↓reduceIte]
      change (⟨1 * F2Semi.act true 1, xor true true⟩ : F2Semi) = ⟨1, false⟩
      simp [F2Semi.act_one])

/-- Send the free generators to `t` and its conjugate by the involution `a`. -/
def etaF2 : FreeGroup (Fin 2) →* OneRelatorGroup aSqRelator :=
  FreeGroup.lift (fun i : Fin 2 =>
    if i = 0 then PresentedGroup.of 1
    else PresentedGroup.of 0 * PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹)

lemma aSq_of0_mul :
    (PresentedGroup.of 0 : OneRelatorGroup aSqRelator) * PresentedGroup.of 0 = 1 := by
  have h := PresentedGroup.one_of_mem (Set.mem_singleton aSqRelator)
  rw [aSqRelator, sq, map_mul] at h
  exact h

lemma aSq_of0_inv :
    (PresentedGroup.of 0 : OneRelatorGroup aSqRelator)⁻¹ = PresentedGroup.of 0 :=
  inv_eq_of_mul_eq_one_right aSq_of0_mul

lemma etaF2_conj (u : FreeGroup (Fin 2)) :
    PresentedGroup.of 0 * etaF2 u * (PresentedGroup.of 0)⁻¹ = etaF2 (swapF2 u) := by
  let c : OneRelatorGroup aSqRelator →* OneRelatorGroup aSqRelator :=
    (MulAut.conj (PresentedGroup.of 0 : OneRelatorGroup aSqRelator)).toMonoidHom
  have h : c.comp etaF2 = etaF2.comp swapF2 := by
    apply FreeGroup.ext_hom
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp [c, etaF2, swapF2]
    · simp only [MonoidHom.comp_apply, c, etaF2, swapF2, FreeGroup.lift_apply_of,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Fin.reduceEq, ↓reduceIte, aSq_of0_inv]
      rw [← mul_assoc, ← mul_assoc, aSq_of0_mul, one_mul, mul_assoc, aSq_of0_mul, mul_one]
  exact DFunLike.congr_fun h u

/-- Left inverse `F₂ ⋊ C₂ → Q`. -/
def fromF2Semi : F2Semi →* OneRelatorGroup aSqRelator where
  toFun x := etaF2 x.fst * (if x.snd then PresentedGroup.of 0 else 1)
  map_one' := by
    change etaF2 1 * (if false then PresentedGroup.of 0 else 1) = 1
    simp
  map_mul' x y := by
    rcases x with ⟨u, bx⟩
    rcases y with ⟨v, by_⟩
    change etaF2 (u * F2Semi.act bx v) * (if xor bx by_ then PresentedGroup.of 0 else 1) =
      (etaF2 u * (if bx then PresentedGroup.of 0 else 1)) *
      (etaF2 v * (if by_ then PresentedGroup.of 0 else 1))
    cases bx <;> cases by_
    · simp [F2Semi.act_false, map_mul]
    · simp [F2Semi.act_false, map_mul, mul_assoc]
    · simp only [F2Semi.act_true, Bool.xor_false, ↓reduceIte, Bool.false_eq_true, mul_one,
        map_mul, ← etaF2_conj v]
      rw [aSq_of0_inv]
      calc etaF2 u * (PresentedGroup.of 0 * etaF2 v * PresentedGroup.of 0) * PresentedGroup.of 0
          = etaF2 u * PresentedGroup.of 0 * etaF2 v * (PresentedGroup.of 0 * PresentedGroup.of 0) :=
            by
              group
        _ = etaF2 u * PresentedGroup.of 0 * etaF2 v := by rw [aSq_of0_mul, mul_one]
    · simp only [F2Semi.act_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, mul_one,
        map_mul, ← etaF2_conj v]
      rw [aSq_of0_inv]
      group

lemma fromF2Semi_toF2Semi (x : OneRelatorGroup aSqRelator) : fromF2Semi (toF2Semi x) = x := by
  have h : fromF2Semi.comp toF2Semi = MonoidHom.id (OneRelatorGroup aSqRelator) := by
    apply PresentedGroup.ext
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp [fromF2Semi, toF2Semi, etaF2]
    · simp [fromF2Semi, toF2Semi, etaF2]
  exact DFunLike.congr_fun h x

lemma toF2Semi_injective : Function.Injective toF2Semi :=
  Function.LeftInverse.injective fromF2Semi_toF2Semi

lemma derivedSeries_map_le {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    (Subgroup.derivedSeries G n).map f ≤ Subgroup.derivedSeries H n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_le_iff_le_comap,
      Subgroup.commutator_le]
    intro x hx y hy
    change f ⁅x, y⁆ ∈ ⁅Subgroup.derivedSeries H n, Subgroup.derivedSeries H n⁆
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (ih ⟨x, hx, rfl⟩) (ih ⟨y, hy, rfl⟩)

/-- The quotient `Q = ⟨a, t | a² = 1⟩` is residually solvable. This is the quotient argument
in the proof of Theorem 1(ii) of the pinned research note linked in `formalization.yaml`. -/
theorem derivedOmega_c2_free_z : derivedOmega (OneRelatorGroup aSqRelator) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  have hmem : toF2Semi x ∈ derivedOmega F2Semi := by
    rw [derivedOmega, Subgroup.mem_iInf]
    intro n
    have hxn : x ∈ Subgroup.derivedSeries (OneRelatorGroup aSqRelator) n := Subgroup.mem_iInf.1 hx n
    exact derivedSeries_map_le toF2Semi n ⟨x, hxn, rfl⟩
  rw [F2Semi.derivedOmega_eq_bot, Subgroup.mem_bot] at hmem
  exact toF2Semi_injective (hmem.trans (map_one toF2Semi).symm)

end LNB2501C273.SanovResidual
