/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module
public import LeanPool.Kepler.Nli.Certs.LpCompact.Fermat5DCore
public import LeanPool.Kepler.Nli.Engines.FermatPoly.Sound

/-!
# Fermat5DSound

Kepler.Nli.LpCompact.Fermat5DSound — Soundness of `Fermat5DCore` (`ZP5`/`S5`).
Lifts `S5` polynomials into `S6` via the innermost-singleton embedding `embS5 : S5 → S6`
(`v ↦ [v]`), reusing `FermatPoly.SoundPoly` and `FermatPoly.SoundBound` directly
without modifying `FermatPoly/Sound*.lean`.
Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section
namespace Kepler.Nli.LpCompact.Fermat5D
open OxI
open Kepler.Text
open Kepler.Nli.Kc (rho_eq)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrVal_le qrVal_lt vec6 boxSplitLeft
  boxSplitRight)
open Kepler.Nli.Engines.LpCompact (uy2Core uy2Target mPolyCore mpPolyCore mem_qConst1 qrToQ_eq_real)
open Kepler.Nli.Engines.FermatPoly
/-! ## 1. `ZP5` Slice Evaluation & `S5 → S6` Embedding -/
/-- Embed a integer coefficient as a constant univariate polynomial. -/
def embZ1 (k : Int) : ZP1 := [k]
/-- Embed the 1-variable coefficient array into 2 variables with zero degree in the added
coordinate. -/
def embZ5_1 : ZP1 → ZP2 := List.map embZ1
/-- Embed the 2-variable coefficient array into 3 variables with zero degree in the added
coordinate. -/
def embZ5_2 : ZP2 → ZP3 := List.map embZ5_1
/-- Embed the 3-variable coefficient array into 4 variables with zero degree in the added
coordinate. -/
def embZ5At3 : ZP3 → ZP4 := List.map embZ5_2
/-- Embed the 4-variable coefficient array into 5 variables with zero degree in the added
coordinate. -/
def embZ5At4 : ZP4 → ZP5 := List.map embZ5At3
/-- Embed the 5-variable coefficient array into 6 variables with zero degree in the added
coordinate. -/
def embZ5 : ZP5 → ZP6 := List.map embZ5At4
/-- Embed a packed signed coefficient as a constant univariate polynomial. -/
def embS1 (v : SN) : S1 := [v]
/-- Embed the 1-variable coefficient array into 2 variables with zero degree in the added
coordinate. -/
def embS5_1 : S1 → S2 := List.map embS1
/-- Embed the 2-variable coefficient array into 3 variables with zero degree in the added
coordinate. -/
def embS5_2 : S2 → S3 := List.map embS5_1
/-- Embed the 3-variable coefficient array into 4 variables with zero degree in the added
coordinate. -/
def embS5At3 : S3 → S4 := List.map embS5_2
/-- Embed the 4-variable coefficient array into 5 variables with zero degree in the added
coordinate. -/
def embS5At4 : S4 → S5 := List.map embS5At3
/-- Embed the 5-variable coefficient array into 6 variables with zero degree in the added
coordinate. -/
def embS5 : S5 → S6 := List.map embS5At4
private theorem evalZ1_emb (k : Int) (x6 : ℝ) : evalZ1 x6 (embZ1 k) = (k : ℝ) := by
  simp [evalZ1, evalL, embZ1]
private theorem evalS1_emb (v : SN) (u5 : ℝ) : evalS1 u5 (embS1 v) = snVal v := by
  simp [evalS1, evalL, embS1]
private theorem evalL_map {α β} (f : α → β) (ev : β → ℝ) (x : ℝ) :
    ∀ xs : List α, evalL ev x (xs.map f) = evalL (fun a => ev (f a)) x xs
  | [] => rfl
  | _ :: xs => by simp only [List.map_cons, evalL, evalL_map f ev x xs]
private theorem evalZ6_embZ5 (x1 x2 x3 x4 x5 x6 : ℝ) (p : ZP5) :
    evalZ6 x1 x2 x3 x4 x5 x6 (embZ5 p) = evalZ5 x1 x2 x3 x4 x5 p := by
  simp only [embZ5, embZ5At4, embZ5At3, embZ5_2, embZ5_1, evalZ6, evalZ5, evalZ4, evalZ3, evalZ2,
    evalL_map, evalZ1_emb]; rfl
private theorem evalAxis5Z1_eq (num den : Int) (maxD : Nat) (hden : den ≠ 0) (p : ZP1)
    (hdeg : den = 1 ∨ p.length ≤ maxD + 1) :
    (evalAxis5Z1 num den maxD p : ℝ) =
      (if den == 1 then (1 : ℝ) else (den : ℝ) ^ maxD) * evalZ1 ((num : ℝ) / (den : ℝ)) p := by
  have haux : ∀ (l : List Int) (acc : Int) (k : Nat), (den = 1 ∨ k + l.length ≤ maxD + 1) →
      ((l.foldl (fun (st : Int × Nat) c =>
        (st.1 + c * (num ^ st.2) * (if den == 1 then 1 else den ^ (maxD - st.2)), st.2 + 1)) (acc,
          k)).1 : ℝ) =
      (acc : ℝ) + (if den == 1 then (1 : ℝ) else (den : ℝ) ^ maxD) * ((num : ℝ) / (den : ℝ)) ^ k *
        evalZ1 ((num : ℝ) / (den : ℝ)) l := by
    intro l
    induction l with
    | nil => intro acc k _; simp [evalZ1, evalL]
    | cons c cs ih =>
      intro acc k hlen
      have hlen' : den = 1 ∨ (k + 1) + cs.length ≤ maxD + 1 := by
        rcases hlen with h1 | h2
        · left; exact h1
        · right; simp at h2; omega
      simp only [List.foldl_cons]
      rw [ih _ (k + 1) hlen']
      have hdenr : (den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hden
      have hterm : ((c * num ^ k * (if den == 1 then 1 else den ^ (maxD - k)) : Int) : ℝ) =
          (if den == 1 then (1 : ℝ) else (den : ℝ) ^ maxD) * ((num : ℝ) / (den : ℝ)) ^ k * (c : ℝ)
            := by
        by_cases h1 : den = 1
        · subst h1; simp; ring
        · have hk : k ≤ maxD := by
            rcases hlen with h | h
            · exact absurd h h1
            · simp at h
              omega
          have hb : (den == 1) = false := beq_eq_false_iff_ne.mpr h1
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          push_cast
          have hpow : (den : ℝ) ^ maxD = (den : ℝ) ^ (maxD - k) * (den : ℝ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk]
          rw [hpow, div_pow]
          field_simp [pow_ne_zero k hdenr]
      push_cast at hterm ⊢; rw [hterm]; simp only [evalZ1, evalL, pow_succ]; ring
  simpa [evalAxis5Z1] using haux p 0 0 (by simpa using hdeg)
private theorem evalZ6_evalAxis5Z (num den : Int) (maxD : Nat) (hden : den ≠ 0) (p : ZP6)
    (hdeg : den = 1 ∨ ∀ a ∈ p, ∀ b ∈ a, ∀ c ∈ b, ∀ d ∈ c, ∀ e ∈ d, e.length ≤ maxD + 1)
    (x1 x2 x3 x4 x5 : ℝ) :
    evalZ5 x1 x2 x3 x4 x5 (evalAxis5Z num den maxD p) =
      (if den == 1 then (1 : ℝ) else (den : ℝ) ^ maxD) * evalZ6 x1 x2 x3 x4 x5 ((num : ℝ) / (den :
        ℝ)) p := by
  have hl : ∀ {α β} (f : α → β) (ev1 : β → ℝ) (ev2 : α → ℝ) (sc : ℝ) (z : ℝ),
      ∀ xs : List α, (∀ a ∈ xs, ev1 (f a) = sc * ev2 a) →
        evalL ev1 z (xs.map f) = sc * evalL ev2 z xs := by
    intro α β f ev1 ev2 sc z xs
    induction xs with
    | nil => intro _; simp [evalL]
    | cons a xs ih =>
      intro h
      simp only [List.map_cons, evalL]; rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))];
        ring
  unfold evalAxis5Z evalAxis5Z5 evalAxis5Z4 evalAxis5Z3 evalAxis5Z2 evalZ6 evalZ5 evalZ4 evalZ3
    evalZ2
  refine hl _ _ _ _ x1 p fun a ha => ?_
  refine hl _ _ _ _ x2 a fun b hb => ?_
  refine hl _ _ _ _ x3 b fun c hc => ?_
  refine hl _ _ _ _ x4 c fun d hd => ?_
  refine hl _ _ _ _ x5 d fun e he => ?_
  exact evalAxis5Z1_eq num den maxD hden e (hdeg.imp id fun h => h a ha b hb c hc d hd e he)
private theorem deg5_zC1 : ∀ a ∈ zC1, ∀ b ∈ a, ∀ c ∈ b, ∀ d ∈ c, ∀ e ∈ d, e.length ≤ 3 := by
  decide +kernel
private theorem deg5_zC2 : ∀ a ∈ zC2, ∀ b ∈ a, ∀ c ∈ b, ∀ d ∈ c, ∀ e ∈ d, e.length ≤ 4 := by
  decide +kernel
private theorem deg5_zC3 : ∀ a ∈ zC3, ∀ b ∈ a, ∀ c ∈ b, ∀ d ∈ c, ∀ e ∈ d, e.length ≤ 4 := by
  decide +kernel
private theorem deg5_zQ0 : ∀ a ∈ zQ0, ∀ b ∈ a, ∀ c ∈ b, ∀ d ∈ c, ∀ e ∈ d, e.length ≤ 3 := by
  decide +kernel
private theorem deg5_zQ1 : ∀ a ∈ zQ1, ∀ b ∈ a, ∀ c ∈ b, ∀ d ∈ c, ∀ e ∈ d, e.length ≤ 5 := by
  decide +kernel
private theorem evalZ5_slice_8 (x1 x2 x3 x4 x5 : ℝ) :
    evalZ5 x1 x2 x3 x4 x5 zC1At8 = evalZ6 x1 x2 x3 x4 x5 8 zC1 ∧
    evalZ5 x1 x2 x3 x4 x5 zC2At8 = evalZ6 x1 x2 x3 x4 x5 8 zC2 ∧
    evalZ5 x1 x2 x3 x4 x5 zC3At8 = evalZ6 x1 x2 x3 x4 x5 8 zC3 ∧
    evalZ5 x1 x2 x3 x4 x5 zQ0At8 = evalZ6 x1 x2 x3 x4 x5 8 zQ0 ∧
    evalZ5 x1 x2 x3 x4 x5 zQ1At8 = evalZ6 x1 x2 x3 x4 x5 8 zQ1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := evalZ6_evalAxis5Z 8 1 0 (by decide) zC1 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zC1_8_eq] at h
    simpa using h
  · have h := evalZ6_evalAxis5Z 8 1 0 (by decide) zC2 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zC2_8_eq] at h
    simpa using h
  · have h := evalZ6_evalAxis5Z 8 1 0 (by decide) zC3 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zC3_8_eq] at h
    simpa using h
  · have h := evalZ6_evalAxis5Z 8 1 0 (by decide) zQ0 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zQ0_8_eq] at h
    simpa using h
  · have h := evalZ6_evalAxis5Z 8 1 0 (by decide) zQ1 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zQ1_8_eq] at h
    simpa using h
private theorem evalZ5_slice_9 (x1 x2 x3 x4 x5 : ℝ) :
    evalZ5 x1 x2 x3 x4 x5 zC1At9 = evalZ6 x1 x2 x3 x4 x5 9 zC1 ∧
    evalZ5 x1 x2 x3 x4 x5 zC2At9 = evalZ6 x1 x2 x3 x4 x5 9 zC2 ∧
    evalZ5 x1 x2 x3 x4 x5 zC3At9 = evalZ6 x1 x2 x3 x4 x5 9 zC3 ∧
    evalZ5 x1 x2 x3 x4 x5 zQ0At9 = evalZ6 x1 x2 x3 x4 x5 9 zQ0 ∧
    evalZ5 x1 x2 x3 x4 x5 zQ1At9 = evalZ6 x1 x2 x3 x4 x5 9 zQ1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := evalZ6_evalAxis5Z 9 1 0 (by decide) zC1 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zC1_9_eq] at h
    simpa using h
  · have h := evalZ6_evalAxis5Z 9 1 0 (by decide) zC2 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zC2_9_eq] at h
    simpa using h
  · have h := evalZ6_evalAxis5Z 9 1 0 (by decide) zC3 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zC3_9_eq] at h
    simpa using h
  · have h := evalZ6_evalAxis5Z 9 1 0 (by decide) zQ0 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zQ0_9_eq] at h
    simpa using h
  · have h := evalZ6_evalAxis5Z 9 1 0 (by decide) zQ1 (Or.inl rfl) x1 x2 x3 x4 x5
    rw [zQ1_9_eq] at h
    simpa using h
private theorem evalZ5_slice_252 (x1 x2 x3 x4 x5 : ℝ) :
    (s625_2 : ℝ) * evalZ5 x1 x2 x3 x4 x5 zC1At252 = (s625At4N : ℝ) * evalZ6 x1 x2 x3 x4 x5 (3969 /
      625) zC1 ∧
    (s625_1 : ℝ) * evalZ5 x1 x2 x3 x4 x5 zC2At252 = (s625At4N : ℝ) * evalZ6 x1 x2 x3 x4 x5 (3969 /
      625) zC2 ∧
    (s625_1 : ℝ) * evalZ5 x1 x2 x3 x4 x5 zC3At252 = (s625At4N : ℝ) * evalZ6 x1 x2 x3 x4 x5 (3969 /
      625) zC3 ∧
    (s625_2 : ℝ) * evalZ5 x1 x2 x3 x4 x5 zQ0At252 = (s625At4N : ℝ) * evalZ6 x1 x2 x3 x4 x5 (3969 /
      625) zQ0 ∧
    evalZ5 x1 x2 x3 x4 x5 zQ1At252 = (s625At4N : ℝ) * evalZ6 x1 x2 x3 x4 x5 (3969 / 625) zQ1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := evalZ6_evalAxis5Z 3969 625 2 (by decide) zC1 (Or.inr deg5_zC1) x1 x2 x3 x4 x5; rw
    [zC1_252_eq] at h; push_cast at h; rw [h]; norm_num [s625_2, s625At4N]; ring
  · have h := evalZ6_evalAxis5Z 3969 625 3 (by decide) zC2 (Or.inr deg5_zC2) x1 x2 x3 x4 x5; rw
    [zC2_252_eq] at h; push_cast at h; rw [h]; norm_num [s625_1, s625At4N]; ring
  · have h := evalZ6_evalAxis5Z 3969 625 3 (by decide) zC3 (Or.inr deg5_zC3) x1 x2 x3 x4 x5; rw
    [zC3_252_eq] at h; push_cast at h; rw [h]; norm_num [s625_1, s625At4N]; ring
  · have h := evalZ6_evalAxis5Z 3969 625 2 (by decide) zQ0 (Or.inr deg5_zQ0) x1 x2 x3 x4 x5; rw
    [zQ0_252_eq] at h; push_cast at h; rw [h]; norm_num [s625_2, s625At4N]; ring
  · have h := evalZ6_evalAxis5Z 3969 625 4 (by decide) zQ1 (Or.inr deg5_zQ1) x1 x2 x3 x4 x5; rw
    [zQ1_252_eq] at h; push_cast at h; rw [h]; norm_num [s625At4N]
/-! ## 2. Exact `embS5` Homomorphisms onto `FermatPoly.Core` (`S6`) -/
private theorem shift48_eq_div' (m : Nat) : Nat.shiftRight m 48 = Nat.div m pS48N :=
  Nat.shiftRight_eq_div_pow m 48
private theorem snAddK_eq' : snAddK = snAdd := by
  funext x y; cases x <;> cases y <;> simp only [snAddK, snAdd]
  · cases Nat.ble _ _ <;> rfl
  · cases Nat.ble _ _ <;> rfl
private theorem snMulCK_eq' (c : Nat) : snMulCK c = snMulC c := by
  funext s; cases s with
  | pos m =>
    change SN.pos (Nat.shiftRight (Nat.mul m c) 48) = SN.pos (Nat.div (Nat.mul m c) pS48N)
    rw [shift48_eq_div']
  | neg m =>
    change SN.neg (Nat.shiftRight (Nat.mul m c) 48) = SN.neg (Nat.div (Nat.mul m c) pS48N)
    rw [shift48_eq_div']
private theorem snMulIntK_eq' : snMulIntK = snMulInt := by
  funext k s; cases k with
  | ofNat m => cases m <;> cases s <;> rfl
  | negSucc m => cases s <;> rfl
private theorem snAbsK_eq' : snAbsK = snAbs := by funext s; cases s <;> rfl
private theorem mulCeil48K_eq' (a b : Nat) : mulCeil48K a b = mulCeil48 a b := shift48_eq_div' _
private theorem mulFl48K_eq' (a b : Nat) : mulFl48K a b = mulFl48 a b := shift48_eq_div' _
private theorem xBound48K_eq' (c w : Nat) : xBound48K c w = xBound48 c w := shift48_eq_div' _
private theorem natMaxK_eq' (a b : Nat) : natMaxK a b = max a b := by
  unfold natMaxK; cases h : Nat.ble a b
  · have hlt : b < a := by
      have : ¬ a ≤ b := fun hle => absurd (Nat.ble_eq.mpr hle) (by rw [h]; decide)
      omega
    change a = max a b; exact (Nat.max_eq_left (Nat.le_of_lt hlt)).symm
  · change b = max a b; exact (Nat.max_eq_right (Nat.ble_eq.mp h)).symm
private theorem addS1K_eq' : addS1K = addS1 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl | cons x xs ih => cases ys with | nil => rfl | cons y ys =>
    change snAddK x y :: addS1K xs ys = snAdd x y :: addS1 xs ys; rw [snAddK_eq', ih]
private theorem addS2K_eq' : addS2K = addS2 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl | cons x xs ih => cases ys with | nil => rfl | cons y ys =>
    change addS1K x y :: addS2K xs ys = addS1 x y :: addS2 xs ys; rw [addS1K_eq', ih]
private theorem addS3K_eq' : addS3K = addS3 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl | cons x xs ih => cases ys with | nil => rfl | cons y ys =>
    change addS2K x y :: addS3K xs ys = addS2 x y :: addS3 xs ys; rw [addS2K_eq', ih]
private theorem addS4K_eq' : addS4K = addS4 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl | cons x xs ih => cases ys with | nil => rfl | cons y ys =>
    change addS3K x y :: addS4K xs ys = addS3 x y :: addS4 xs ys; rw [addS3K_eq', ih]
private theorem addS5K_eq' : addS5K = addS5 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl | cons x xs ih => cases ys with | nil => rfl | cons y ys =>
    change addS4K x y :: addS5K xs ys = addS4 x y :: addS5 xs ys; rw [addS4K_eq', ih]
private theorem embS5_1_add (a b : S1) : embS5_1 (addS1 a b) = addS2 (embS5_1 a) (embS5_1 b) := by
  induction a generalizing b with
  | nil => rfl | cons x xs ih => cases b with | nil => rfl | cons y ys =>
    change [snAdd x y] :: embS5_1 (addS1 xs ys) = [snAdd x y] :: addS2 (embS5_1 xs) (embS5_1 ys); rw
      [ih]
private theorem embS5_2_add (a b : S2) : embS5_2 (addS2 a b) = addS3 (embS5_2 a) (embS5_2 b) := by
  induction a generalizing b with
  | nil => rfl | cons x xs ih => cases b with | nil => rfl | cons y ys =>
    change embS5_1 (addS1 x y) :: embS5_2 (addS2 xs ys) = addS2 (embS5_1 x) (embS5_1 y) :: addS3
      (embS5_2 xs) (embS5_2 ys); rw [embS5_1_add, ih]
private theorem embS5_3_add (a b : S3) : embS5At3 (addS3 a b) =
    addS4 (embS5At3 a) (embS5At3 b) := by
  induction a generalizing b with
  | nil => rfl | cons x xs ih => cases b with | nil => rfl | cons y ys =>
    change embS5_2 (addS2 x y) :: embS5At3 (addS3 xs ys) = addS3 (embS5_2 x) (embS5_2 y) :: addS4
      (embS5At3 xs) (embS5At3 ys); rw [embS5_2_add, ih]
private theorem embS5_4_add (a b : S4) : embS5At4 (addS4 a b) =
    addS5 (embS5At4 a) (embS5At4 b) := by
  induction a generalizing b with
  | nil => rfl | cons x xs ih => cases b with | nil => rfl | cons y ys =>
    change embS5At3 (addS3 x y) :: embS5At4 (addS4 xs ys) = addS4 (embS5At3 x) (embS5At3 y) :: addS5
      (embS5At4 xs) (embS5At4 ys); rw [embS5_3_add, ih]
private theorem embS5_add (a b : S5) : embS5 (addS5K a b) = addS6 (embS5 a) (embS5 b) := by
  rw [addS5K_eq']; induction a generalizing b with
  | nil => rfl | cons x xs ih => cases b with | nil => rfl | cons y ys =>
    change embS5At4 (addS4 x y) :: embS5 (addS5 xs ys) = addS5 (embS5At4 x) (embS5At4 y) :: addS6
      (embS5 xs) (embS5 ys); rw [embS5_4_add, ih]
private theorem embS5_scZS (s : SN) (p : ZP5) : embS5 (scZS5K s p) = scZS6 s (embZ5 p) := by
  have h1 : ∀ q : ZP1, embS5_1 (scZS1K s q) = scZS2 s (embZ5_1 q) := by
    intro q; induction q with | nil => rfl | cons k ks ih =>
      change [snMulIntK k s] :: embS5_1 (scZS1K s ks) = [snMulInt k s] :: scZS2 s (embZ5_1 ks); rw
        [snMulIntK_eq', ih]
  have h2 : ∀ q : ZP2, embS5_2 (scZS2K s q) = scZS3 s (embZ5_2 q) := by
    intro q; induction q with | nil => rfl | cons a as ih =>
      change embS5_1 (scZS1K s a) :: embS5_2 (scZS2K s as) = scZS2 s (embZ5_1 a) :: scZS3 s (embZ5_2
        as); rw [h1, ih]
  have h3 : ∀ q : ZP3, embS5At3 (scZS3K s q) = scZS4 s (embZ5At3 q) := by
    intro q; induction q with | nil => rfl | cons a as ih =>
      change embS5_2 (scZS2K s a) :: embS5At3 (scZS3K s as) =
        scZS3 s (embZ5_2 a) :: scZS4 s (embZ5At3
        as); rw [h2, ih]
  have h4 : ∀ q : ZP4, embS5At4 (scZS4K s q) = scZS5 s (embZ5At4 q) := by
    intro q; induction q with | nil => rfl | cons a as ih =>
      change embS5At3 (scZS3K s a) :: embS5At4 (scZS4K s as) =
        scZS4 s (embZ5At3 a) :: scZS5 s (embZ5At4
        as); rw [h3, ih]
  induction p with | nil => rfl | cons a as ih =>
    change embS5At4 (scZS4K s a) :: embS5 (scZS5K s as) = scZS5 s (embZ5At4 a) :: scZS6 s (embZ5 as)
    rw [h4, ih]
private theorem embS5_mulLinZS0 (a b : SN) (p : ZP5) :
    embS5 (mulLinZS0At5K a b p) = mulLinZS0 a b (embZ5 p) := by
  unfold mulLinZS0At5K mulLinZS0; rw [embS5_add, embS5_scZS]; change addS6 _ ([] :: embS5 (scZS5K b
    p)) = _; rw [embS5_scZS]
private theorem embS5_addSh1 (x y : S5) : embS5 (addSh2AuxK x y) = addSh1 (embS5 x) (embS5 y) := by
  induction x generalizing y with
  | nil =>
    induction y with | nil => rfl | cons p4 ps ih =>
      change ([] :: embS5At4 p4) :: embS5 (List.rec [] (fun p4 _ ih =>
        ([] :: p4) :: ih) ps) = ([] ::
        embS5At4 p4) :: addSh1 [] (embS5 ps)
      exact congrArg (List.cons ([] :: embS5At4 p4)) ih
  | cons p4 ps ih =>
    cases y with
    | nil => rfl
    | cons q4 qs =>
      change embS5At4 (addS4K p4 ([] :: q4)) :: embS5 (addSh2AuxK ps qs) =
        addS5 (embS5At4 p4) ([] ::
        embS5At4 q4) :: addSh1 (embS5 ps) (embS5 qs)
      rw [addS4K_eq', embS5_4_add, ih]; rfl
private theorem embS5_addSh2 (x y : S5) : embS5 (addSh2At5K x y) = addSh2 (embS5 x) (embS5 y) := by
  have haux : ∀ u v : S4, embS5At4 (addSh2At5AuxK u v) = addSh2Aux (embS5At4 u) (embS5At4 v) := by
    intro u v; induction u generalizing v with
    | nil =>
      induction v with | nil => rfl | cons p3 ps ih =>
        change ([] :: embS5At3 p3) :: embS5At4 (List.rec [] (fun p3 _ ih => ([] :: p3) :: ih) ps) =
          ([] :: embS5At3 p3) :: addSh2Aux [] (embS5At4 ps)
        exact congrArg (List.cons ([] :: embS5At3 p3)) ih
    | cons p3 ps ih =>
      cases v with
      | nil => rfl
      | cons q3 qs =>
        change embS5At3 (addS3K p3 ([] :: q3)) :: embS5At4 (addSh2At5AuxK ps qs) =
          addS4 (embS5At3 p3)
          ([] :: embS5At3 q3) :: addSh2Aux (embS5At4 ps) (embS5At4 qs)
        rw [addS3K_eq', embS5_3_add, ih]; rfl
  induction x generalizing y with
  | nil =>
    induction y with | nil => rfl | cons p4 ps ih =>
      have hm : ∀ q4 : S4, embS5At4 (List.rec [] (fun p3 _ ih3 => ([] :: p3) :: ih3) q4) = (embS5At4
        q4).map (fun r4 => [] :: r4) := by
        intro q4; induction q4 with | nil => rfl | cons p3 p3s ih3 =>
          change ([] :: embS5At3 p3) :: embS5At4 (List.rec [] (fun p3 _ ih3 =>
            ([] :: p3) :: ih3) p3s)
            = _
          rw [ih3]; rfl
      change embS5At4 (List.rec [] (fun p3 _ ih3 => ([] :: p3) :: ih3) p4) :: embS5 (List.rec [] _
        ps) = _
      exact congrArg₂ List.cons (hm p4) ih
  | cons p4 ps ih =>
    cases y with
    | nil => rfl
    | cons q4 qs =>
      change embS5At4 (addSh2At5AuxK p4 q4) :: embS5 (addSh2At5K ps qs) = addSh2Aux (embS5At4 p4)
        (embS5At4 q4) :: addSh2 (embS5 ps) (embS5 qs)
      rw [haux, ih]
private theorem embS5_mulLinZS1 (a b : SN) (p : ZP5) :
    embS5 (mulLinZS1At5K a b p) = mulLinZS1 a b (embZ5 p) := by
  unfold mulLinZS1At5K mulLinZS1; rw [embS5_addSh1, embS5_scZS, embS5_scZS]
private theorem embS5_mulLinZS2 (a b : SN) (p : ZP5) :
    embS5 (mulLinZS2At5K a b p) = mulLinZS2 a b (embZ5 p) := by
  unfold mulLinZS2At5K mulLinZS2; rw [embS5_addSh2, embS5_scZS, embS5_scZS]
private theorem embS5_1_mapSc (c : Nat) (x : S1) : embS5_1 (mapSc1K c x) = mapSc2 c (embS5_1 x) :=
  by
  induction x with | nil => rfl | cons v vs ih =>
    change [snMulCK c v] :: embS5_1 (mapSc1K c vs) = [snMulC c v] :: mapSc2 c (embS5_1 vs); rw
      [snMulCK_eq', ih]
private theorem embS5_1_addSc (c : Nat) (x y : S1) : embS5_1 (addSc1K c x y) = addSc2 c (embS5_1 x)
  (embS5_1 y) := by
  induction x generalizing y with
  | nil => exact embS5_1_mapSc c y
  | cons v vs ih => cases y with | nil => rfl | cons w ws =>
    change [snAddK v (snMulCK c w)] :: embS5_1 (addSc1K c vs ws) = [snAdd v (snMulC c w)] :: addSc2
      c (embS5_1 vs) (embS5_1 ws)
    rw [snAddK_eq', snMulCK_eq', ih]
private theorem embS5_2_addSc (c : Nat) (x y : S2) : embS5_2 (addSc2K c x y) = addSc3 c (embS5_2 x)
  (embS5_2 y) := by
  induction x generalizing y with
  | nil => induction y with | nil => rfl | cons a as ih =>
      exact congrArg₂ List.cons (embS5_1_mapSc c a) ih
  | cons a as ih => cases y with | nil => rfl | cons b bs =>
      change embS5_1 (addSc1K c a b) :: embS5_2 (addSc2K c as bs) = addSc2 c (embS5_1 a) (embS5_1 b)
        :: addSc3 c (embS5_2 as) (embS5_2 bs); rw [embS5_1_addSc, ih]
private theorem embS5_3_addSc (c : Nat) (x y : S3) : embS5At3 (addSc3K c x y) =
    addSc4 c (embS5At3 x)
  (embS5At3 y) := by
  induction x generalizing y with
  | nil => induction y with | nil => rfl | cons a as ih =>
      have hm : ∀ q : S2, embS5_2 (mapSc2K c q) = mapSc3 c (embS5_2 q) := by
        intro q; induction q with | nil => rfl | cons u us ihu =>
          change embS5_1 (mapSc1K c u) :: embS5_2 (mapSc2K c us) = mapSc2 c (embS5_1 u) :: mapSc3 c
            (embS5_2 us); rw [embS5_1_mapSc, ihu]
      exact congrArg₂ List.cons (hm a) ih
  | cons a as ih => cases y with | nil => rfl | cons b bs =>
      change embS5_2 (addSc2K c a b) :: embS5At3 (addSc3K c as bs) =
        addSc3 c (embS5_2 a) (embS5_2 b)
        :: addSc4 c (embS5At3 as) (embS5At3 bs); rw [embS5_2_addSc, ih]
private theorem embS5_4_addSc (c : Nat) (x y : S4) : embS5At4 (addSc4K c x y) =
    addSc5 c (embS5At4 x)
  (embS5At4 y) := by
  induction x generalizing y with
  | nil => induction y with | nil => rfl | cons a as ih =>
      have hm : ∀ q : S3, embS5At3 (mapSc3K c q) = mapSc4 c (embS5At3 q) := by
        intro q; induction q with | nil => rfl | cons u us ihu =>
          have hm2 : ∀ r : S2, embS5_2 (mapSc2K c r) = mapSc3 c (embS5_2 r) := by
            intro r; induction r with | nil => rfl | cons w ws ihw =>
              change embS5_1 (mapSc1K c w) :: embS5_2 (mapSc2K c ws) = mapSc2 c (embS5_1 w) ::
                mapSc3 c (embS5_2 ws); rw [embS5_1_mapSc, ihw]
          change embS5_2 (mapSc2K c u) :: embS5At3 (mapSc3K c us) = mapSc3 c (embS5_2 u) :: mapSc4 c
            (embS5At3 us); rw [hm2, ihu]
      exact congrArg₂ List.cons (hm a) ih
  | cons a as ih => cases y with | nil => rfl | cons b bs =>
      change embS5At3 (addSc3K c a b) :: embS5At4 (addSc4K c as bs) =
        addSc4 c (embS5At3 a) (embS5At3 b)
        :: addSc5 c (embS5At4 as) (embS5At4 bs); rw [embS5_3_addSc, ih]
private theorem embS5_mulLinS2 (a b : Nat) (p : S5) : embS5 (mulLinS2At5K a b p) = mulLinS3 a b
  (embS5 p) := by
  have hst : ∀ (prev : S1) (xs : S2), embS5_2 (mulLinS2StepK a b prev xs) = mulLinS3Step a b
    (embS5_1 prev) (embS5_2 xs) := by
    intro prev xs; induction xs generalizing prev with
    | nil => change [embS5_1 (mapSc1K b prev)] = [mapSc2 b (embS5_1 prev)]; rw [embS5_1_mapSc]
    | cons r rs ih =>
      change embS5_1 (addSc1K b (mapSc1K a r) prev) :: embS5_2 (mulLinS2StepK a b r rs) =
        addSc2 b (mapSc2 a (embS5_1 r)) (embS5_1 prev) :: mulLinS3Step a b (embS5_1 r) (embS5_2 rs)
      rw [embS5_1_addSc, embS5_1_mapSc, ih]
  have hax : ∀ xs : S2, embS5_2 (mulLinS2AuxK a b xs) = mulLinS3Aux a b (embS5_2 xs) := by
    intro xs; cases xs with | nil => rfl | cons r rs =>
      change embS5_1 (mapSc1K a r) :: embS5_2 (mulLinS2StepK a b r rs) = mapSc2 a (embS5_1 r) ::
        mulLinS3Step a b (embS5_1 r) (embS5_2 rs)
      rw [embS5_1_mapSc, hst]
  have h3 : ∀ xs : S3, embS5At3 (mulLinS2At3K a b xs) = mulLinS3At4 a b (embS5At3 xs) := by
    intro xs; induction xs with | nil => rfl | cons q qs ih =>
      change embS5_2 (mulLinS2AuxK a b q) :: embS5At3 (mulLinS2At3K a b qs) =
        mulLinS3Aux a b (embS5_2
        q) :: mulLinS3At4 a b (embS5At3 qs); rw [hax, ih]
  have h4 : ∀ xs : S4, embS5At4 (mulLinS2At4K a b xs) = mulLinS3At5 a b (embS5At4 xs) := by
    intro xs; induction xs with | nil => rfl | cons q qs ih =>
      change embS5At3 (mulLinS2At3K a b q) :: embS5At4 (mulLinS2At4K a b qs) =
        mulLinS3At4 a b (embS5At3
        q) :: mulLinS3At5 a b (embS5At4 qs); rw [h3, ih]
  induction p with | nil => rfl | cons q qs ih =>
    change embS5At4 (mulLinS2At4K a b q) :: embS5 (mulLinS2At5K a b qs) =
      mulLinS3At5 a b (embS5At4 q) ::
      mulLinS3 a b (embS5 qs); rw [h4, ih]
private theorem embS5_sh1 (c : Nat) (x : S1) : embS5_1 (sh1TK c x) = sh2T c (embS5_1 x) := by
  have hst : ∀ (prev : SN) (xs : S1), embS5_1 (sh1StepK c prev xs) = sh2Step c [prev] (embS5_1 xs)
    := by
    intro prev xs; induction xs generalizing prev with
    | nil => rfl | cons r rs ih =>
      change [snAddK prev (snMulCK c r)] :: embS5_1 (sh1StepK c r rs) = [snAdd prev (snMulC c r)] ::
        sh2Step c [r] (embS5_1 rs)
      rw [snAddK_eq', snMulCK_eq', ih]
  induction x with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change embS5_1 (sh1StepK c a (sh1TK c (b :: qs2))) = _
      rw [hst, ih]; cases qs2 <;> rfl
private theorem embS5_eval1 (c : Nat) (x : S1) : List.casesOn x ([] : S1) (fun _ _ => [eval1TK c x])
  = eval2T c (embS5_1 x) := by
  induction x with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change [snAddK a (snMulCK c (eval1TK c (b :: qs2)))] = addSc1 c [a] (eval2T c (embS5_1 (b ::
        qs2)))
      rw [snAddK_eq', snMulCK_eq', ← ih]; rfl
private theorem embS5_sh2 (c : Nat) (x : S2) : embS5_2 (sh2TK c x) = sh3T c (embS5_2 x) := by
  have hst : ∀ (prev : S1) (xs : S2), embS5_2 (sh2StepK c prev xs) = sh3Step c (embS5_1 prev)
    (embS5_2 xs) := by
    intro prev xs; induction xs generalizing prev with
    | nil => rfl | cons r rs ih =>
      change embS5_1 (addSc1K c prev r) :: embS5_2 (sh2StepK c r rs) = addSc2 c (embS5_1 prev)
        (embS5_1 r) :: sh3Step c (embS5_1 r) (embS5_2 rs)
      rw [embS5_1_addSc, ih]
  induction x with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change embS5_2 (sh2StepK c a (sh2TK c (b :: qs2))) = _
      rw [hst, ih]; cases qs2 <;> rfl
private theorem embS5_sh3 (c : Nat) (x : S3) : embS5At3 (sh3TK c x) = sh4T c (embS5At3 x) := by
  have hst : ∀ (prev : S2) (xs : S3), embS5At3 (sh3StepK c prev xs) = sh4Step c (embS5_2 prev)
    (embS5At3 xs) := by
    intro prev xs; induction xs generalizing prev with
    | nil => rfl | cons r rs ih =>
      change embS5_2 (addSc2K c prev r) :: embS5At3 (sh3StepK c r rs) = addSc3 c (embS5_2 prev)
        (embS5_2 r) :: sh4Step c (embS5_2 r) (embS5At3 rs)
      rw [embS5_2_addSc, ih]
  induction x with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change embS5At3 (sh3StepK c a (sh3TK c (b :: qs2))) = _
      rw [hst, ih]; cases qs2 <;> rfl
private theorem embS5_sh4 (c : Nat) (x : S4) : embS5At4 (sh4TK c x) = sh5T c (embS5At4 x) := by
  have hst : ∀ (prev : S3) (xs : S4), embS5At4 (sh4StepK c prev xs) = sh5Step c (embS5At3 prev)
    (embS5At4 xs) := by
    intro prev xs; induction xs generalizing prev with
    | nil => rfl | cons r rs ih =>
      change embS5At3 (addSc3K c prev r) :: embS5At4 (sh4StepK c r rs) = addSc4 c (embS5At3 prev)
        (embS5At3 r) :: sh5Step c (embS5At3 r) (embS5At4 rs)
      rw [embS5_3_addSc, ih]
  induction x with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change embS5At4 (sh4StepK c a (sh4TK c (b :: qs2))) = _
      rw [hst, ih]; cases qs2 <;> rfl
private theorem embS5_sh5 (c : Nat) (x : S5) : embS5 (sh5TK c x) = sh6T c (embS5 x) := by
  have hst : ∀ (prev : S4) (xs : S5), embS5 (sh5StepK c prev xs) = sh6Step c (embS5At4 prev) (embS5
    xs) := by
    intro prev xs; induction xs generalizing prev with
    | nil => rfl | cons r rs ih =>
      change embS5At4 (addSc4K c prev r) :: embS5 (sh5StepK c r rs) = addSc5 c (embS5At4 prev)
        (embS5At4 r) :: sh6Step c (embS5At4 r) (embS5 rs)
      rw [embS5_4_addSc, ih]
  induction x with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change embS5 (sh5StepK c a (sh5TK c (b :: qs2))) = _
      rw [hst, ih]; cases qs2 <;> rfl
private theorem embS5_shift5DK (c0 c1 c2 c3 c4 w4 : Nat) (p : S5) :
    embS5 (shift5DK c0 c1 c2 c3 c4 w4 p) = shift5Only c0 c1 c2 c3 c4 w4 (embS5 p) := by
  have hax_eq : ∀ q : S2, (if Nat.beq w4 0 = true then embS5_2 (mapEval1At2K c4 q) else embS5_2
    (mapSh1Only2K c4 q)) = mapSh2At3 c4 w4 (embS5_2 q) := by
    intro q; cases hw : Nat.beq w4 0 with
    | false =>
      induction q with | nil => rfl | cons a as ih =>
        change embS5_1 (sh1TK c4 a) :: embS5_2 (mapSh1Only2K c4 as) = sh2Axis c4 w4 (embS5_1 a) ::
          mapSh2At3 c4 w4 (embS5_2 as)
        simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢; rw [embS5_sh1, ih]; simp [sh2Axis, hw]
    | true =>
      induction q with | nil => rfl | cons a as ih =>
        change embS5_1 (List.casesOn a [] (fun _ _ => [eval1TK c4 a])) :: embS5_2 (mapEval1At2K c4
          as) = sh2Axis c4 w4 (embS5_1 a) :: mapSh2At3 c4 w4 (embS5_2 as)
        simp only [↓reduceIte] at ih ⊢; rw [ih]; cases a with
        | nil => simp [sh2Axis, hw, embS5_1]
        | cons v vs =>
          have hev := embS5_eval1 c4 (v :: vs)
          simp only [embS5_1, embS1, List.map_cons, List.map_nil, sh2Axis, hw, ↓reduceIte] at hev ⊢
          rw [← hev]
  have h1_3 : ∀ q : S3, embS5At3 (mapSh2Only3K c3 (Bool.casesOn (Nat.beq w4 0) (mapSh1Only3K c4 q)
    (mapEval1At3K c4 q))) = mapSh3At4 c3 c4 w4 (embS5At3 q) := by
    cases hw : Nat.beq w4 0
    · intro q; induction q with | nil => rfl | cons a as ih =>
        have ha := hax_eq a; simp only [hw, Bool.false_eq_true, ↓reduceIte] at ha
        exact congrArg₂ List.cons (by rw [embS5_sh2, ha]) ih
    · intro q; induction q with | nil => rfl | cons a as ih =>
        have ha := hax_eq a; simp only [hw, ↓reduceIte] at ha
        exact congrArg₂ List.cons (by rw [embS5_sh2, ha]) ih
  have h1_4 : ∀ q : S4, embS5At4 (mapSh2Only4K c2 c3 (Bool.casesOn (Nat.beq w4 0) (mapSh1Only4K c4
    q) (mapEval1At4K c4 q))) = mapSh4At5 c2 c3 c4 w4 (embS5At4 q) := by
    cases hw : Nat.beq w4 0
    · intro q; induction q with | nil => rfl | cons a as ih =>
        have ha := h1_3 a; simp only [hw] at ha
        exact congrArg₂ List.cons (by rw [embS5_sh3, ha]) ih
    · intro q; induction q with | nil => rfl | cons a as ih =>
        have ha := h1_3 a; simp only [hw] at ha
        exact congrArg₂ List.cons (by rw [embS5_sh3, ha]) ih
  have h1_5 : ∀ q : S5, embS5 (mapSh2Only5K c1 c2 c3 (Bool.casesOn (Nat.beq w4 0) (mapSh1Only5K c4
    q) (mapEval1At5K c4 q))) = mapSh5At6 c1 c2 c3 c4 w4 (embS5 q) := by
    cases hw : Nat.beq w4 0
    · intro q; induction q with | nil => rfl | cons a as ih =>
        have ha := h1_4 a; simp only [hw] at ha
        exact congrArg₂ List.cons (by rw [embS5_sh4, ha]) ih
    · intro q; induction q with | nil => rfl | cons a as ih =>
        have ha := h1_4 a; simp only [hw] at ha
        exact congrArg₂ List.cons (by rw [embS5_sh4, ha]) ih
  unfold shift5DK shift5Only; rw [embS5_sh5, h1_5]
private theorem mapSh1_6_zero_embS5 (p : S5) : mapSh1At6 0 0 (embS5 p) = embS5 p := by
  have h1 : ∀ q : S1, mapSh1_2 0 0 (embS5_1 q) = embS5_1 q := by
    intro q; induction q with | nil => rfl | cons v vs ih =>
      change sh1Axis 0 0 [v] :: mapSh1_2 0 0 (embS5_1 vs) = [v] :: embS5_1 vs; simp [sh1Axis,
        eval1T, ih]
  have h2 : ∀ q : S2, mapSh1At3 0 0 (embS5_2 q) = embS5_2 q := by
    intro q; induction q with | nil => rfl | cons a as ih =>
      change mapSh1_2 0 0 (embS5_1 a) :: mapSh1At3 0 0 (embS5_2 as) = embS5_1 a :: embS5_2 as; rw
        [h1, ih]
  have h3 : ∀ q : S3, mapSh1At4 0 0 (embS5At3 q) = embS5At3 q := by
    intro q; induction q with | nil => rfl | cons a as ih =>
      change mapSh1At3 0 0 (embS5_2 a) :: mapSh1At4 0 0 (embS5At3 as) = embS5_2 a :: embS5At3 as; rw
        [h2, ih]
  have h4 : ∀ q : S4, mapSh1At5 0 0 (embS5At4 q) = embS5At4 q := by
    intro q; induction q with | nil => rfl | cons a as ih =>
      change mapSh1At4 0 0 (embS5At3 a) :: mapSh1At5 0 0 (embS5At4 as) =
        embS5At3 a :: embS5At4 as
      rw [h3, ih]
  induction p with | nil => rfl | cons a as ih =>
    change mapSh1At5 0 0 (embS5At4 a) :: mapSh1At6 0 0 (embS5 as) =
      embS5At4 a :: embS5 as
    rw [h4, ih]
private theorem getSLK_emb {α β : Type} (z1 : α) (z2 : β) (f : α → β) (hf : f z1 = z2) :
    ∀ (n : Nat) (xs : List α), f (getSLK z1 n xs) = getSL z2 n (xs.map f)
  | 0, [] => hf
  | 0, _ :: _ => rfl
  | _ + 1, [] => hf
  | n + 1, _ :: xs => getSLK_emb z1 z2 f hf n xs
private theorem getSLK_eq' {α : Type} (z : α) (n : Nat) (xs : List α) : getSLK z n xs = getSL z n xs
  := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs with | nil => rfl | cons _ xs => exact ih xs
private theorem getCoefS5K_emb (p : S5) (i0 i1 i2 i3 i4 : Nat) :
    getCoefS5K p i0 i1 i2 i3 i4 = getCoefS6 (embS5 p) i0 i1 i2 i3 i4 0 := by
  unfold getCoefS5K getCoefS6 embS5
  rw [← getSLK_emb (α := S4) (β := S5) [] [] embS5At4 rfl i0 p]
  change getSLK sn0 i4 (getSLK [] i3 (getSLK [] i2 (getSLK [] i1 (getSLK [] i0 p)))) =
    getSL sn0 0 (getSL [] i4 (getSL [] i3 (getSL [] i2 (getSL [] i1 ((getSLK [] i0 p).map
      embS5At3)))))
  rw [← getSLK_emb (α := S3) (β := S4) [] [] embS5At3 rfl i1 (getSLK [] i0 p)]
  change getSLK sn0 i4 (getSLK [] i3 (getSLK [] i2 (getSLK [] i1 (getSLK [] i0 p)))) =
    getSL sn0 0 (getSL [] i4 (getSL [] i3 (getSL [] i2 ((getSLK [] i1 (getSLK [] i0 p)).map
      embS5_2))))
  rw [← getSLK_emb (α := S2) (β := S3) [] [] embS5_2 rfl i2 (getSLK [] i1 (getSLK [] i0 p))]
  change getSLK sn0 i4 (getSLK [] i3 (getSLK [] i2 (getSLK [] i1 (getSLK [] i0 p)))) =
    getSL sn0 0 (getSL [] i4 (getSL [] i3 ((getSLK [] i2 (getSLK [] i1 (getSLK [] i0 p))).map
      embS5_1)))
  rw [← getSLK_emb (α := S1) (β := S2) [] [] embS5_1 rfl i3 (getSLK [] i2 (getSLK [] i1 (getSLK []
    i0 p)))]
  have h5 : ∀ (q : S1), getSL sn0 i4 q = getSL sn0 0 (getSL [] i4 (q.map embS1)) := by
    intro q; induction i4 generalizing q with
    | zero => cases q <;> rfl
    | succ n ih => cases q with | nil => rfl | cons _ qs => exact ih qs
  exact (getSLK_eq' sn0 i4 _).trans (h5 _)
private theorem sumW5K_emb (minDeg w0 w1 w2 w3 w4 : Nat) (p : S5) (deg : Nat) (ev curEv : Bool) (wp
  acc : Nat) :
    sumW5K minDeg w0 w1 w2 w3 w4 p deg ev curEv wp acc =
      sumW6 minDeg w0 w1 w2 w3 w4 0 (embS5 p) deg ev curEv wp acc := by
  have h1 : ∀ (q : S1) (d : Nat) (e ce : Bool) (w a : Nat),
      sumW1K minDeg w4 q d e ce w a = sumW2 minDeg w4 0 (embS5_1 q) d e ce w a := by
    intro q; induction q with
    | nil => intros; rfl
    | cons v vs ih =>
      intro d e ce w a
      have hstep : Bool.casesOn (Nat.blt d minDeg)
          (Bool.casesOn (Bool.casesOn e false ce) (Nat.add a (mulCeil48K (snAbsK v) w))
            (SN.casesOn v (fun _ => a) (fun m => Nat.add a (mulCeil48K m w)))) a =
          sumW1 minDeg 0 [v] d (e && ce) true w a := by
        simp only [sumW1, snAbsK_eq', mulCeil48K_eq']
        cases Nat.blt d minDeg <;> cases e <;> cases ce <;> cases v <;> rfl
      cases vs with
      | nil => exact hstep
      | cons u us =>
        change sumW1K minDeg w4 (u :: us) (Nat.add d 1) e (Bool.casesOn ce true false) (mulCeil48K w
          w4) _ = _
        have hnot : Bool.casesOn ce true false = !ce := by cases ce <;> rfl
        rw [hstep, hnot, mulCeil48K_eq', ih]; rfl
  have h2 : ∀ (q : S2) (d : Nat) (e ce : Bool) (w a : Nat),
      sumW2K minDeg w3 w4 q d e ce w a = sumW3 minDeg w3 w4 0 (embS5_2 q) d e ce w a := by
    intro q; induction q with | nil => intros; rfl | cons x xs ih =>
      intro d e ce w a; have hev : Bool.casesOn e false ce = (e && ce) := by cases e <;> rfl
      have hnot : Bool.casesOn ce true false = !ce := by cases ce <;> rfl
      cases xs with
      | nil => change sumW1K _ _ x d _ true w a = _; rw [hev, h1]; rfl
      | cons y ys =>
        change sumW2K _ _ _ (y :: ys) _ _ _ _ _ = _
        rw [hev, hnot, h1, mulCeil48K_eq', ih]
        rfl
  have h3 : ∀ (q : S3) (d : Nat) (e ce : Bool) (w a : Nat),
      sumW3K minDeg w2 w3 w4 q d e ce w a = sumW4 minDeg w2 w3 w4 0 (embS5At3 q) d e ce w a := by
    intro q; induction q with | nil => intros; rfl | cons x xs ih =>
      intro d e ce w a; have hev : Bool.casesOn e false ce = (e && ce) := by cases e <;> rfl
      have hnot : Bool.casesOn ce true false = !ce := by cases ce <;> rfl
      cases xs with
      | nil => change sumW2K _ _ _ x d _ true w a = _; rw [hev, h2]; rfl
      | cons y ys => change sumW3K _ _ _ _ (y :: ys) _ _ _ _ _ = _; rw [hev, hnot, h2,
        mulCeil48K_eq', ih]; rfl
  have h4 : ∀ (q : S4) (d : Nat) (e ce : Bool) (w a : Nat),
      sumW4K minDeg w1 w2 w3 w4 q d e ce w a = sumW5 minDeg w1 w2 w3 w4 0 (embS5At4 q) d e ce w a :=
        by
    intro q; induction q with | nil => intros; rfl | cons x xs ih =>
      intro d e ce w a; have hev : Bool.casesOn e false ce = (e && ce) := by cases e <;> rfl
      have hnot : Bool.casesOn ce true false = !ce := by cases ce <;> rfl
      cases xs with
      | nil => change sumW3K _ _ _ _ x d _ true w a = _; rw [hev, h3]; rfl
      | cons y ys => change sumW4K _ _ _ _ _ (y :: ys) _ _ _ _ _ = _; rw [hev, hnot, h3,
        mulCeil48K_eq', ih]; rfl
  induction p generalizing deg curEv wp acc with | nil => rfl | cons x xs ih =>
    have hev : Bool.casesOn ev false curEv = (ev && curEv) := by cases ev <;> rfl
    have hnot : Bool.casesOn curEv true false = !curEv := by cases curEv <;> rfl
    cases xs with
    | nil => change sumW4K _ _ _ _ _ x deg _ true wp acc = _; rw [hev, h4]; rfl
    | cons y ys => change sumW5K _ _ _ _ _ _ (y :: ys) _ _ _ _ _ = _; rw [hev, hnot, h4,
      mulCeil48K_eq', ih]; rfl
private theorem checkBound0S5K_emb (epsErr w0 w1 w2 w3 w4 : Nat) (p : S5) :
    checkBound0S5K epsErr w0 w1 w2 w3 w4 p = checkBound0S6 epsErr w0 w1 w2 w3 w4 0 (embS5 p) := by
  unfold checkBound0S5K checkBound0S6; rw [getCoefS5K_emb]
  cases getCoefS6 (embS5 p) 0 0 0 0 0 0 with
  | pos a0 => dsimp only; rw [sumW5K_emb]
  | neg _ => rfl
private theorem checkQuadS5K_emb (epsErr w0 w1 w2 w3 w4 : Nat) (p : S5) :
    checkQuadS5K epsErr w0 w1 w2 w3 w4 p = checkQuadS6 epsErr w0 w1 w2 w3 w4 0 (embS5 p) := by
  have hmc0 : ∀ a : Nat, mulCeil48 a 0 = 0 := fun a => by unfold mulCeil48 pS48M1 pS48N; simp
  have h0mc : ∀ b : Nat, mulCeil48 0 b = 0 := fun b => by unfold mulCeil48 pS48M1 pS48N; simp
  have hmf0 : ∀ a : Nat, mulFl48 a 0 = 0 := fun a => by unfold mulFl48 pS48N; exact Nat.zero_div _
  have hq5 : quadCostCoordS6 w0 w1 w2 w3 w4 0 (embS5 p) 5 = 0 := by
    have hw5 : getW6 w0 w1 w2 w3 w4 0 5 = 0 := rfl
    unfold quadCostCoordS6; dsimp only
    rw [hw5, hmc0]
    have hoff0 : (List.finRange 6).foldl (fun acc j =>
        if j == (5 : Fin 6) then acc
        else Nat.add acc (mulCeil48 (snAbs (getHOffS6 (embS5 p) 5 j)) (mulCeil48 0 (getW6 w0 w1 w2
          w3 w4 0 j)))) 0 = 0 := by
      have hr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
      rw [hr]; simp [List.foldl, h0mc, hmc0]
    rw [hoff0]; cases getQDiagS6 (embS5 p) 5 <;> (simp [hmf0, hmc0, iFlDiv]; rfl)
  have hcoord : ∀ i : Fin 5,
      quadCostCoordS5K w0 w1 w2 w3 w4 p i = quadCostCoordS6 w0 w1 w2 w3 w4 0 (embS5 p) ⟨i.val, by
        omega⟩ := by
    intro i
    unfold quadCostCoordS5K quadCostCoordS6
    simp only [snAbsK_eq', mulCeil48K_eq', mulFl48K_eq']
    have hwi : getW5 w0 w1 w2 w3 w4 i = getW6 w0 w1 w2 w3 w4 0 ⟨i.val, by omega⟩ := by fin_cases i
      <;> rfl
    have hgi : getGS5K p i = getGS6 (embS5 p) ⟨i.val, by omega⟩ := by fin_cases i <;> simp [getGS5K,
      getGS6, getCoefS5K_emb]
    have hqi : getQDiagS5K p i = getQDiagS6 (embS5 p) ⟨i.val, by omega⟩ := by fin_cases i <;> simp
      [getQDiagS5K, getQDiagS6, getCoefS5K_emb]
    have hhi : ∀ j : Fin 5, getHOffS5K p i j = getHOffS6 (embS5 p) ⟨i.val, by omega⟩ ⟨j.val, by
      omega⟩ := fun j => by
      simp only [getHOffS5K, getHOffS6, getCoefS5K_emb]
      have hni : (i.val == 5) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hnj : (j.val == 5) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hni, hnj, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hr5 : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
    have hr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    have hoff : (List.finRange 5).foldl (fun acc j =>
        Bool.rec (Nat.add acc (mulCeil48 (snAbs (getHOffS5K p i j)) (mulCeil48 (getW5 w0 w1 w2 w3 w4
          i) (getW5 w0 w1 w2 w3 w4 j)))) acc (j == i)) 0 =
        (List.finRange 6).foldl (fun acc j =>
          if j == (⟨i.val, by omega⟩ : Fin 6) then acc
          else Nat.add acc (mulCeil48 (snAbs (getHOffS6 (embS5 p) ⟨i.val, by omega⟩ j)) (mulCeil48
            (getW6 w0 w1 w2 w3 w4 0 ⟨i.val, by omega⟩) (getW6 w0 w1 w2 w3 w4 0 j)))) 0 := by
      rw [hr5, hr6]; fin_cases i <;>
        simp [List.foldl, getW5, getW6, hmc0, getHOffS5K, getHOffS6, getCoefS5K_emb]
    have hqlo : SN.rec (fun m => (mulFl48 m (mulFl48 (getW5 w0 w1 w2 w3 w4 i) (getW5 w0 w1 w2 w3 w4
      i)) : Int))
        (fun m => -(mulCeil48 m (mulCeil48 (getW5 w0 w1 w2 w3 w4 i) (getW5 w0 w1 w2 w3 w4 i)) :
          Int))
        (getQDiagS5K p i) =
        match getQDiagS5K p i with
        | .pos m => (mulFl48 m (mulFl48 (getW5 w0 w1 w2 w3 w4 i) (getW5 w0 w1 w2 w3 w4 i)) : Int)
        | .neg m => -(mulCeil48 m (mulCeil48 (getW5 w0 w1 w2 w3 w4 i) (getW5 w0 w1 w2 w3 w4 i)) :
          Int) := by
      cases getQDiagS5K p i <;> rfl
    rw [hoff, hqlo, hwi, hgi, hqi]
    have hsw : ∀ {α : Type} (c : Bool) (f t : α), Bool.rec f t c = if c = true then t else f := fun
      c _ _ => by cases c <;> rfl
    simp only [hsw, nat_add_eq, beq_iff_eq]
    cases getQDiagS6 (embS5 p) ⟨i.val, by omega⟩ <;> rfl
  unfold checkQuadS5K checkQuadS6; rw [getCoefS5K_emb]
  cases getCoefS6 (embS5 p) 0 0 0 0 0 0 with
  | neg _ => rfl
  | pos a0 =>
    dsimp only; rw [sumW5K_emb]
    have hr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    rw [hr6]; simp only [List.foldl_cons, List.foldl_nil, zero_add, hq5, add_zero]
    rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3, hcoord 4]; rfl
/-! ## 3. Exact `mvtZ6` Mean-Value Bound & `embZ5` Degrees -/
private theorem pow_sub_abs_le {x c M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) (hc0 : 0 ≤ c) (hcM : c ≤ M) :
    ∀ k : Nat, |x ^ k - c ^ k| ≤ |x - c| * (if k == 0 then (0 : ℝ) else (k : ℝ) * M ^ (k - 1))
  | 0 => by simp
  | k + 1 => by
    have hM0 : 0 ≤ M := le_trans hx0 hxM
    have ih := pow_sub_abs_le hx0 hxM hc0 hcM k
    have hrec : x ^ (k + 1) - c ^ (k + 1) = (x - c) * x ^ k + c * (x ^ k - c ^ k) := by ring
    rw [hrec]
    have h1 := abs_add_le ((x - c) * x ^ k) (c * (x ^ k - c ^ k))
    have hxk : |x ^ k| ≤ M ^ k := by
      rw [abs_of_nonneg (pow_nonneg hx0 k)]
      exact pow_le_pow_left₀ hx0 hxM k
    have h2 : |(x - c) * x ^ k| ≤ |x - c| * M ^ k := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hxk (abs_nonneg _)
    have h3 : |c * (x ^ k - c ^ k)| ≤ M * |x ^ k - c ^ k| := by
      rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_right hcM (abs_nonneg _)
    cases k with
    | zero => simp at h2 ⊢
    | succ k' =>
      simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at ih ⊢
      have h5 := mul_le_mul_of_nonneg_left ih hM0
      have hpow : M ^ (k' + 1) = M * M ^ k' := by rw [pow_succ]; ring
      push_cast at h5 ⊢
      calc |((x - c) * x ^ (k' + 1)) + c * (x ^ (k' + 1) - c ^ (k' + 1))|
          ≤ |(x - c) * x ^ (k' + 1)| + |c * (x ^ (k' + 1) - c ^ (k' + 1))| := h1
        _ ≤ |x - c| * M ^ (k' + 1) + M * |x ^ (k' + 1) - c ^ (k' + 1)| := by linarith
        _ ≤ |x - c| * M ^ (k' + 1) + M * (|x - c| * ((k' + 1 : ℝ) * M ^ k')) := by linarith
        _ = |x - c| * (((k' : ℝ) + 1 + 1) * M ^ (k' + 1)) := by rw [hpow]; ring
private theorem mvtZ1_aux {x c : ℝ} {M : Nat} (hx0 : 0 ≤ x) (hxM : x ≤ (M : ℝ)) (hc0 : 0 ≤ c) (hcM :
  c ≤ (M : ℝ)) :
    ∀ (l : List Int) (acc k : Nat),
      |x ^ k * evalZ1 x l - c ^ k * evalZ1 c l| ≤
        |x - c| * (((l.foldl (fun (st : Nat × Nat) a =>
          (st.1 + (if st.2 == 0 then 0 else a.natAbs * st.2 * (M ^ (st.2 - 1))), st.2 + 1)) (acc,
            k)).1 - acc : Nat) : ℝ) := by
  intro l; induction l with
  | nil => intro acc k; simp [evalZ1, evalL]
  | cons a cs ih =>
    intro acc k
    set step := if k == 0 then 0 else a.natAbs * k * M ^ (k - 1)
    have hmono : ∀ (l' : List Int) (s j : Nat), s ≤ (l'.foldl (fun (st : Nat × Nat) b =>
        (st.1 + (if st.2 == 0 then 0 else b.natAbs * st.2 * (M ^ (st.2 - 1))), st.2 + 1)) (s, j)).1
          := by
      intro l'; induction l' with | nil => intro _ _; exact le_refl _ | cons _ tl iht =>
        intro s j; simp only [List.foldl_cons]; exact le_trans (Nat.le_add_right _ _) (iht _ _)
    have hsub : ((cs.foldl (fun (st : Nat × Nat) b =>
          (st.1 + (if st.2 == 0 then 0 else b.natAbs * st.2 * (M ^ (st.2 - 1))), st.2 + 1)) (acc +
            step, k + 1)).1 - acc : Nat) =
        step + ((cs.foldl (fun (st : Nat × Nat) b =>
          (st.1 + (if st.2 == 0 then 0 else b.natAbs * st.2 * (M ^ (st.2 - 1))), st.2 + 1)) (acc +
            step, k + 1)).1 - (acc + step)) := by
      have hm := hmono cs (acc + step) (k + 1); omega
    simp only [List.foldl_cons]
    have ih' := ih (acc + step) (k + 1)
    have heq : x ^ k * evalZ1 x (a :: cs) - c ^ k * evalZ1 c (a :: cs) =
        (a : ℝ) * (x ^ k - c ^ k) + (x ^ (k + 1) * evalZ1 x cs - c ^ (k + 1) * evalZ1 c cs) := by
      simp only [evalZ1, evalL, pow_succ]; ring
    have htri := abs_add_le ((a : ℝ) * (x ^ k - c ^ k)) (x ^ (k + 1) * evalZ1 x cs - c ^ (k + 1) *
      evalZ1 c cs)
    have hpk := pow_sub_abs_le hx0 hxM hc0 hcM k
    have ha_abs : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    have hterm : |(a : ℝ) * (x ^ k - c ^ k)| ≤ |x - c| * (step : ℝ) := by
      rw [abs_mul, ha_abs]
      have h1 := mul_le_mul_of_nonneg_left hpk (Nat.cast_nonneg a.natAbs)
      by_cases hk0 : k = 0
      · subst hk0; simp [step] at h1 ⊢
      · have hb : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
        simp only [step, hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; push_cast; linarith
    rw [heq]; change _ ≤ |x - c| * (((cs.foldl _ (acc + step, k + 1)).1 - acc : Nat) : ℝ)
    rw [hsub, Nat.cast_add]; linarith
private theorem mvtZPow_sound {α} (ev1 ev2 : α → ℝ) (f : α → Nat) {x1 : ℝ}
    {X : Nat} {d : ℝ} (hd : 0 ≤ d) (h1 : |x1| ≤ (X : ℝ))
    (hf : ∀ a, |ev1 a - ev2 a| ≤ d * (f a : ℝ)) :
    ∀ xs : List α, |evalL ev1 x1 xs - evalL ev2 x1 xs| ≤ d * (mvtZPow f X xs : ℝ)
  | [] => by simp [evalL, mvtZPow]
  | a :: xs => by
    have ih := mvtZPow_sound ev1 ev2 f hd h1 hf xs
    simp only [evalL, mvtZPow, Nat.cast_add, Nat.cast_mul]
    have heq : (ev1 a + x1 * evalL ev1 x1 xs) - (ev2 a + x1 * evalL ev2 x1 xs) =
        (ev1 a - ev2 a) + x1 * (evalL ev1 x1 xs - evalL ev2 x1 xs) := by ring
    rw [heq]
    have htri := abs_add_le (ev1 a - ev2 a) (x1 * (evalL ev1 x1 xs - evalL ev2 x1 xs))
    have hmul : |x1 * (evalL ev1 x1 xs - evalL ev2 x1 xs)| ≤ (X : ℝ) * (d * (mvtZPow f X xs : ℝ)) :=
      by
      rw [abs_mul]; exact mul_le_mul h1 ih (abs_nonneg _) (le_trans (abs_nonneg _) h1)
    linarith [hf a]
private theorem mvtZ6_sound {X x5hi : Nat} {x1 x2 x3 x4 x5 x6 c : ℝ}
    (h1 : |x1| ≤ (X : ℝ)) (h2 : |x2| ≤ (X : ℝ)) (h3 : |x3| ≤ (X : ℝ))
    (h4 : |x4| ≤ (X : ℝ)) (h5 : |x5| ≤ (X : ℝ))
    (hx60 : 0 ≤ x6) (hx6M : x6 ≤ (x5hi : ℝ)) (hc0 : 0 ≤ c) (hcM : c ≤ (x5hi : ℝ)) (p : ZP6) :
    |evalZ6 x1 x2 x3 x4 x5 x6 p - evalZ6 x1 x2 x3 x4 x5 c p| ≤ |x6 - c| * (mvtZ6 X x5hi p : ℝ) := by
  have hd : 0 ≤ |x6 - c| := abs_nonneg _; have h1' : ∀ q : ZP1, |evalZ1 x6 q - evalZ1 c q| ≤ |x6 -
    c| * (mvtZ1 x5hi q : ℝ) := fun q => by
    simpa [mvtZ1] using mvtZ1_aux hx60 hx6M hc0 hcM q 0 0
  exact mvtZPow_sound _ _ _ hd h1 (fun q =>
    mvtZPow_sound _ _ _ hd h2 (fun q =>
      mvtZPow_sound _ _ _ hd h3 (fun q =>
        mvtZPow_sound _ _ _ hd h4 (fun q =>
          mvtZPow_sound _ _ _ hd h5 h1' q) q) q) q) p
private theorem hasDegZ6_emb_8_C1 : hasDegZ6 5 (embZ5 zC1At8) = true := by decide +kernel
private theorem hasDegZ6_emb_8_C2 : hasDegZ6 5 (embZ5 zC2At8) = true := by decide +kernel
private theorem hasDegZ6_emb_8_C3 : hasDegZ6 5 (embZ5 zC3At8) = true := by decide +kernel
private theorem hasDegZ6_emb_8_Q0 : hasDegZ6 5 (embZ5 zQ0At8) = true := by decide +kernel
private theorem hasDegZ6_emb_8_Q1 : hasDegZ6 8 (embZ5 zQ1At8) = true := by decide +kernel
private theorem hasDegZ6_emb_9_C1 : hasDegZ6 5 (embZ5 zC1At9) = true := by decide +kernel
private theorem hasDegZ6_emb_9_C2 : hasDegZ6 5 (embZ5 zC2At9) = true := by decide +kernel
private theorem hasDegZ6_emb_9_C3 : hasDegZ6 5 (embZ5 zC3At9) = true := by decide +kernel
private theorem hasDegZ6_emb_9_Q0 : hasDegZ6 5 (embZ5 zQ0At9) = true := by decide +kernel
private theorem hasDegZ6_emb_9_Q1 : hasDegZ6 8 (embZ5 zQ1At9) = true := by decide +kernel
private theorem hasDegZ6_emb_252_C1 : hasDegZ6 5 (embZ5 zC1At252) = true := by decide +kernel
private theorem hasDegZ6_emb_252_C2 : hasDegZ6 5 (embZ5 zC2At252) = true := by decide +kernel
private theorem hasDegZ6_emb_252_C3 : hasDegZ6 5 (embZ5 zC3At252) = true := by decide +kernel
private theorem hasDegZ6_emb_252_Q0 : hasDegZ6 5 (embZ5 zQ0At252) = true := by decide +kernel
private theorem hasDegZ6_emb_252_Q1 : hasDegZ6 8 (embZ5 zQ1At252) = true := by decide +kernel
/-! ## 4. Main Interval / Core Helpers (Self-Contained, Zero Edits to `FermatPoly/Sound`) -/
private theorem qrDen_pos' (q : QR) : (0 : Int) < qrDen q := by unfold qrDen; omega
private theorem qrToQ_eq_div' (q : QR) : (qrToQ q : ℝ) = (q.n : ℝ) / (qrDen q : ℝ) := by
  rw [qrToQ_eq_real]; unfold qrDen; push_cast; rfl
private theorem qr_lt_real' {a b : QR} (h : a.lt b = true) : (qrToQ a : ℝ) < (qrToQ b : ℝ) := by
  exact_mod_cast (qrVal_lt a b).mp h
private theorem qrPosIccB_sound' {a b : QR} (h : qrPosIccB a b = true) :
    (0 : Int) < a.n ∧ (0 : ℝ) < (qrToQ a : ℝ) ∧ (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold qrPosIccB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : (0 : ℝ) < (qrToQ a : ℝ) := by
    rw [qrToQ_eq_div']; exact div_pos (Int.cast_pos.mpr h.1) (Int.cast_pos.mpr (qrDen_pos' a))
  exact ⟨h.1, hpos, by exact_mod_cast (qrVal_le a b).mp h.2⟩
private theorem pFl32_le' (n : Int) : (pFl32 n : ℝ) / (pS32 : ℝ) ≤ (n : ℝ) / ((pS32 : ℝ) * (pS32 :
  ℝ)) := by
  have h := div_le_div_of_nonneg_right (iFlDiv_le n pS32 (by decide)) (le_of_lt pS32_pos); rwa
    [div_div] at h
private theorem le_pCl32' (n : Int) : (n : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) ≤ (pCl32 n : ℝ) / (pS32 :
  ℝ) := by
  have h := div_le_div_of_nonneg_right (le_iClDiv n pS32 (by decide)) (le_of_lt pS32_pos); rwa
    [div_div] at h
private def iqMem' (I : IQ) (r : ℝ) : Prop := (I.lo : ℝ) / (pS32 : ℝ) ≤ r ∧ r ≤ (I.hi : ℝ) / (pS32 :
  ℝ)
private theorem iqMem'_rat (num den : Int) (hden : (0 : Int) < den) : iqMem' (iqRat num den) ((num :
  ℝ) / (den : ℝ)) := by
  unfold iqMem' iqRat; have hp := pS32_pos
  have hfl := iFlDiv_le (num * pS32) den hden; have hcl := le_iClDiv (num * pS32) den hden;
    push_cast at hfl hcl
  exact ⟨by rw [div_le_iff₀ hp]; linarith [show (num : ℝ) * pS32 / den = num / den * pS32 by ring],
         by rw [le_div_iff₀ hp]; linarith [show (num : ℝ) / den * pS32 = num * pS32 / den by ring]⟩
private theorem iqMem'_qr (q : QR) : iqMem' (iqQR q) (qrToQ q : ℝ) := by
  rw [qrToQ_eq_div']; unfold qrDen; simpa [iqQR] using iqMem'_rat q.n ((q.d : Int) + 1) (by omega)
private theorem iqRhoSlope_mem' : iqMem' iqRhoSlope ((25 / 13 : ℝ) * const1) := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1; have hm2
    : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  exact ⟨by norm_num [iqRhoSlope, pS32]; linarith, by norm_num [iqRhoSlope, pS32]; linarith⟩
private theorem iqR0_mem' : iqMem' iqR0 (1 - 2 * ((25 / 13 : ℝ) * const1)) := by
  have hrs := iqRhoSlope_mem'; unfold iqMem' at hrs ⊢; unfold iqR0; have hp := pS32_pos; push_cast
  constructor <;> (rw [sub_div, mul_div_assoc, div_self (ne_of_gt hp)]; linarith)
private theorem iqAdd_mem' {a b : IQ} {x y : ℝ} (ha : iqMem' a x) (hb : iqMem' b y) : iqMem' (iqAdd
  a b) (x + y) := by
  unfold iqAdd; split_ifs with h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hx : x = 0 := by unfold iqMem' at ha; rw [h1.1, h1.2] at ha; simp at ha; linarith
    simpa [hx] using hb
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    have hy : y = 0 := by unfold iqMem' at hb; rw [h2.1, h2.2] at hb; simp at hb; linarith
    simpa [hy] using ha
  · unfold iqMem' at ha hb ⊢; push_cast; constructor <;> (rw [add_div]; linarith)
private theorem iqSub_mem' {a b : IQ} {x y : ℝ} (ha : iqMem' a x) (hb : iqMem' b y) : iqMem' (iqSub
  a b) (x - y) := by
  unfold iqMem' at ha hb ⊢; unfold iqSub; push_cast; constructor <;> (rw [sub_div]; linarith)
private theorem iqMulInt_mem' (k : Int) {s : IQ} {y : ℝ} (hs : iqMem' s y) : iqMem' (iqMulInt k s)
  ((k : ℝ) * y) := by
  unfold iqMulInt; split_ifs with h0 hk
  · simp only [beq_iff_eq] at h0; subst h0; unfold iqMem' iq0; simp
  · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold iqMem' at hs ⊢; push_cast
    exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hs.1 hk',
           by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hs.2 hk'⟩
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
    unfold iqMem' at hs ⊢; push_cast
    exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hs.2 hk',
           by rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hs.1 hk'⟩
private theorem iqMul_mem' {a b : IQ} {x y : ℝ} (ha : iqMem' a x) (hb : iqMem' b y) : iqMem' (iqMul
  a b) (x * y) := by
  have hp := pS32_pos; have ha' : (a.lo : ℝ) ≤ x * (pS32 : ℝ) ∧ x * (pS32 : ℝ) ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hp).mp ha.1, (le_div_iff₀ hp).mp ha.2⟩
  have hb' : (b.lo : ℝ) ≤ y * (pS32 : ℝ) ∧ y * (pS32 : ℝ) ≤ (b.hi : ℝ) := ⟨(div_le_iff₀ hp).mp hb.1,
    (le_div_iff₀ hp).mp hb.2⟩
  have hXY : (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) = (x * (pS32 : ℝ)) * (y * (pS32 : ℝ)) := by ring
  set X : ℝ := x * (pS32 : ℝ); set Y : ℝ := y * (pS32 : ℝ)
  have hmk : ∀ lo hi : Int, (lo : ℝ) ≤ X * Y → X * Y ≤ (hi : ℝ) →
      iqMem' ⟨pFl32 lo, pCl32 hi⟩ (x * y) := fun lo hi h1 h2 => by
    constructor
    · refine le_trans (pFl32_le' _) ?_; rw [div_le_iff₀ (by positivity), hXY]; exact h1
    · refine le_trans ?_ (le_pCl32' _); rw [le_div_iff₀ (by positivity), hXY]; exact h2
  have hz_case : (a.lo == 0 && a.hi == 0 || b.lo == 0 && b.hi == 0) = true → iqMem' iq0 (x * y) :=
    fun hz => by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
    have h0 : x * y = 0 := by
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : X = 0 := by dsimp [X]; rw [h1, h2] at ha'; push_cast at ha'; linarith only [ha'.1,
        ha'.2]
        simp [(mul_eq_zero.mp this).resolve_right (ne_of_gt hp)]
      · have : Y = 0 := by dsimp [Y]; rw [h1, h2] at hb'; push_cast at hb'; linarith only [hb'.1,
        hb'.2]
        simp [(mul_eq_zero.mp this).resolve_right (ne_of_gt hp)]
    rw [h0]; unfold iqMem' iq0; simp
  have hcast : ∀ {u v : Int}, u ≤ v → (u : ℝ) ≤ (v : ℝ) := fun h => Int.cast_le.mpr h
  unfold iqMul
  by_cases hz : (a.lo == 0 && a.hi == 0 || b.lo == 0 && b.hi == 0) = true
  · simp only [hz, ↓reduceIte]; exact hz_case hz
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  by_cases hb0 : 0 ≤ b.lo
  · have hb0r : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb0
    have hYr : 0 ≤ Y := le_trans hb0r hb'.1
    simp only [hb0, ↓reduceIte]
    by_cases ha0 : 0 ≤ a.lo
    · have ha0r : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha0
      simp only [ha0, ↓reduceIte]; apply hmk <;> push_cast
      · exact mul_le_mul ha'.1 hb'.1 hb0r (le_trans ha0r ha'.1)
      · exact mul_le_mul ha'.2 hb'.2 hYr (le_trans ha0r (le_trans ha'.1 ha'.2))
    · simp only [ha0, ↓reduceIte]
      by_cases ha1 : a.hi ≤ 0
      · have ha1r : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha1
        simp only [ha1, ↓reduceIte]; apply hmk <;> push_cast
        · exact le_trans (mul_le_mul_of_nonpos_left hb'.2 (le_trans ha'.1 (le_trans ha'.2 ha1r)))
            (mul_le_mul_of_nonneg_right ha'.1 hYr)
        · exact le_trans (mul_le_mul_of_nonneg_right ha'.2 hYr) (mul_le_mul_of_nonpos_left hb'.1
          ha1r)
      · have ha0n : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (by omega : a.lo ≤ 0)
        have ha1p : (0 : ℝ) ≤ a.hi := by exact_mod_cast (by omega : 0 ≤ a.hi)
        simp only [ha1, ↓reduceIte]; apply hmk <;> push_cast
        · exact le_trans (mul_le_mul_of_nonpos_left hb'.2 ha0n) (mul_le_mul_of_nonneg_right ha'.1
          hYr)
        · exact le_trans (mul_le_mul_of_nonneg_right ha'.2 hYr) (mul_le_mul_of_nonneg_left hb'.2
          ha1p)
  · simp only [hb0, ↓reduceIte]
    by_cases hb1 : b.hi ≤ 0
    · have hb1r : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb1
      have hYr : Y ≤ 0 := le_trans hb'.2 hb1r
      simp only [hb1, ↓reduceIte]
      by_cases ha0 : 0 ≤ a.lo
      · have ha0r : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha0
        simp only [ha0, ↓reduceIte]; apply hmk <;> push_cast
        · exact le_trans (mul_le_mul_of_nonneg_left hb'.1 (le_trans ha0r (le_trans ha'.1 ha'.2)))
            (mul_le_mul_of_nonpos_right ha'.2 hYr)
        · exact le_trans (mul_le_mul_of_nonpos_right ha'.1 hYr) (mul_le_mul_of_nonneg_left hb'.2
          ha0r)
      · simp only [ha0, ↓reduceIte]
        by_cases ha1 : a.hi ≤ 0
        · have ha1r : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha1
          simp only [ha1, ↓reduceIte]; apply hmk <;> push_cast
          · exact le_trans (mul_le_mul_of_nonpos_left hb'.2 ha1r) (mul_le_mul_of_nonpos_right ha'.2
            hYr)
          · exact le_trans (mul_le_mul_of_nonpos_right ha'.1 hYr) (mul_le_mul_of_nonpos_left hb'.1
            (le_trans ha'.1 (le_trans ha'.2 ha1r)))
        · have ha0n : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (by omega : a.lo ≤ 0)
          have ha1p : (0 : ℝ) ≤ a.hi := by exact_mod_cast (by omega : 0 ≤ a.hi)
          simp only [ha1, ↓reduceIte]; apply hmk <;> push_cast
          · exact le_trans (mul_le_mul_of_nonneg_left hb'.1 ha1p) (mul_le_mul_of_nonpos_right ha'.2
            hYr)
          · exact le_trans (mul_le_mul_of_nonpos_right ha'.1 hYr) (mul_le_mul_of_nonpos_left hb'.1
            ha0n)
    · have hb0n : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (by omega : b.lo ≤ 0)
      have hb1p : (0 : ℝ) ≤ b.hi := by exact_mod_cast (by omega : 0 ≤ b.hi)
      simp only [hb1, ↓reduceIte]
      by_cases ha0 : 0 ≤ a.lo
      · have ha0r : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha0
        have ha_hi_nn : (0 : ℝ) ≤ a.hi := le_trans ha0r (le_trans ha'.1 ha'.2)
        simp only [ha0, ↓reduceIte]; apply hmk <;> push_cast
        · exact le_trans (mul_le_mul_of_nonpos_right ha'.2 hb0n) (mul_le_mul_of_nonneg_left hb'.1
          (le_trans ha0r ha'.1))
        · exact le_trans (mul_le_mul_of_nonneg_left hb'.2 (le_trans ha0r ha'.1))
            (mul_le_mul_of_nonneg_right ha'.2 hb1p)
      · simp only [ha0, ↓reduceIte]
        by_cases ha1 : a.hi ≤ 0
        · have ha1r : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha1
          have ha_lo_np : (a.lo : ℝ) ≤ 0 := le_trans ha'.1 (le_trans ha'.2 ha1r)
          simp only [ha1, ↓reduceIte]; apply hmk <;> push_cast
          · rcases le_total 0 Y with hYp | hYn
            · exact le_trans (mul_le_mul_of_nonpos_left hb'.2 ha_lo_np) (mul_le_mul_of_nonneg_right
              ha'.1 hYp)
            · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha_lo_np hb1p)
                (mul_nonneg_of_nonpos_of_nonpos (le_trans ha'.2 ha1r) hYn)
          · rcases le_total 0 Y with hYp | hYn
            · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_trans ha'.2 ha1r) hYp)
                (mul_nonneg_of_nonpos_of_nonpos ha_lo_np hb0n)
            · exact le_trans (mul_le_mul_of_nonpos_right ha'.1 hYn) (mul_le_mul_of_nonpos_left hb'.1
              ha_lo_np)
        · have ha0n : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (by omega : a.lo ≤ 0)
          have ha1p : (0 : ℝ) ≤ a.hi := by exact_mod_cast (by omega : 0 ≤ a.hi)
          simp only [ha1, ↓reduceIte]; apply hmk <;> push_cast
          · rcases le_total 0 X with hXp | hXn <;> rcases le_total 0 Y with hYp | hYn
            · exact le_trans (min_le_left _ _) (le_trans (mul_nonpos_of_nonpos_of_nonneg ha0n hb1p)
              (mul_nonneg hXp hYp))
            · exact le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonneg_left hb'.1 ha1p)
              (mul_le_mul_of_nonpos_right ha'.2 hYn))
            · exact le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonpos_left hb'.2 ha0n)
              (mul_le_mul_of_nonneg_right ha'.1 hYp))
            · exact le_trans (min_le_left _ _) (le_trans (mul_nonpos_of_nonpos_of_nonneg ha0n hb1p)
              (mul_nonneg_of_nonpos_of_nonpos hXn hYn))
          · rcases le_total 0 X with hXp | hXn <;> rcases le_total 0 Y with hYp | hYn
            · exact le_trans (mul_le_mul ha'.2 hb'.2 hYp ha1p) (le_max_right _ _)
            · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hXp hYn) (le_trans (mul_nonneg ha1p
              hb1p) (le_max_right _ _))
            · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hXn hYp) (le_trans (mul_nonneg ha1p
              hb1p) (le_max_right _ _))
            · exact le_trans (le_trans (mul_le_mul_of_nonpos_right ha'.1 hYn)
              (mul_le_mul_of_nonpos_left hb'.1 ha0n)) (le_max_left _ _)
private theorem iqMulNN_mem' {a s : IQ} {x y : ℝ} (ha : iqMem' a x) (hs : iqMem' s y) (hsn : 0 ≤
  s.lo) :
    iqMem' (iqMulNN a s) (x * y) := by
  have hp := pS32_pos; have ha' : (a.lo : ℝ) ≤ x * (pS32 : ℝ) ∧ x * (pS32 : ℝ) ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hp).mp ha.1, (le_div_iff₀ hp).mp ha.2⟩
  have hs' : (s.lo : ℝ) ≤ y * (pS32 : ℝ) ∧ y * (pS32 : ℝ) ≤ (s.hi : ℝ) := ⟨(div_le_iff₀ hp).mp hs.1,
    (le_div_iff₀ hp).mp hs.2⟩
  have hsn' : (0 : ℝ) ≤ (s.lo : ℝ) := by exact_mod_cast hsn
  unfold iqMulNN; split_ifs with hz ha0 ha1
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
    have h0 : x * y = 0 := by
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : x * (pS32 : ℝ) = 0 := by rw [h1, h2] at ha'; push_cast at ha'; linarith
        simp [(mul_eq_zero.mp this).resolve_right (ne_of_gt hp)]
      · have : y * (pS32 : ℝ) = 0 := by rw [h1, h2] at hs'; push_cast at hs'; linarith
        simp [(mul_eq_zero.mp this).resolve_right (ne_of_gt hp)]
    rw [h0]; unfold iqMem' iq0; simp
  · have h0a : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
    have hys_nn : 0 ≤ y * (pS32 : ℝ) := le_trans hsn' hs'.1
    have hXY : (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) = (x * (pS32 : ℝ)) * (y * (pS32 : ℝ)) := by ring
    exact ⟨le_trans (pFl32_le' _) (by
      push_cast
      rw [div_le_iff₀ (by positivity), hXY]
      exact mul_le_mul ha'.1 hs'.1 hsn' (le_trans h0a ha'.1)),
      le_trans (by
        push_cast
        rw [le_div_iff₀ (by positivity), hXY]
        exact mul_le_mul ha'.2 hs'.2 hys_nn (le_trans h0a (le_trans ha'.1 ha'.2))) (le_pCl32' _)⟩
  · have h1a : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha1
    have hys_nn : 0 ≤ y * (pS32 : ℝ) := le_trans hsn' hs'.1
    have hXY : (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) = (x * (pS32 : ℝ)) * (y * (pS32 : ℝ)) := by ring
    exact ⟨le_trans (pFl32_le' _) (by
        push_cast
        rw [div_le_iff₀ (by positivity), hXY]
        exact le_trans (mul_le_mul_of_nonpos_left hs'.2 (le_trans ha'.1 (le_trans ha'.2 h1a)))
          (mul_le_mul_of_nonneg_right ha'.1 hys_nn)),
           le_trans (by
        push_cast
        rw [le_div_iff₀ (by positivity), hXY]
        exact le_trans
             (mul_le_mul_of_nonneg_right ha'.2 hys_nn) (mul_le_mul_of_nonpos_left hs'.1 h1a))
             (le_pCl32' _)⟩
  · have h0a : (a.lo : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge ha0
    have h1a : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast le_of_not_ge ha1
    have hys_nn : 0 ≤ y * (pS32 : ℝ) := le_trans hsn' hs'.1
    have hXY : (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) = (x * (pS32 : ℝ)) * (y * (pS32 : ℝ)) := by ring
    exact ⟨le_trans (pFl32_le' _) (by
        push_cast
        rw [div_le_iff₀ (by positivity), hXY]
        exact le_trans (mul_le_mul_of_nonpos_left hs'.2 h0a)
          (mul_le_mul_of_nonneg_right ha'.1 hys_nn)),
           le_trans (by
        push_cast
        rw [le_div_iff₀ (by positivity), hXY]
        exact le_trans
             (mul_le_mul_of_nonneg_right ha'.2 hys_nn) (mul_le_mul_of_nonneg_left hs'.2 h1a))
             (le_pCl32' _)⟩
private theorem iqAbs_mem' {a : IQ} {x : ℝ} (ha : iqMem' a x) :
    |x| ≤ (iqAbs a : ℝ) / (pS32 : ℝ) := by
  have h1 : -(iqAbs a : Int) ≤ a.lo := by
    unfold iqAbs
    have := le_max_left (if a.lo < 0 then -a.lo else a.lo) (if a.hi < 0 then -a.hi else a.hi)
    split_ifs at this <;> omega
  have h2 : a.hi ≤ iqAbs a := by
    unfold iqAbs
    have := le_max_right (if a.lo < 0 then -a.lo else a.lo) (if a.hi < 0 then -a.hi else a.hi)
    split_ifs at this <;> omega
  have h1r : -(iqAbs a : ℝ) / pS32 ≤ (a.lo : ℝ) / pS32 := div_le_div_of_nonneg_right (by
    exact_mod_cast h1) (le_of_lt pS32_pos)
  have h2r : (a.hi : ℝ) / pS32 ≤ (iqAbs a : ℝ) / pS32 := div_le_div_of_nonneg_right (by
    exact_mod_cast h2) (le_of_lt pS32_pos)
  rw [neg_div] at h1r; rw [abs_le]; unfold iqMem' at ha; constructor <;> linarith
private theorem iqMid_rad_mem' {a : IQ} {x : ℝ} (ha : iqMem' a x) :
    |x - (iqMid a : ℝ) / (pS32 : ℝ)| ≤ (iqRad a : ℝ) / (pS32 : ℝ) := by
  rw [abs_le]; unfold iqMem' at ha
  have h1 : iqMid a - iqRad a ≤ a.lo := by
    dsimp only [iqRad]
    have := le_max_left (iqMid a - a.lo) (a.hi - iqMid a)
    omega
  have h2 : a.hi ≤ iqMid a + iqRad a := by
    dsimp only [iqRad]
    have := le_max_right (iqMid a - a.lo) (a.hi - iqMid a)
    omega
  have hp := pS32_pos
  have h1r : ((iqMid a : ℝ) - (iqRad a : ℝ)) / pS32 ≤ (a.lo : ℝ) / pS32 :=
    div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hp)
  have h2r : (a.hi : ℝ) / pS32 ≤ ((iqMid a : ℝ) + (iqRad a : ℝ)) / pS32 :=
    div_le_div_of_nonneg_right (by exact_mod_cast h2) (le_of_lt hp)
  rw [sub_div] at h1r; rw [add_div] at h2r; constructor <;> linarith
private theorem boxXIQ_sound' {a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) : iqMem' (boxXIQ a b) (y * y) ∧ 0 ≤ (boxXIQ
      a b).hi := by
  obtain ⟨_, ha_pos, _⟩ := qrPosIccB_sound' hab
  have hfl := iFlDiv_le (a.n * a.n * pS32) (qrDen a * qrDen a) (mul_pos (qrDen_pos' a) (qrDen_pos'
    a)); have hcl := le_iClDiv (b.n * b.n * pS32) (qrDen b * qrDen b) (mul_pos (qrDen_pos' b)
    (qrDen_pos' b))
  have hp := pS32_pos
  have ha_sq : (qrToQ a : ℝ) * qrToQ a ≤ y * y := mul_self_le_mul_self ha_pos.le hyl
  have hb_sq : y * y ≤ (qrToQ b : ℝ) * qrToQ b := mul_self_le_mul_self (le_trans ha_pos.le hyl) hyh
  have hmem : iqMem' (boxXIQ a b) (y * y) := by
    unfold iqMem' boxXIQ; constructor
    · refine le_trans ?_ ha_sq; rw [qrToQ_eq_div', div_le_iff₀ hp]; push_cast at hfl
      calc _ ≤ (a.n : ℝ) * a.n * pS32 / (qrDen a * qrDen a) := hfl
        _ = _ := by ring
    · refine le_trans hb_sq ?_; rw [qrToQ_eq_div', le_div_iff₀ hp]; push_cast at hcl
      calc _ = (b.n : ℝ) * b.n * pS32 / (qrDen b * qrDen b) := by ring
        _ ≤ _ := hcl
  refine ⟨hmem, ?_⟩
  have h1 : (0 : ℝ) ≤ ((boxXIQ a b).hi : ℝ) / pS32 := le_trans (mul_self_nonneg y) hmem.2
  exact_mod_cast ((div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith))
private theorem boxCW48_sound' {a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    let cw := boxCW48 a b; let u := y * y - (cw.1 : ℝ) / pS48N
    y * y = (cw.1 : ℝ) / pS48N + u ∧ |u| ≤ (cw.2 : ℝ) / pS48N ∧
    |y * y| ≤ ((Nat.add cw.1 cw.2 : Nat) : ℝ) / pS48N ∧
    ((Nat.add cw.1 cw.2 : Nat) : ℝ) / pS48N ≤ (xBound48 cw.1 cw.2 : ℝ) := by
  obtain ⟨_, ha_pos, _⟩ := qrPosIccB_sound' hab
  have hda := qrDen_pos' a; have hdb := qrDen_pos' b
  set xlo := iFlDiv (a.n * a.n * pS48I) (qrDen a * qrDen a)
  set xhi := iClDiv (b.n * b.n * pS48I) (qrDen b * qrDen b)
  have hfl := iFlDiv_le (a.n * a.n * pS48I) (qrDen a * qrDen a) (mul_pos hda hda); have hcl :=
    le_iClDiv (b.n * b.n * pS48I) (qrDen b * qrDen b) (mul_pos hdb hdb)
  have hp := pS48_pos
  have ha_sq : (qrToQ a : ℝ) * qrToQ a ≤ y * y := mul_self_le_mul_self ha_pos.le hyl
  have hb_sq : y * y ≤ (qrToQ b : ℝ) * qrToQ b := mul_self_le_mul_self (le_trans ha_pos.le hyl) hyh
  have hxlo_le : (xlo : ℝ) / pS48N ≤ y * y := by
    refine le_trans ?_ ha_sq
    rw [qrToQ_eq_div', div_le_iff₀ hp]
    push_cast at hfl
    rw [pS48I_eq] at hfl
    calc _ ≤ (a.n : ℝ) * a.n * pS48N / (qrDen a * qrDen a) := hfl
      _ = _ := by ring
  have hle_xhi : y * y ≤ (xhi : ℝ) / pS48N := by
    refine le_trans hb_sq ?_; rw [qrToQ_eq_div', le_div_iff₀ hp]; push_cast at hcl
    rw [pS48I_eq] at hcl
    calc _ = (b.n : ℝ) * b.n * pS48N / (qrDen b * qrDen b) := by ring
      _ ≤ _ := hcl
  have hxlo_nn : 0 ≤ xlo := Int.ediv_nonneg (mul_nonneg (mul_self_nonneg _) (by decide)) (le_of_lt
    (mul_pos hda hda))
  have hxlo_le_xhi : xlo ≤ xhi := by exact_mod_cast (div_le_div_iff_of_pos_right hp).mp (le_trans
    hxlo_le hle_xhi)
  have hc_eq : ((Int.ediv (xlo + xhi) 2).toNat : Int) = Int.ediv (xlo + xhi) 2 :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by decide))
  have hw_eq : ((Int.ediv (xhi - xlo + 1) 2).toNat : Int) = Int.ediv (xhi - xlo + 1) 2 :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by decide))
  have hcmw : ((boxCW48 a b).1 : Int) - ((boxCW48 a b).2 : Int) ≤ xlo := by
    have h1 : (boxCW48 a b).1 = (Int.ediv (xlo + xhi) 2).toNat := rfl
    have h2 : (boxCW48 a b).2 = (Int.ediv (xhi - xlo + 1) 2).toNat := rfl
    rw [h1, h2, hc_eq, hw_eq]; change (xlo + xhi) / 2 - (xhi - xlo + 1) / 2 ≤ xlo; omega
  have hcpw : xhi ≤ ((boxCW48 a b).1 : Int) + ((boxCW48 a b).2 : Int) := by
    have h1 : (boxCW48 a b).1 = (Int.ediv (xlo + xhi) 2).toNat := rfl
    have h2 : (boxCW48 a b).2 = (Int.ediv (xhi - xlo + 1) 2).toNat := rfl
    rw [h1, h2, hc_eq, hw_eq]; change xhi ≤ (xlo + xhi) / 2 + (xhi - xlo + 1) / 2; omega
  have hcmw_r : (((boxCW48 a b).1 : ℝ) - (boxCW48 a b).2) / pS48N ≤ y * y :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcmw) (le_of_lt hp)) hxlo_le
  have hcpw_r : y * y ≤ (((boxCW48 a b).1 : ℝ) + (boxCW48 a b).2) / pS48N :=
    le_trans hle_xhi (div_le_div_of_nonneg_right (by exact_mod_cast hcpw) (le_of_lt hp))
  have hxb : ((Nat.add (boxCW48 a b).1 (boxCW48 a b).2 : Nat) : ℝ) / pS48N ≤ (xBound48 (boxCW48 a
    b).1 (boxCW48 a b).2 : ℝ) := by
    rw [div_le_iff₀ hp]; unfold xBound48; simp only [nat_add_eq, nat_div_eq]
    have hlt := Nat.lt_div_mul_add (a := pS48M1 + ((boxCW48 a b).1 + (boxCW48 a b).2)) (b := pS48N)
      (by decide)
    have hm1 : pS48M1 + 1 = pS48N := by decide
    exact_mod_cast (show (boxCW48 a b).1 + (boxCW48 a b).2 ≤ _ * pS48N by omega)
  refine ⟨by ring, ?_, ?_, hxb⟩
  · rw [abs_le]; rw [sub_div] at hcmw_r; rw [add_div] at hcpw_r; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (mul_self_nonneg y)]; simpa [nat_add_eq, Nat.cast_add] using hcpw_r
private theorem boxL4_48_sound' {a b : QR} (hab : qrPosIccB a b = true)
    (hposB : (Nat.blt 0 (boxL4At48 a b).1 || Nat.blt 0 (boxL4At48 a b).2) = true) :
    let l4 := boxL4At48 a b
    ∀ y : ℝ, (qrToQ a : ℝ) ≤ y → y ≤ (qrToQ b : ℝ) →
      0 < (l4.1 : ℝ) / pS48N + ((l4.2 : ℝ) / pS48N) * (y * y) ∧
      (l4.1 : ℝ) / pS48N + ((l4.2 : ℝ) / pS48N) * (y * y) ≤ y := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound' hab
  have hda := qrDen_pos' a; have hdb := qrDen_pos' b; have hbn : (0 : Int) < b.n := by
    have h1 : (0 : ℝ) < (b.n : ℝ) / qrDen b := by
      rw [← qrToQ_eq_div']
      exact lt_of_lt_of_le ha_pos hab_le
    have hdb_r : (0 : ℝ) < qrDen b := Int.cast_pos.mpr hdb
    exact_mod_cast (div_pos_iff_of_pos_right hdb_r).mp h1
  set sumN := a.n * qrDen b + b.n * qrDen a
  have hsum_pos : (0 : Int) < sumN := add_pos (mul_pos han hdb) (mul_pos hbn hda)
  have hsum_r : (0 : ℝ) < (qrToQ a : ℝ) + qrToQ b := add_pos ha_pos (lt_of_lt_of_le ha_pos hab_le)
  have hflA := iFlDiv_le (a.n * b.n * pS48I) sumN hsum_pos; have hflB := iFlDiv_le (qrDen a * qrDen
    b * pS48I) sumN hsum_pos
  have hAeq : (((boxL4At48 a b).1 : Nat) : ℝ) = (iFlDiv (a.n * b.n * pS48I) sumN : ℝ) := by
    unfold boxL4At48; exact_mod_cast Int.toNat_of_nonneg (Int.ediv_nonneg (mul_nonneg (mul_nonneg
      (le_of_lt han) (le_of_lt hbn)) (by decide)) (le_of_lt hsum_pos))
  have hBeq : (((boxL4At48 a b).2 : Nat) : ℝ) = (iFlDiv (qrDen a * qrDen b * pS48I) sumN : ℝ) := by
    unfold boxL4At48; exact_mod_cast Int.toNat_of_nonneg (Int.ediv_nonneg (mul_nonneg (mul_nonneg
      (le_of_lt hda) (le_of_lt hdb)) (by decide)) (le_of_lt hsum_pos))
  have hp := pS48_pos; have hAle : ((boxL4At48 a b).1 : ℝ) / pS48N ≤
    (qrToQ a : ℝ) * qrToQ b / (qrToQ
    a + qrToQ b) := by
    rw [hAeq, div_le_iff₀ hp, qrToQ_eq_div', qrToQ_eq_div']; push_cast at hflA
    rw [pS48I_eq] at hflA
    calc _ ≤ (a.n : ℝ) * b.n * pS48N / sumN := hflA
      _ = _ := by dsimp [sumN]; push_cast; field_simp
  have hBle : ((boxL4At48 a b).2 : ℝ) / pS48N ≤ 1 / (qrToQ a + qrToQ b) := by
    rw [hBeq, div_le_iff₀ hp, qrToQ_eq_div', qrToQ_eq_div']; push_cast at hflB
    rw [pS48I_eq] at hflB
    calc _ ≤ (qrDen a : ℝ) * qrDen b * pS48N / sumN := hflB
      _ = _ := by dsimp [sumN]; push_cast; field_simp
  dsimp only; intro y hyl hyh
  have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hyl
  constructor
  · simp only [Bool.or_eq_true, Nat.blt_eq] at hposB; rcases hposB with hA | hB
    · linarith [div_pos (Nat.cast_pos.mpr hA) hp, mul_nonneg (div_nonneg (Nat.cast_nonneg (boxL4At48
      a b).2) (le_of_lt hp)) (mul_self_nonneg y)]
    · linarith [div_nonneg (Nat.cast_nonneg (boxL4At48 a b).1) (le_of_lt hp), mul_pos (div_pos
      (Nat.cast_pos.mpr hB) hp) (mul_pos hy_pos hy_pos)]
  · have hdiff : y - ((qrToQ a : ℝ) * qrToQ b / (qrToQ a + qrToQ b) + 1 / (qrToQ a + qrToQ b) * (y *
    y)) =
        ((qrToQ b : ℝ) - y) * (y - qrToQ a) / (qrToQ a + qrToQ b) := by
      field_simp [ne_of_gt hsum_r]
      ring
    nlinarith [div_nonneg (show 0 ≤ ((qrToQ b : ℝ) - y) * (y - qrToQ a) by nlinarith) (le_of_lt
      hsum_r), mul_self_nonneg y]
private theorem boxEY0_sound' {a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    let ey := boxEYAdd ⟨0, 0⟩ a b
    let mA := (iqMid ey.1 : ℝ) / pS32; let mB := (iqMid ey.2 : ℝ) / pS32
    let d := iqRad ey.1 + pCl32 (iqRad ey.2 * (boxXIQ a b).hi)
    let eyHi := iqAbs ey.1 + pCl32 (iqAbs ey.2 * (boxXIQ a b).hi)
    |rho y * y - (mA + mB * (y * y))| ≤ (d : ℝ) / pS32 ∧
    |mA + mB * (y * y)| ≤ (eyHi : ℝ) / pS32 := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound' hab
  have hda := qrDen_pos' a; have hdb := qrDen_pos' b; have hbn : (0 : Int) < b.n := by
    have h1 : (0 : ℝ) < (b.n : ℝ) / qrDen b := by
      rw [← qrToQ_eq_div']
      exact lt_of_lt_of_le ha_pos hab_le
    have hdb_r : (0 : ℝ) < qrDen b := Int.cast_pos.mpr hdb
    exact_mod_cast (div_pos_iff_of_pos_right hdb_r).mp h1
  set sumN := a.n * qrDen b + b.n * qrDen a
  have hsum_pos : (0 : Int) < sumN := add_pos (mul_pos han hdb) (mul_pos hbn hda)
  have hsum_r : (0 : ℝ) < (qrToQ a : ℝ) + qrToQ b := add_pos ha_pos (lt_of_lt_of_le ha_pos hab_le)
  have hp := pS32_pos; set cy : ℝ := y - (y * y) / (qrToQ a + qrToQ b); have hcy_lo : (qrToQ a : ℝ)
    * qrToQ b / (qrToQ a + qrToQ b) ≤ cy := by
    have hdiff : cy - (qrToQ a : ℝ) * qrToQ b / (qrToQ a + qrToQ b) = ((qrToQ b : ℝ) - y) * (y -
      qrToQ a) / (qrToQ a + qrToQ b) := by
      dsimp [cy]; field_simp [ne_of_gt hsum_r]; ring
    linarith only [div_nonneg (mul_nonneg (sub_nonneg.mpr hyh) (sub_nonneg.mpr hyl)) (le_of_lt
      hsum_r), hdiff]
  have hcy_hi : cy ≤ ((qrToQ a : ℝ) + qrToQ b) / 4 := by
    have hdiff : ((qrToQ a : ℝ) + qrToQ b) / 4 - cy = (2 * y - (qrToQ a + qrToQ b)) ^ 2 / (4 *
      (qrToQ a + qrToQ b)) := by
      dsimp [cy]; field_simp [ne_of_gt hsum_r]; ring
    linarith [div_nonneg (sq_nonneg (2 * y - (qrToQ a + qrToQ b))) (show 0 ≤ 4 * ((qrToQ a : ℝ) +
      qrToQ b) by linarith)]
  let abIv : IQ := ⟨iFlDiv (a.n * b.n * pS32) sumN, iClDiv (sumN * pS32) (4 * qrDen a * qrDen b)⟩
  let invSum : IQ := iqRat (qrDen a * qrDen b) sumN
  have habIv_mem : iqMem' abIv cy := by
    unfold iqMem'; dsimp only [abIv]
    have hfl := iFlDiv_le (a.n * b.n * pS32) sumN hsum_pos
    have hcl := le_iClDiv (sumN * pS32) (4 * qrDen a * qrDen b) (by positivity)
    push_cast at hfl hcl; constructor
    · refine le_trans ?_ hcy_lo; rw [div_le_iff₀ hp, qrToQ_eq_div', qrToQ_eq_div']
      calc _ ≤ (a.n : ℝ) * b.n * pS32 / sumN := hfl
        _ = _ := by dsimp [sumN]; push_cast; field_simp
    · refine le_trans hcy_hi ?_; rw [le_div_iff₀ hp, qrToQ_eq_div', qrToQ_eq_div']
      calc _ = (sumN : ℝ) * pS32 / (4 * qrDen a * qrDen b) := by dsimp [sumN]; push_cast; field_simp
        _ ≤ _ := hcl
  have hinv_mem : iqMem' invSum (1 / (qrToQ a + qrToQ b)) := by
    have h := iqMem'_rat (qrDen a * qrDen b) sumN hsum_pos
    rwa [show ((qrDen a * qrDen b : Int) : ℝ) / sumN = 1 / (qrToQ a + qrToQ b) by
      rw [qrToQ_eq_div', qrToQ_eq_div']; dsimp [sumN]; push_cast; field_simp] at h
  set rs : ℝ := (25 / 13 : ℝ) * const1
  have hz0 : (qrToQ (⟨0, 0⟩ : QR) : ℝ) = 0 := by rw [qrToQ_eq_div']; simp [qrDen]
  have hr0_mem : iqMem' (iqAdd iqR0 (iqQR ⟨0, 0⟩)) (1 - 2 * rs) := by
    simpa [hz0] using iqAdd_mem' iqR0_mem' (iqMem'_qr ⟨0, 0⟩)
  have heyA_mem : iqMem' (boxEYAdd ⟨0, 0⟩ a b).1 ((1 - 2 * rs) * cy) := by
    simpa [boxEYAdd, abIv] using iqMulNN_mem' hr0_mem habIv_mem (Int.ediv_nonneg (mul_nonneg
      (mul_nonneg (le_of_lt han) (le_of_lt hbn)) (by decide)) (le_of_lt hsum_pos))
  have heyB_mem : iqMem' (boxEYAdd ⟨0, 0⟩ a b).2 ((1 - 2 * rs) * (1 / (qrToQ a + qrToQ b)) + rs) :=
    by
    simpa [boxEYAdd, invSum] using iqAdd_mem' (iqMulNN_mem' hr0_mem hinv_mem (Int.ediv_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt hda) (le_of_lt hdb)) (by decide)) (le_of_lt hsum_pos)))
      iqRhoSlope_mem'
  have hradA := iqMid_rad_mem' heyA_mem; have hradB := iqMid_rad_mem' heyB_mem
  obtain ⟨hx_mem, _⟩ := boxXIQ_sound' hab hyl hyh
  have hmid_abs : ∀ (I : IQ) (r : ℝ), iqMem' I r → |(iqMid I : ℝ)| ≤ (iqAbs I : ℝ) := fun I r hI =>
    by
    have hle : I.lo ≤ I.hi := by
      have : (I.lo : ℝ) / pS32 ≤ (I.hi : ℝ) / pS32 := le_trans hI.1 hI.2
      exact_mod_cast (div_le_div_iff_of_pos_right hp).mp this
    have hm1 : I.lo ≤ iqMid I := by unfold iqMid; change I.lo ≤ (I.lo + I.hi) / 2; omega
    have hm2 : iqMid I ≤ I.hi := by unfold iqMid; change (I.lo + I.hi) / 2 ≤ I.hi; omega
    have hab : -iqAbs I ≤ iqMid I ∧ iqMid I ≤ iqAbs I := by
      unfold iqAbs
      have hl := le_max_left (if I.lo < 0 then -I.lo else I.lo) (if I.hi < 0 then -I.hi else I.hi)
      have hr := le_max_right (if I.lo < 0 then -I.lo else I.lo) (if I.hi < 0 then -I.hi else I.hi)
      split_ifs at hl hr <;> omega
    rw [abs_le]; exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
  constructor
  · have hclB := le_pCl32' (iqRad (boxEYAdd ⟨0, 0⟩ a b).2 * (boxXIQ a b).hi); push_cast at hclB
    have hxy := mul_le_mul hradB hx_mem.2 (mul_self_nonneg y) (le_trans (abs_nonneg _) hradB)
    have hrho_eq : rho y * y = (1 - 2 * rs) * cy + ((1 - 2 * rs) * (1 / (qrToQ a + qrToQ b)) + rs) *
      (y * y) := by
      rw [rho_eq]; dsimp [cy, rs]; field_simp [ne_of_gt hsum_r]; ring
    rw [hrho_eq]
    have htri := abs_add_le ((1 - 2 * rs) * cy - (iqMid (boxEYAdd ⟨0, 0⟩ a b).1 : ℝ) / pS32)
      ((((1 - 2 * rs) * (1 / (qrToQ a + qrToQ b)) + rs) - (iqMid (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ) /
        pS32) * (y * y))
    have hrew : (1 - 2 * rs) * cy + ((1 - 2 * rs) * (1 / (qrToQ a + qrToQ b)) + rs) * (y * y) -
        ((iqMid (boxEYAdd ⟨0, 0⟩ a b).1 : ℝ) / pS32 + (iqMid (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ) / pS32 *
          (y * y)) =
        ((1 - 2 * rs) * cy - (iqMid (boxEYAdd ⟨0, 0⟩ a b).1 : ℝ) / pS32) +
        (((1 - 2 * rs) * (1 / (qrToQ a + qrToQ b)) + rs) - (iqMid (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ) /
          pS32) * (y * y) := by ring
    rw [hrew, Int.cast_add, add_div]
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg y)] at htri
    linarith [show (iqRad (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ) / pS32 * ((boxXIQ a b).hi / pS32) = (iqRad
      (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ) * (boxXIQ a b).hi / (pS32 * pS32) by ring]
  · have hmA_le : |(iqMid (boxEYAdd ⟨0, 0⟩ a b).1 : ℝ) / pS32| ≤ (iqAbs (boxEYAdd ⟨0, 0⟩ a b).1 : ℝ)
    / pS32 := by
      rw [abs_div, abs_of_pos hp]; exact div_le_div_of_nonneg_right (hmid_abs _ _ heyA_mem)
        (le_of_lt hp)
    have hmB_le : |(iqMid (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ) / pS32| ≤ (iqAbs (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ)
      / pS32 := by
      rw [abs_div, abs_of_pos hp]; exact div_le_div_of_nonneg_right (hmid_abs _ _ heyB_mem)
        (le_of_lt hp)
    have hclH := le_pCl32' (iqAbs (boxEYAdd ⟨0, 0⟩ a b).2 * (boxXIQ a b).hi); push_cast at hclH
    have hxy := mul_le_mul hmB_le hx_mem.2 (mul_self_nonneg y) (le_trans (abs_nonneg _) hmB_le)
    have htri := abs_add_le ((iqMid (boxEYAdd ⟨0, 0⟩ a b).1 : ℝ) / pS32) ((iqMid (boxEYAdd ⟨0, 0⟩ a
      b).2 : ℝ) / pS32 * (y * y))
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg y)] at htri
    rw [Int.cast_add, add_div]
    linarith [show (iqAbs (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ) / pS32 * ((boxXIQ a b).hi / pS32) = (iqAbs
      (boxEYAdd ⟨0, 0⟩ a b).2 : ℝ) * (boxXIQ a b).hi / (pS32 * pS32) by ring]
private theorem rC1_eq (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zC1 =
    let a1 := x2 + x3 - x4; let S := x1 + x2 + x3 + x4 + x5 + x6
    let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
    (4 * (x2 * x3) - a1 * a1) * (deltaX x1 x2 x3 x4 x5 x6 + x4 * Dp) - 4 * (x4 * deltaX x1 x2 x3 x4
      x5 x6) * a1 := by
  rw [evalZ6_zC1]; unfold deltaX; ring
private theorem rC2_eq (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zC2 =
    let a2 := x1 + x3 - x5; let S := x1 + x2 + x3 + x4 + x5 + x6
    let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
    let K2 := x3 * (2 * x3 + 3 * x6 - S) + (x2 - x4) * (x1 - x5)
    K2 * (deltaX x1 x2 x3 x4 x5 x6 + x4 * Dp) + 2 * (x4 * deltaX x1 x2 x3 x4 x5 x6) * a2 := by
  rw [evalZ6_zC2]; unfold deltaX; ring
private theorem rC3_eq (x1 x2 x3 x4 x5 x6 : ℝ) : evalZ6 x1 x2 x3 x4 x5 x6 zC3 =
    let a3 := x1 + x2 - x6; let S := x1 + x2 + x3 + x4 + x5 + x6
    let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
    let K3 := x2 * (2 * x2 + 3 * x5 - S) + (x3 - x4) * (x1 - x6)
    K3 * (deltaX x1 x2 x3 x4 x5 x6 + x4 * Dp) + 2 * (x4 * deltaX x1 x2 x3 x4 x5 x6) * a3 := by
  rw [evalZ6_zC3]; unfold deltaX; ring
private theorem coarseAbsC123_sound' {i1 i2 i3 i4 i5 i6 : IQ} {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : iqMem' i1 x1) (h2 : iqMem' i2 x2) (h3 : iqMem' i3 x3)
    (h4 : iqMem' i4 x4) (h5 : iqMem' i5 x5) (h6 : iqMem' i6 x6) :
    let ac := coarseAbsC123 i1 i2 i3 i4 i5 i6
    |evalZ6 x1 x2 x3 x4 x5 x6 zC1| ≤ (ac.1 : ℝ) / pS32 ∧
    |evalZ6 x1 x2 x3 x4 x5 x6 zC2| ≤ (ac.2.1 : ℝ) / pS32 ∧
    |evalZ6 x1 x2 x3 x4 x5 x6 zC3| ≤ (ac.2.2 : ℝ) / pS32 := by
  have ha1 := iqSub_mem' (iqAdd_mem' h2 h3) h4; have ha2 := iqSub_mem' (iqAdd_mem' h1 h3) h5
  have ha3 := iqSub_mem' (iqAdd_mem' h1 h2) h6; have hS := iqAdd_mem' (iqAdd_mem' (iqAdd_mem' h1 h2)
    h3) (iqAdd_mem' (iqAdd_mem' h4 h5) h6)
  have hDp := iqAdd_mem' (iqMul_mem' (iqSub_mem' h5 h3) (iqSub_mem' h2 h6))
    (iqMul_mem' h1 (iqSub_mem' (iqSub_mem' hS (iqMulInt_mem' 2 h1)) (iqMulInt_mem' 3 h4)))
  have hx23 := iqMul_mem' h2 h3; have ha1s := iqMul_mem' ha1 ha1; have hu := iqSub_mem'
    (iqMulInt_mem' 4 hx23) ha1s
  have hD := iqAdd_mem' (iqSub_mem' (iqSub_mem' (iqSub_mem' (iqMulInt_mem' 4 (iqMul_mem' h1 hx23))
    (iqMul_mem' h1 ha1s)) (iqMul_mem' h2 (iqMul_mem' ha2 ha2))) (iqMul_mem' h3 (iqMul_mem' ha3
      ha3)))
    (iqMul_mem' (iqMul_mem' ha1 ha2) ha3)
  have hK2 := iqAdd_mem' (iqMul_mem' h3 (iqSub_mem' (iqAdd_mem' (iqMulInt_mem' 2 h3) (iqMulInt_mem'
    3 h6)) hS))
    (iqMul_mem' (iqSub_mem' h2 h4) (iqSub_mem' h1 h5))
  have hK3 := iqAdd_mem' (iqMul_mem' h2 (iqSub_mem' (iqAdd_mem' (iqMulInt_mem' 2 h2) (iqMulInt_mem'
    3 h5)) hS))
    (iqMul_mem' (iqSub_mem' h3 h4) (iqSub_mem' h1 h6))
  have hDpx := iqAdd_mem' hD (iqMul_mem' h4 hDp); have hx4D := iqMul_mem' h4 hD; have hC1 :=
    iqSub_mem' (iqMul_mem' hu hDpx) (iqMul_mem' (iqMulInt_mem' 4 hx4D) ha1)
  have hC2 := iqAdd_mem' (iqMul_mem' hK2 hDpx) (iqMul_mem' (iqMulInt_mem' 2 hx4D) ha2); have hC3 :=
    iqAdd_mem' (iqMul_mem' hK3 hDpx) (iqMul_mem' (iqMulInt_mem' 2 hx4D) ha3)
  exact ⟨le_trans (le_of_eq (by rw [rC1_eq]; congr 1; unfold deltaX; push_cast; ring)) (iqAbs_mem'
    hC1),
         le_trans (le_of_eq (by rw [rC2_eq]; congr 1; unfold deltaX; push_cast; ring)) (iqAbs_mem'
           hC2),
         le_trans (le_of_eq (by rw [rC3_eq]; congr 1; unfold deltaX; push_cast; ring)) (iqAbs_mem'
           hC3)⟩
private theorem diffSqNonnegB_sound' {a2 b2 a3 b3 a4 : QR} (h : diffSqNonnegB a2 b2 a3 b3 a4 = true)
    {y2 y3 y4 : ℝ} (hy2l : (qrToQ a2 : ℝ) ≤ y2) (hy2h : y2 ≤ qrToQ b2)
    (hy3l : (qrToQ a3 : ℝ) ≤ y3) (hy3h : y3 ≤ qrToQ b3) (hy4l : (qrToQ a4 : ℝ) ≤ y4)
    (ha2 : 0 < (qrToQ a2 : ℝ)) (ha3 : 0 < (qrToQ a3 : ℝ)) (ha4 : 0 < (qrToQ a4 : ℝ)) :
    0 ≤ (y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) := by
  unfold diffSqNonnegB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hd2 : (0 : ℝ) < qrDen b2 := Int.cast_pos.mpr (qrDen_pos' b2); have hd3 : (0 : ℝ) < qrDen a3
    := Int.cast_pos.mpr (qrDen_pos' a3)
  have hd4 : (0 : ℝ) < qrDen a4 := Int.cast_pos.mpr (qrDen_pos' a4); have hd2' : (0 : ℝ) < qrDen a2
    := Int.cast_pos.mpr (qrDen_pos' a2)
  have hd3' : (0 : ℝ) < qrDen b3 := Int.cast_pos.mpr (qrDen_pos' b3); have hc1 : (qrToQ b2 : ℝ) *
    qrToQ b2 ≤ qrToQ a4 * qrToQ a4 + qrToQ a3 * qrToQ a3 := by
    rw [qrToQ_eq_div', qrToQ_eq_div', qrToQ_eq_div']
    have hr : ((b2.n : ℝ) * b2.n) * ((qrDen a4 : ℝ) * qrDen a4 * qrDen a3 * qrDen a3) ≤
        ((a4.n : ℝ) * a4.n * qrDen a3 * qrDen a3 + (a3.n : ℝ) * a3.n * qrDen a4 * qrDen a4) *
          ((qrDen b2 : ℝ) * qrDen b2) := by exact_mod_cast h.1
    have hd := div_le_div_of_nonneg_right hr (show 0 ≤ ((qrDen b2 : ℝ) * qrDen b2) * ((qrDen a4 : ℝ)
      * qrDen a4 * qrDen a3 * qrDen a3) by positivity)
    have hl : ((b2.n : ℝ) * b2.n) * ((qrDen a4 : ℝ) * qrDen a4 * qrDen a3 * qrDen a3) / (((qrDen b2
      : ℝ) * qrDen b2) * ((qrDen a4 : ℝ) * qrDen a4 * qrDen a3 * qrDen a3)) = (b2.n : ℝ) / qrDen b2
      * (b2.n / qrDen b2) := by field_simp
    have hrr : ((a4.n : ℝ) * a4.n * qrDen a3 * qrDen a3 + (a3.n : ℝ) * a3.n * qrDen a4 * qrDen a4) *
      ((qrDen b2 : ℝ) * qrDen b2) / (((qrDen b2 : ℝ) * qrDen b2) * ((qrDen a4 : ℝ) * qrDen a4 *
      qrDen a3 * qrDen a3)) = (a4.n : ℝ) / qrDen a4 * (a4.n / qrDen a4) + (a3.n : ℝ) / qrDen a3 *
      (a3.n / qrDen a3) := by field_simp
    linarith
  have hc2 : (qrToQ b3 : ℝ) * qrToQ b3 ≤ qrToQ a4 * qrToQ a4 + qrToQ a2 * qrToQ a2 := by
    rw [qrToQ_eq_div', qrToQ_eq_div', qrToQ_eq_div']
    have hr : ((b3.n : ℝ) * b3.n) * ((qrDen a4 : ℝ) * qrDen a4 * qrDen a2 * qrDen a2) ≤
        ((a4.n : ℝ) * a4.n * qrDen a2 * qrDen a2 + (a2.n : ℝ) * a2.n * qrDen a4 * qrDen a4) *
          ((qrDen b3 : ℝ) * qrDen b3) := by exact_mod_cast h.2
    have hd := div_le_div_of_nonneg_right hr (show 0 ≤ ((qrDen b3 : ℝ) * qrDen b3) * ((qrDen a4 : ℝ)
      * qrDen a4 * qrDen a2 * qrDen a2) by positivity)
    have hl : ((b3.n : ℝ) * b3.n) * ((qrDen a4 : ℝ) * qrDen a4 * qrDen a2 * qrDen a2) / (((qrDen b3
      : ℝ) * qrDen b3) * ((qrDen a4 : ℝ) * qrDen a4 * qrDen a2 * qrDen a2)) = (b3.n : ℝ) / qrDen b3
      * (b3.n / qrDen b3) := by field_simp
    have hrr : ((a4.n : ℝ) * a4.n * qrDen a2 * qrDen a2 + (a2.n : ℝ) * a2.n * qrDen a4 * qrDen a4) *
      ((qrDen b3 : ℝ) * qrDen b3) / (((qrDen b3 : ℝ) * qrDen b3) * ((qrDen a4 : ℝ) * qrDen a4 *
      qrDen a2 * qrDen a2)) = (a4.n : ℝ) / qrDen a4 * (a4.n / qrDen a4) + (a2.n : ℝ) / qrDen a2 *
      (a2.n / qrDen a2) := by field_simp
    linarith
  have h22 : y2 * y2 ≤ y4 * y4 + y3 * y3 := by
    have hb2 := mul_self_le_mul_self (le_trans ha2.le hy2l) hy2h
    have ha3' := mul_self_le_mul_self ha3.le hy3l
    have ha4' := mul_self_le_mul_self ha4.le hy4l
    linarith only [hc1, hb2, ha3', ha4']
  have h33 : y3 * y3 ≤ y4 * y4 + y2 * y2 := by
    have hb3 := mul_self_le_mul_self (le_trans ha3.le hy3l) hy3h
    have ha2' := mul_self_le_mul_self ha2.le hy2l
    have ha4' := mul_self_le_mul_self ha4.le hy4l
    linarith only [hc2, hb3, ha2', ha4']
  have hfac : (y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) =
      (y4 * y4 + y3 * y3 - y2 * y2) * (y4 * y4 + y2 * y2 - y3 * y3) := by ring
  rw [hfac]; exact mul_nonneg (sub_nonneg.mpr h22) (sub_nonneg.mpr h33)
private theorem uy2_alg (cLin y1 y2 y3 y4 y5 y6 : ℝ) (hy4 : y4 ≠ 0) (hd : deltaY y1 y2 y3 y4 y5 y6 ≠
  0) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    y4 * deltaY y1 y2 y3 y4 y5 y6 * uy2Core cLin y1 y2 y3 y4 y5 y6 =
      2 * y2 * y3 *
        (y4 * (rho y1 * y1 * evalZ6 x1 x2 x3 x4 x5 x6 zC1 +
               rho y2 * y2 * evalZ6 x1 x2 x3 x4 x5 x6 zC2 +
               rho y3 * y3 * evalZ6 x1 x2 x3 x4 x5 x6 zC3) +
         cLin * (x4 * x4 - (x2 - x3) * (x2 - x3)) * deltaY y1 y2 y3 y4 y5 y6 * Real.sqrt (deltaY y1
           y2 y3 y4 y5 y6)) := by
  dsimp only; rw [rC1_eq, rC2_eq, rC3_eq]
  have hD_eq : deltaY y1 y2 y3 y4 y5 y6 = deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) :=
    rfl
  have hM : mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 *
        (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         (y4*y4) * deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) -
      2 * (y4*y4) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) *
        mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 =
      2 * y2 * y3 * (rho y1 * y1 * evalZ6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) zC1 +
                     rho y2 * y2 * evalZ6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) zC2 +
                     rho y3 * y3 * evalZ6 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) zC3) := by
    rw [rC1_eq, rC2_eq, rC3_eq]; unfold mPolyCore mpPolyCore deltaX deltaX4; ring
  unfold uy2Core
  have hsq_eq : ∀ z : ℝ, z ^ 2 = z * z := fun z => sq z
  have hd_x : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≠ 0 := by rwa [←
    hD_eq]
  by_cases hc : cLin = 0
  · subst hc; simp only [↓reduceIte, zero_mul, add_zero, hD_eq, ← div_eq_mul_inv]
    have h0 : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        (mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 *
          (1 + y4 * y4 * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
            deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) -
          2 * (y4 * y4) * mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6) =
        mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 *
          (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
            y4 * y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) -
          2 * (y4 * y4) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
            mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 := by
      rw [mul_sub, mul_left_comm _ (mPolyCore _ _ _ _ _ _ _ _ _), mul_add, mul_one,
          mul_left_comm (deltaX _ _ _ _ _ _) (y4 * y4), mul_div_cancel₀ _ hd_x]; ring
    rw [rC1_eq, rC2_eq, rC3_eq] at hM
    linear_combination y4 * h0 + y4 * hM
  · simp only [hc, ↓reduceIte, hD_eq, ← div_eq_mul_inv]
    have h1 : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        (mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 *
          (1 + y4 * y4 * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
            deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) -
          2 * (y4 * y4) * mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6) =
        mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 *
          (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) +
            y4 * y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) -
          2 * (y4 * y4) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
            mpPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 := by
      rw [mul_sub, mul_left_comm _ (mPolyCore _ _ _ _ _ _ _ _ _), mul_add, mul_one,
          mul_left_comm (deltaX _ _ _ _ _ _) (y4 * y4), mul_div_cancel₀ _ hd_x]; ring
    rw [rC1_eq, rC2_eq, rC3_eq] at hM
    linear_combination y4 * h1 + y4 * hM +
      (2 * y2 * y3 * cLin * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) *
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) *
        Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) *
          mul_inv_cancel₀ hy4
private theorem sqrt_le_amgm' {D s0 : ℝ} (hD : 0 < D) (hs0 : 0 < s0) : Real.sqrt D ≤ (s0 + D / s0) /
  2 := by
  have hsq : 0 ≤ (Real.sqrt D - s0) ^ 2 := sq_nonneg _; have hs : Real.sqrt D ^ 2 = D :=
    Real.sq_sqrt (le_of_lt hD)
  have hexp : (Real.sqrt D - s0) ^ 2 = Real.sqrt D ^ 2 - 2 * s0 * Real.sqrt D + s0 * s0 := by ring
  have h2s : 2 * s0 * Real.sqrt D ≤ s0 * s0 + D := by linarith only [hsq, hs, hexp]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith only [(le_div_iff₀ hs0).mpr (show (2 * Real.sqrt D - s0) * s0 ≤ D by linarith only
    [h2s])]
private theorem modeOkB_sound {mode : Nat} {a6 b6 : QR} (hm : modeOkB mode a6 b6 = true)
    {y6 : ℝ} (hy6 : (qrToQ a6 : ℝ) ≤ y6 ∧ y6 ≤ qrToQ b6) :
    match mode with
    | 0 => |y6 * y6 - 8| ≤ (dx5MaxNum : ℝ) / dx5MaxDen ∧ 0 ≤ y6 * y6 ∧ y6 * y6 ≤ 9
    | 1 => y6 * y6 = 9
    | 2 => y6 * y6 = 3969 / 625
    | _ => False := by
  revert hm
  cases mode with
  | zero =>
    intro hm
    unfold modeOkB at hm; simp only [Bool.and_eq_true] at hm
    have hlo : (qrToQ qrS8Lo5 : ℝ) ≤ y6 := le_trans (by exact_mod_cast (qrVal_le _ _).mp hm.1) hy6.1
    have hhi : y6 ≤ (qrToQ qrS8Hi5 : ℝ) := le_trans hy6.2 (by exact_mod_cast (qrVal_le _ _).mp hm.2)
    have hlo' : (1414213562373 / 500000000000 : ℝ) ≤ y6 := by
      have : (1414213562373 / 500000000000 : ℝ) = (qrToQ qrS8Lo5 : ℝ) := by
        rw [qrToQ_eq_div']
        norm_num [qrS8Lo5, qrDen]
      linarith only [hlo, this]
    have hhi' : y6 ≤ (2828427124747 / 1000000000000 : ℝ) := by
      have : (qrToQ qrS8Hi5 : ℝ) = (2828427124747 / 1000000000000 : ℝ) := by
        rw [qrToQ_eq_div']
        norm_num [qrS8Hi5, qrDen]
      linarith only [hhi, this]
    have hy6_nn : 0 ≤ y6 := by linarith only [hlo']
    have hlo_sq : (1414213562373 / 500000000000 : ℝ) ^ 2 ≤ y6 * y6 := by
      rw [pow_two]; exact mul_self_le_mul_self (by norm_num) hlo'
    have hhi_sq : y6 * y6 ≤ (2828427124747 / 1000000000000 : ℝ) ^ 2 := by
      rw [pow_two]; exact mul_self_le_mul_self hy6_nn hhi'
    refine ⟨?_, mul_self_nonneg y6, by norm_num at hhi_sq; linarith only [hhi_sq]⟩
    rw [abs_le]; norm_num [dx5MaxNum, dx5MaxDen] at hlo_sq hhi_sq ⊢
    exact ⟨by linarith only [hlo_sq], by linarith only [hhi_sq]⟩
  | succ m =>
    cases m with
    | zero =>
      intro hm
      unfold modeOkB at hm; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
      have ha : (qrToQ a6 : ℝ) = 3 := by
        rw [qrToQ_eq_div', hm.1]
        push_cast
        field_simp [ne_of_gt (Int.cast_pos.mpr (qrDen_pos' a6))]
      have hb : (qrToQ b6 : ℝ) = 3 := by
        rw [qrToQ_eq_div', hm.2]
        push_cast
        field_simp [ne_of_gt (Int.cast_pos.mpr (qrDen_pos' b6))]
      have : y6 = 3 := le_antisymm (by linarith only [hy6.2, hb]) (by linarith only [hy6.1, ha])
      change y6 * y6 = 9; rw [this]; norm_num
    | succ m =>
      cases m with
      | zero =>
        intro hm
        unfold modeOkB at hm; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
        have ha : (qrToQ a6 : ℝ) = 63 / 25 := by
          rw [qrToQ_eq_div']; have hd : (qrDen a6 : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr (qrDen_pos'
            a6))
          have : (25 : ℝ) * a6.n = 63 * qrDen a6 := by exact_mod_cast hm.1
          field_simp [hd]; linarith only [this]
        have hb : (qrToQ b6 : ℝ) = 63 / 25 := by
          rw [qrToQ_eq_div']; have hd : (qrDen b6 : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr (qrDen_pos'
            b6))
          have : (25 : ℝ) * b6.n = 63 * qrDen b6 := by exact_mod_cast hm.2
          field_simp [hd]; linarith only [this]
        have : y6 = 63 / 25 := le_antisymm (by linarith only [hy6.2, hb]) (by linarith only [hy6.1,
          ha])
        change y6 * y6 = 3969 / 625; rw [this]; norm_num
      | succ _ => intro hm; simp [modeOkB] at hm
private theorem hasDegS6_emb_pin5 (m1A m1B m2A m2B m3A m3B : SN) (c1 c2 c3 : ZP5)
    (h1 : hasDegZ6 5 (embZ5 c1) = true) (h2 : hasDegZ6 5 (embZ5 c2) = true) (h3 : hasDegZ6 5 (embZ5
      c3) = true) :
    hasDegS6 6 (embS5 (addS5K (addS5K (mulLinZS0At5K m1A m1B c1) (mulLinZS1At5K m2A m2B c2))
      (mulLinZS2At5K m3A m3B c3))) = true := by
  rw [embS5_add, embS5_add, embS5_mulLinZS0, embS5_mulLinZS1, embS5_mulLinZS2]
  exact hasDegS6_add 6 _ _ (hasDegS6_add 6 _ _ (hasDegS6_mulLinZS0 m1A m1B 5 _ h1)
    (hasDegS6_mulLinZS1 m2A m2B 5 _ h2))
    (hasDegS6_mulLinZS2 m3A m3B 5 _ h3)
private theorem hasDegS6_emb_tot (l4A l4B : Nat) (pin : S5) (q0s q1s : SN) (q0 q1 : ZP5) (isZeroC :
  Bool)
    (hp : hasDegS6 6 (embS5 pin) = true) (hq0 : hasDegZ6 5 (embZ5 q0) = true) (hq1 : hasDegZ6 8
      (embZ5 q1) = true) :
    hasDegS6 (if isZeroC then 7 else 8) (embS5 (Bool.casesOn isZeroC (addS5K (mulLinS2At5K l4A l4B
      pin) (addS5K (scZS5K q0s q0) (scZS5K q1s q1))) (mulLinS2At5K l4A l4B pin))) = true := by
  have hpd : hasDegS6 7 (embS5 (mulLinS2At5K l4A l4B pin)) = true := by
    rw [embS5_mulLinS2]; exact hasDegS6_mulLinS3 l4A l4B 6 _ hp
  cases isZeroC with
  | true => exact hpd
  | false =>
    dsimp only; rw [embS5_add, embS5_add, embS5_scZS, embS5_scZS]
    exact hasDegS6_add 8 _ _ (hasDegS6_mono 7 8 _ (by omega) hpd)
      (hasDegS6_add 8 _ _ (hasDegS6_mono 5 8 _ (by omega) (hasDegS6_scZS q0s 5 _ hq0))
        (hasDegS6_scZS q1s 8 _ hq1))
private theorem rounded_error_product (err c : ℝ) (dI acI : Int)
    (hdI : |err| ≤ (dI : ℝ) / pS32) (hacI : |c| ≤ (acI : ℝ) / pS32) :
    |err * c| ≤ (pCl32 (dI * acI) : ℝ) / pS32 := by
  have h1 := mul_le_mul hdI hacI (abs_nonneg c) (le_trans (abs_nonneg err) hdI)
  have h2 := le_pCl32' (dI * acI); push_cast at h2; rw [abs_mul]
  linarith only [show (dI : ℝ) / pS32 * ((acI : ℝ) / pS32) = (dI : ℝ) * acI / (pS32 * pS32) by
    ring, h1, h2]

private theorem rounded_scaled_error {L error : ℝ} {Lhi total : Int}
    (hL : 0 < L) (hLhi : L ≤ (Lhi : ℝ) / pS32)
    (herr : |error| ≤ (total : ℝ) / pS32) :
    |L * error| ≤ ((Nat.mul (pCl32 (Lhi * total)).toNat pSh16N : Nat) : ℝ) / pS48N := by
  have hLhi_nn := le_trans (le_of_lt hL) hLhi
  have h32 : |L * error| ≤ (pCl32 (Lhi * total) : ℝ) / pS32 := by
    rw [abs_mul, abs_of_pos hL]
    have hmul := mul_le_mul hLhi herr (abs_nonneg _) hLhi_nn
    have hcl := le_pCl32' (Lhi * total)
    push_cast at hcl
    linarith only [hmul, hcl, show (Lhi : ℝ) / pS32 * ((total : ℝ) / pS32) =
      (Lhi : ℝ) * total / (pS32 * pS32) by ring]
  have hnn : 0 ≤ pCl32 (Lhi * total) := by
    have h : (0 : ℝ) ≤ (pCl32 (Lhi * total) : ℝ) / pS32 := le_trans (abs_nonneg _) h32
    exact_mod_cast ((div_nonneg_iff.mp h).elim (fun h => h.1)
      (fun h => by linarith only [h.2, pS32_pos]))
  have h48 : ((Nat.mul (pCl32 (Lhi * total)).toNat pSh16N : Nat) : ℝ) / pS48N =
      (pCl32 (Lhi * total) : ℝ) / pS32 := by
    rw [nat_mul_eq, Nat.cast_mul, pSh16_eq, pS48_eq_mul,
      show ((pCl32 (Lhi * total)).toNat : ℝ) = (pCl32 (Lhi * total) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg hnn]
    field_simp [show (pSh16I : ℝ) ≠ 0 by norm_num [pSh16I]]
  rwa [h48]

private theorem uy2_positive_from_lower_bound
    {cLin : QR} {y1 y2 y3 y4 y5 y6 L4 Q : ℝ}
    (hy2_pos : 0 < y2) (hy3_pos : 0 < y3) (hy4_pos : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hL4_pos : 0 < L4) (hL4_le_y4 : L4 ≤ y4) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    let D := deltaX x1 x2 x3 x4 x5 x6
    let Ptrue := rho y1 * y1 * evalZ6 x1 x2 x3 x4 x5 x6 zC1 +
      rho y2 * y2 * evalZ6 x1 x2 x3 x4 x5 x6 zC2 +
      rho y3 * y3 * evalZ6 x1 x2 x3 x4 x5 x6 zC3
    (Q ≤ (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D * Real.sqrt D ∧ Q ≤ 0) →
    ∀ sc : ℝ, 0 < sc → 0 < sc * (L4 * Ptrue + if (cLin.n == 0) = true then 0 else Q) →
      0 < uy2Core (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 := by
  intro x1 x2 x3 x4 x5 x6 D Ptrue hQ_amgm_bound sc hsc hpos
  have hbase := (mul_pos_iff_of_pos_left hsc).mp hpos
  have hnum : 0 < y4 * Ptrue + (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D *
    Real.sqrt D := by
    by_cases hc0 : (cLin.n == 0) = true
    · simp only [hc0, ↓reduceIte, add_zero] at hbase
      have hcr0 : (qrToQ cLin : ℝ) = 0 := by rw [qrToQ_eq_div', beq_iff_eq.mp hc0]; simp
      rw [hcr0]; simp only [zero_mul, add_zero]
      exact mul_pos hy4_pos ((mul_pos_iff_of_pos_left hL4_pos).mp hbase)
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hbase
      have hLP : 0 < L4 * Ptrue := by linarith only [hbase, hQ_amgm_bound.2]
      have hPt : 0 < Ptrue := (mul_pos_iff_of_pos_left hL4_pos).mp hLP
      linarith only [hbase, mul_le_mul_of_nonneg_right hL4_le_y4 (le_of_lt hPt), hQ_amgm_bound.1]
  have halg := uy2_alg (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 (ne_of_gt hy4_pos) (ne_of_gt hd)
  exact (mul_pos_iff_of_pos_left (mul_pos hy4_pos hd)).mp (by
    rw [halg]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hy2_pos) hy3_pos) hnum)

private theorem rounded_slice_mvt_error
    {x1 x2 x3 x4 x5 x6 L4 Pmid8 Pmid : ℝ}
    {q0s q1s : SN} {l4Hi ey1Hi ey2Hi ey3Hi : Int}
    (hl4Hi_nn : 0 ≤ (l4Hi : ℝ) / pS32)
    (he1Hi_nn : 0 ≤ (ey1Hi : ℝ) / pS32)
    (he2Hi_nn : 0 ≤ (ey2Hi : ℝ) / pS32)
    (he3Hi_nn : 0 ≤ (ey3Hi : ℝ) / pS32)
    (hdq0 : |evalZ6 x1 x2 x3 x4 x5 x6 zQ0 - evalZ6 x1 x2 x3 x4 x5 8 zQ0| ≤
      |x6 - 8| * (mvtQ0At79 : ℝ))
    (hdq1 : |evalZ6 x1 x2 x3 x4 x5 x6 zQ1 - evalZ6 x1 x2 x3 x4 x5 8 zQ1| ≤
      |x6 - 8| * (mvtQ1At79 : ℝ))
    (hdx5 : |x6 - 8| ≤ (dx5MaxNum : ℝ) / dx5MaxDen) :
    let mvtP32 := pCl32 (l4Hi * (ey1Hi * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi * mvtC3At79))
    |L4 * (Pmid8 - Pmid)| ≤ |x6 - 8| * ((mvtP32 : ℝ) / pS32) →
∀ (isZ : Bool),
        let q0Abs : Int := if isZ then 0 else (snAbsK q0s : Int)
      let q1Abs : Int := if isZ then 0 else (snAbsK q1s : Int)
      let extra : Nat := (iClDiv (dx5MaxNum * (mvtP32 * pSh16I + (q0Abs * mvtQ0At79 + q1Abs *
        mvtQ1At79))) dx5MaxDen).toNat
      |L4 * (Pmid8 - Pmid)| + (if isZ then 0 else |snVal q0s * (evalZ6 x1 x2 x3 x4 x5 8 zQ0 -
        evalZ6 x1 x2 x3 x4 x5 x6 zQ0) + snVal q1s * (evalZ6 x1 x2 x3 x4 x5 8 zQ1 - evalZ6 x1 x2 x3
        x4 x5 x6 zQ1)|) ≤
        (extra : ℝ) / pS48N := by
  intro mvtP32 hLP8 isZ
  dsimp only
  have hP48 : (mvtP32 : ℝ) / pS32 = ((mvtP32 * pSh16I : Int) : ℝ) / pS48N := by
    rw [pS48_eq_mul]; push_cast; field_simp [show (pSh16I : ℝ) ≠ 0 by norm_num [pSh16I]]
  have hQ_part : (if isZ then (0 : ℝ) else |snVal q0s * (evalZ6 x1 x2 x3 x4 x5 8 zQ0 - evalZ6 x1
    x2 x3 x4 x5 x6 zQ0) + snVal q1s * (evalZ6 x1 x2 x3 x4 x5 8 zQ1 - evalZ6 x1 x2 x3 x4 x5 x6
    zQ1)|) ≤
      |x6 - 8| * ((((if isZ then (0 : Int) else (snAbsK q0s : Int)) * mvtQ0At79 + (if isZ then (0
        : Int) else (snAbsK q1s : Int)) * mvtQ1At79) : Int) : ℝ) / pS48N := by
    cases isZ with
    | true => simp
    | false =>
      have ht := abs_add_le (snVal q0s * (evalZ6 x1 x2 x3 x4 x5 8 zQ0 - evalZ6 x1 x2 x3 x4 x5 x6
        zQ0))
        (snVal q1s * (evalZ6 x1 x2 x3 x4 x5 8 zQ1 - evalZ6 x1 x2 x3 x4 x5 x6 zQ1))
      simp only [abs_mul, abs_sub_comm (evalZ6 x1 x2 x3 x4 x5 8 _), snVal_abs] at ht
      have h1 := mul_le_mul_of_nonneg_left hdq0 (div_nonneg (Nat.cast_nonneg (snAbs q0s))
        (le_of_lt pS48_pos))
      have h2 := mul_le_mul_of_nonneg_left hdq1 (div_nonneg (Nat.cast_nonneg (snAbs q1s))
        (le_of_lt pS48_pos))
      have hq_eq : (snAbs q0s : ℝ) / pS48N * (|x6 - 8| * (mvtQ0At79 : ℝ)) =
          |x6 - 8| * ((snAbs q0s : ℝ) * mvtQ0At79) / pS48N := by ring
      have hdist : |x6 - 8| * (((snAbs q0s : ℝ) * mvtQ0At79 + (snAbs q1s : ℝ) * mvtQ1At79)) /
        pS48N =
          |x6 - 8| * ((snAbs q0s : ℝ) * mvtQ0At79) / pS48N + |x6 - 8| * ((snAbs q1s : ℝ) *
            mvtQ1At79) / pS48N := by ring
      simp only [Bool.false_eq_true, ↓reduceIte, snAbsK_eq']; push_cast
      linarith only [ht, h1, h2, hq_eq, hdist,
        show (snAbs q1s : ℝ) / pS48N * (|x6 - 8| * (mvtQ1At79 : ℝ)) =
          |x6 - 8| * ((snAbs q1s : ℝ) * mvtQ1At79) / pS48N by ring]
  set totI : Int := mvtP32 * pSh16I + ((if isZ then 0 else (snAbsK q0s : Int)) * mvtQ0At79 + (if
    isZ then 0 else (snAbsK q1s : Int)) * mvtQ1At79)
  have htot_nn : 0 ≤ totI := by
    have hl4_nn : 0 ≤ l4Hi := by exact_mod_cast ((div_nonneg_iff.mp hl4Hi_nn).elim (fun h =>
      h.1) (fun h => by linarith only [h.2, pS32_pos]))
    have he1_nn : 0 ≤ ey1Hi := by
      exact_mod_cast ((div_nonneg_iff.mp he1Hi_nn).elim (fun h => h.1)
        (fun h => by linarith only [h.2, pS32_pos]))
    have he2_nn : 0 ≤ ey2Hi := by
      exact_mod_cast ((div_nonneg_iff.mp he2Hi_nn).elim (fun h => h.1)
        (fun h => by linarith only [h.2, pS32_pos]))
    have he3_nn : 0 ≤ ey3Hi := by
      exact_mod_cast ((div_nonneg_iff.mp he3Hi_nn).elim (fun h => h.1)
        (fun h => by linarith only [h.2, pS32_pos]))
    have hmvt_nn : 0 ≤ mvtP32 := by
      dsimp [mvtP32]; have hc := le_pCl32' (l4Hi * (ey1Hi * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi
        * mvtC3At79))
      push_cast at hc
      have hnn : 0 ≤ (l4Hi : ℝ) * ((ey1Hi : ℝ) * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi * mvtC3At79)
        / ((pS32 : ℝ) * pS32) := by
        have h1 : (0 : ℝ) ≤ mvtC1At79 := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ mvtC2At79 := Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ mvtC3At79 := Nat.cast_nonneg _
        have hl4r : (0 : ℝ) ≤ l4Hi := by exact_mod_cast hl4_nn
        have he1r : (0 : ℝ) ≤ ey1Hi := by exact_mod_cast he1_nn
        have he2r : (0 : ℝ) ≤ ey2Hi := by exact_mod_cast he2_nn
        have he3r : (0 : ℝ) ≤ ey3Hi := by exact_mod_cast he3_nn
        exact div_nonneg (mul_nonneg hl4r (add_nonneg (add_nonneg (mul_nonneg he1r h1)
          (mul_nonneg he2r h2)) (mul_nonneg he3r h3))) (mul_nonneg (le_of_lt pS32_pos) (le_of_lt
          pS32_pos))
      have hdiv_nn : 0 ≤ (pCl32 (l4Hi * (ey1Hi * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi *
        mvtC3At79)) : ℝ) / pS32 := le_trans hnn hc
      exact_mod_cast ((div_nonneg_iff.mp hdiv_nn).elim (fun h => h.1) (fun h => by linarith only
        [h.2, pS32_pos]))
    have hp16_nn : (0 : Int) ≤ pSh16I := by decide
    have hq0_nn : (0 : Int) ≤ mvtQ0At79 := by decide
    have hq1_nn : (0 : Int) ≤ mvtQ1At79 := by decide
    dsimp [totI]
    cases isZ
    · exact add_nonneg (mul_nonneg hmvt_nn hp16_nn) (add_nonneg (mul_nonneg (Int.natCast_nonneg
      _) hq0_nn) (mul_nonneg (Int.natCast_nonneg _) hq1_nn))
    · exact add_nonneg (mul_nonneg hmvt_nn hp16_nn) (by simp)
  have hcl := le_iClDiv (dx5MaxNum * totI) dx5MaxDen (by decide)
  have hcnn : 0 ≤ iClDiv (dx5MaxNum * totI) dx5MaxDen := by
    have h1 : (0 : ℝ) ≤ (dx5MaxNum * totI : Int) / (dx5MaxDen : ℝ) := by
      push_cast; dsimp [dx5MaxNum, dx5MaxDen]
      exact div_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast htot_nn)) (by norm_num)
    exact_mod_cast le_trans h1 hcl
  have heq_tn : (((iClDiv (dx5MaxNum * totI) dx5MaxDen).toNat : Nat) : ℝ) = (iClDiv (dx5MaxNum *
    totI) dx5MaxDen : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hcnn
  have htot_r_nn : 0 ≤ (totI : ℝ) / pS48N := div_nonneg (by exact_mod_cast htot_nn) (le_of_lt
    pS48_pos)
  have hmul := mul_le_mul_of_nonneg_right hdx5 htot_r_nn
  rw [hP48] at hLP8
  have hstep : |L4 * (Pmid8 - Pmid)| + (if isZ then 0 else |snVal q0s * (evalZ6 x1 x2 x3 x4 x5 8
    zQ0 - evalZ6 x1 x2 x3 x4 x5 x6 zQ0) + snVal q1s * (evalZ6 x1 x2 x3 x4 x5 8 zQ1 - evalZ6 x1
    x2 x3 x4 x5 x6 zQ1)|) ≤ |x6 - 8| * ((totI : ℝ) / pS48N) := by
    have ht_eq : (totI : ℝ) = ((mvtP32 * pSh16I : Int) : ℝ) + ((((if isZ then (0 : Int) else
      (snAbsK q0s : Int)) * mvtQ0At79 + (if isZ then (0 : Int) else (snAbsK q1s : Int)) *
      mvtQ1At79) : Int) : ℝ) := by
      dsimp [totI]; push_cast; rfl
    linarith only [hLP8, hQ_part, show |x6 - 8| * ((totI : ℝ) / pS48N) = |x6 - 8| * (((mvtP32 *
      pSh16I : Int) : ℝ) / pS48N) + |x6 - 8| * ((((if isZ then (0 : Int) else (snAbsK q0s :
      Int)) * mvtQ0At79 + (if isZ then (0 : Int) else (snAbsK q1s : Int)) * mvtQ1At79) : Int) : ℝ)
      / pS48N by rw [ht_eq]; ring]
  rw [heq_tn]; push_cast at hcl
  have hcl' : (dx5MaxNum : ℝ) * totI / dx5MaxDen / pS48N ≤ (iClDiv (dx5MaxNum * totI) dx5MaxDen
    : ℝ) / pS48N :=
    div_le_div_of_nonneg_right hcl (le_of_lt pS48_pos)
  linarith only [hstep, hmul, hcl', show (dx5MaxNum : ℝ) / dx5MaxDen * ((totI : ℝ) / pS48N) =
    (dx5MaxNum : ℝ) * totI / dx5MaxDen / pS48N by ring]

private theorem rounded_amgm_correction
    {cLin s0 : QR} {x1 x2 x3 x4 x5 x6 : ℝ} {q0s q1s : SN}
    (hc_r : (qrToQ cLin : ℝ) ≤ 0) (hs0_r : 0 < (qrToQ s0 : ℝ))
    (hdiff_nn : 0 ≤ x4 * x4 - (x2 - x3) * (x2 - x3))
    (hD_pos : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hq0_le : snVal q0s ≤ (qrToQ cLin : ℝ) * qrToQ s0 / 2)
    (hq1_le : snVal q1s ≤ (qrToQ cLin : ℝ) / (2 * qrToQ s0)) :
    let D := deltaX x1 x2 x3 x4 x5 x6
    (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D * Real.sqrt D ≥
      snVal q0s * evalZ6 x1 x2 x3 x4 x5 x6 zQ0 + snVal q1s * evalZ6 x1 x2 x3 x4 x5 x6 zQ1 ∧
      snVal q0s * evalZ6 x1 x2 x3 x4 x5 x6 zQ0 + snVal q1s * evalZ6 x1 x2 x3 x4 x5 x6 zQ1 ≤ 0 := by
  intro D
  rw [evalZ6_zQ0, evalZ6_zQ1]
  have hDeq : 4 * (x1 * (x2 * x3)) - x1 * ((x2 + x3 - x4) * (x2 + x3 - x4)) - x2 * ((x1 + x3 - x5)
    * (x1 + x3 - x5)) - x3 * ((x1 + x2 - x6) * (x1 + x2 - x6)) + (x2 + x3 - x4) * (x1 + x3 - x5) *
    (x1 + x2 - x6) = D := by dsimp [D]; unfold deltaX; ring
  simp only [hDeq]
  have hQ0_nn : 0 ≤ (x4 * x4 - (x2 - x3) * (x2 - x3)) * D := mul_nonneg hdiff_nn (le_of_lt hD_pos)
  have hQ1_nn : 0 ≤ (x4 * x4 - (x2 - x3) * (x2 - x3)) * D * D := mul_nonneg hQ0_nn (le_of_lt
    hD_pos)
  have h1 := mul_le_mul_of_nonneg_right hq0_le hQ0_nn
  have h2 := mul_le_mul_of_nonneg_right hq1_le hQ1_nn
  set Qamgm := ((qrToQ cLin : ℝ) * qrToQ s0 / 2) * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * D) +
    ((qrToQ cLin : ℝ) / (2 * qrToQ s0)) * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * D * D)
  have hfac : Qamgm = (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D * ((qrToQ s0 + D /
    qrToQ s0) / 2) := by
    dsimp [Qamgm]; field_simp [ne_of_gt hs0_r]
  have hcoef : (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc_r hdiff_nn) (le_of_lt
      hD_pos)
  have hle_true := mul_le_mul_of_nonpos_left (sqrt_le_amgm' hD_pos hs0_r) hcoef
  have hnp := mul_nonpos_of_nonpos_of_nonneg hcoef (div_nonneg (add_nonneg (le_of_lt hs0_r)
    (div_nonneg (le_of_lt hD_pos) (le_of_lt hs0_r))) (by norm_num : (0 : ℝ) ≤ 2))
  have hsum_le : snVal q0s * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * D) + snVal q1s * ((x4 * x4 - (x2
    - x3) * (x2 - x3)) * D * D) ≤ Qamgm := add_le_add h1 h2
  exact ⟨le_trans hsum_le (hfac ▸ hle_true), le_trans hsum_le (hfac ▸ hnp)⟩

private theorem shifted_slice_lower_bound
    {useQuad : Bool} (cw1 cw2 cw3 cw4 cw5 : Nat × Nat)
    {x1 x2 x3 x4 x5 : ℝ} {X : Nat} :
    let u1 := x1 - (cw1.1 : ℝ) / pS48N
    let u2 := x2 - (cw2.1 : ℝ) / pS48N
    let u3 := x3 - (cw3.1 : ℝ) / pS48N
    let u4 := x4 - (cw4.1 : ℝ) / pS48N
    let u5 := x5 - (cw5.1 : ℝ) / pS48N
    |u1| ≤ (cw1.2 : ℝ) / pS48N → |u1| ≤ X →
    |u2| ≤ (cw2.2 : ℝ) / pS48N → |u2| ≤ X →
    |u3| ≤ (cw3.2 : ℝ) / pS48N → |u3| ≤ X →
    |u4| ≤ (cw4.2 : ℝ) / pS48N → |u4| ≤ X →
    |u5| ≤ (cw5.2 : ℝ) / pS48N → |u5| ≤ X →
    |x1| ≤ X → |x2| ≤ X → |x3| ≤ X → |x4| ≤ X → |x5| ≤ X →
    |(0 : ℝ)| ≤ X →
    ∀ (err : Nat) (tot : S5) (maxDeg : Nat), hasDegS6 maxDeg (embS5 tot) = true →
    Bool.casesOn useQuad (checkBound0S5K err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 (shift5DK cw1.1 cw2.1
      cw3.1 cw4.1 cw5.1 cw5.2 tot))
      (checkQuadS5K err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 (shift5DK cw1.1 cw2.1 cw3.1 cw4.1 cw5.1
        cw5.2 tot)) = true →
    (err : ℝ) / pS48N < evalS6 x1 x2 x3 x4 x5 0 (embS5 tot) + (sh5Err6 X maxDeg : ℝ) / pS48N +
      (ax5Err6 X maxDeg : ℝ) / pS48N := by
  intro u1 u2 u3 u4 u5 hu1_w hu1X hu2_w hu2X hu3_w hu3X hu4_w hu4X hu5_w hu5X
    hx1X hx2X hx3X hx4X hx5X h0X err tot maxDeg hdeg hts
  have hx1_eq : x1 = (cw1.1 : ℝ) / pS48N + u1 := by
    dsimp only [u1]
    ring
  have hx2_eq : x2 = (cw2.1 : ℝ) / pS48N + u2 := by
    dsimp only [u2]
    ring
  have hx3_eq : x3 = (cw3.1 : ℝ) / pS48N + u3 := by
    dsimp only [u3]
    ring
  have hx4_eq : x4 = (cw4.1 : ℝ) / pS48N + u4 := by
    dsimp only [u4]
    ring
  have hx5_eq : x5 = (cw5.1 : ℝ) / pS48N + u5 := by
    dsimp only [u5]
    ring
  have hgt : (err : ℝ) / pS48N < evalS6 u1 u2 u3 u4 u5 0 (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1
    cw5.2 (embS5 tot)) := by
    rw [← embS5_shift5DK]
    cases useQuad with
    | false =>
      rw [checkBound0S5K_emb] at hts
      exact checkBound0S6_sound hts hu1_w hu2_w hu3_w hu4_w hu5_w (by simp)
    | true =>
      rw [checkQuadS5K_emb] at hts
      exact checkQuadS6_sound hts hu1_w hu2_w hu3_w hu4_w hu5_w (by simp)
  have hsh5 := evalS6_shift5Only_err cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 X maxDeg
    hu1X (by rwa [← hx1_eq]) hu2X (by rwa [← hx2_eq]) hu3X (by rwa [← hx3_eq])
    hu4X (by rwa [← hx4_eq]) hu5_w hu5X (by rwa [← hx5_eq]) h0X (embS5 tot) hdeg
  rw [← hx1_eq, ← hx2_eq, ← hx3_eq, ← hx4_eq, ← hx5_eq] at hsh5
  have hax_nn : (0 : ℝ) ≤ (ax5Err6 X maxDeg : ℝ) / pS48N := div_nonneg (Nat.cast_nonneg _)
    (le_of_lt pS48_pos)
  linarith only [(abs_le.mp hsh5).2, hgt, hax_nn]

private theorem check_uy2_slice_eight
    {cLin s0 : QR} {useQuad : Bool}
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : QR} {y1 y2 y3 y4 y5 y6 : ℝ} :
    let l4 := boxL4At48 a4 b4
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    let L4 : ℝ := (l4.1 : ℝ) / pS48N + (l4.2 : ℝ) / pS48N * x4
    let ey1 := boxEYAdd ⟨0, 0⟩ a1 b1; let ey2 := boxEYAdd ⟨0, 0⟩ a2 b2
    let ey3 := boxEYAdd ⟨0, 0⟩ a3 b3
    let cw1 := boxCW48 a1 b1; let cw2 := boxCW48 a2 b2; let cw3 := boxCW48 a3 b3
    let cw4 := boxCW48 a4 b4; let cw5 := boxCW48 a5 b5
    let X := natMaxK 1 (natMaxK (xBound48K cw1.1 cw1.2) (natMaxK (xBound48K cw2.1 cw2.2)
      (natMaxK (xBound48K cw3.1 cw3.2) (natMaxK (xBound48K cw4.1 cw4.2) (xBound48K cw5.1 cw5.2)))))
    let xi1 := boxXIQ a1 b1; let xi2 := boxXIQ a2 b2; let xi3 := boxXIQ a3 b3
    let xi4 := boxXIQ a4 b4; let xi5 := boxXIQ a5 b5; let xi6 := boxXIQ a6 b6
    let ac := coarseAbsC123 xi1 xi2 xi3 xi4 xi5 xi6
    let d1 := iqRad ey1.1 + pCl32 (iqRad ey1.2 * xi1.hi)
    let d2 := iqRad ey2.1 + pCl32 (iqRad ey2.2 * xi2.hi)
    let d3 := iqRad ey3.1 + pCl32 (iqRad ey3.2 * xi3.hi)
    let l4Hi := (iqQR b4).hi
    let eps32 := pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2)))
    let Ptrue : ℝ := rho y1 * y1 * evalZ6 x1 x2 x3 x4 x5 x6 zC1 +
      rho y2 * y2 * evalZ6 x1 x2 x3 x4 x5 x6 zC2 + rho y3 * y3 * evalZ6 x1 x2 x3 x4 x5 x6 zC3
    let Pmid : ℝ :=
      ((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1) * evalZ6 x1 x2 x3 x4 x5 x6 zC1 +
      ((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2) * evalZ6 x1 x2 x3 x4 x5 x6 zC2 +
      ((iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3) * evalZ6 x1 x2 x3 x4 x5 x6 zC3
    let q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * qrDen cLin * qrDen s0))
    let q1s := snOfInt (iFlDiv (cLin.n * qrDen s0 * pS48I) (2 * qrDen cLin * s0.n))
    ∀ (_ : Bool.rec (Nat.blt 0 l4.2) true (Nat.blt 0 l4.1) = true)
    (_ : ∀ k : Int, snVal (snOfInt (k * pSh16I)) = (k : ℝ) / pS32)
    (_ : |x1| ≤ X) (_ : |x2| ≤ X) (_ : |x3| ≤ X) (_ : |x4| ≤ X) (_ : |x5| ≤ X)
    (_ : |(0 : ℝ)| ≤ X)
    (_ : |L4 * (Ptrue - Pmid)| ≤ ((eps32.toNat.mul pSh16N : Nat) : ℝ) / pS48N)
    (_ : ∀ (err : Nat) (tot : S5) (maxDeg : Nat), hasDegS6 maxDeg (embS5 tot) = true →
      Bool.casesOn useQuad (checkBound0S5K err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 (shift5DK cw1.1 cw2.1
        cw3.1 cw4.1 cw5.1 cw5.2 tot))
        (checkQuadS5K err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 (shift5DK cw1.1 cw2.1 cw3.1 cw4.1 cw5.1
          cw5.2 tot)) = true →
      (err : ℝ) / pS48N < evalS6 x1 x2 x3 x4 x5 0 (embS5 tot) + (sh5Err6 X maxDeg : ℝ) / pS48N +
        (ax5Err6 X maxDeg : ℝ) / pS48N)
    (_ : ∀ sc : ℝ, 0 < sc →
      0 < sc * (L4 * Ptrue + if (cLin.n == 0) = true then 0 else
        snVal q0s * evalZ6 x1 x2 x3 x4 x5 x6 zQ0 + snVal q1s * evalZ6 x1 x2 x3 x4 x5 x6 zQ1) →
      0 < uy2Core (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6)
    (_ : ∀ maxDeg, (totalRoundErr X maxDeg : ℝ) / pS48N =
      (((1 + X) * degErr6 X 6 : Nat) : ℝ) / pS48N + (sh5Err6 X maxDeg : ℝ) / pS48N +
        (ax5Err6 X maxDeg : ℝ) / pS48N)
    (_ : 0 < L4) (_ : L4 ≤ (l4Hi : ℝ) / pS32) (_ : 0 ≤ (l4Hi : ℝ) / pS32)
    (_ : |(iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1| ≤
      ((iqAbs ey1.1 + pCl32 (iqAbs ey1.2 * xi1.hi) : Int) : ℝ) / pS32)
    (_ : |(iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2| ≤
      ((iqAbs ey2.1 + pCl32 (iqAbs ey2.2 * xi2.hi) : Int) : ℝ) / pS32)
    (_ : |(iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3| ≤
      ((iqAbs ey3.1 + pCl32 (iqAbs ey3.2 * xi3.hi) : Int) : ℝ) / pS32)
    (_ : modeOkB 0 a6 b6 = true)
    (_ : (qrToQ a6 : ℝ) ≤ y6 ∧ y6 ≤ qrToQ b6)
    (_ : checkUy2Core5DK 0 cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true),
      0 < uy2Core (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 := by
  intro l4 x1 x2 x3 x4 x5 x6 L4 ey1 ey2 ey3 cw1 cw2 cw3 cw4 cw5
    X xi1 xi2 xi3 xi4 xi5 xi6 ac d1 d2 d3 l4Hi eps32 Ptrue Pmid q0s q1s hl4_cond hm_eq
    hx1X hx2X hx3X hx4X hx5X h0X hLPdiff hshift_sound hfin hsum_err
    hL4_pos hL4_hi hl4Hi_nn hmy1 hmy2 hmy3 hmok hy6 hchk
  let m1A := snOfInt (iqMid ey1.1 * pSh16I); let m1B := snOfInt (iqMid ey1.2 * pSh16I)
  let m2A := snOfInt (iqMid ey2.1 * pSh16I); let m2B := snOfInt (iqMid ey2.2 * pSh16I)
  let m3A := snOfInt (iqMid ey3.1 * pSh16I); let m3B := snOfInt (iqMid ey3.2 * pSh16I)
  have hm_ev := modeOkB_sound hmok hy6
  unfold checkUy2Core5DK at hchk
  dsimp only at hchk
  rw [hl4_cond] at hchk
  dsimp only at hchk
  rw [show natMaxK 1 (natMaxK (xBound48K cw1.1 cw1.2) (natMaxK (xBound48K cw2.1 cw2.2)
    (natMaxK (xBound48K cw3.1 cw3.2) (natMaxK (xBound48K cw4.1 cw4.2)
      (xBound48K cw5.1 cw5.2))))) = X from rfl,
    show pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2))) =
      eps32 from rfl] at hchk
  have hX7B : Nat.ble X 7 = true := by
    cases h : Nat.ble X 7 <;> simp [h] at hchk; rfl
  simp only [Nat.beq_refl, Bool.true_and, hX7B, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show Nat.beq 0 2 = false from rfl] at hchk
  have hX7 : (X : ℝ) ≤ 7 := by exact_mod_cast Nat.ble_eq.mp hX7B
  set pin := addS5K (addS5K (mulLinZS0At5K m1A m1B zC1At8) (mulLinZS1At5K m2A m2B zC2At8))
    (mulLinZS2At5K m3A m3B zC3At8)
  have hpin_deg := hasDegS6_emb_pin5 m1A m1B m2A m2B m3A m3B zC1At8 zC2At8 zC3At8 hasDegZ6_emb_8_C1
    hasDegZ6_emb_8_C2 hasDegZ6_emb_8_C3
  have htot_deg := hasDegS6_emb_tot l4.1 l4.2 pin q0s q1s zQ0At8 zQ1At8 (cLin.n == 0) hpin_deg
    hasDegZ6_emb_8_Q0 hasDegZ6_emb_8_Q1
  have hgt := hshift_sound _ _ (if (cLin.n == 0) = true then 7 else 8) htot_deg hchk
  set Pmid8 : ℝ := ((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1) * evalZ6 x1 x2 x3 x4
    x5 8 zC1 +
                   ((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2) * evalZ6 x1 x2 x3 x4
                     x5 8 zC2 +
                   ((iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3) * evalZ6 x1 x2 x3 x4
                     x5 8 zC3
  have hpin_ev : evalS6 x1 x2 x3 x4 x5 0 (embS5 pin) = Pmid8 := by
    simp only [pin, embS5_add, embS5_mulLinZS0, embS5_mulLinZS1, embS5_mulLinZS2,
      evalS6_add, evalS6_mulLinZS0, evalS6_mulLinZS1, evalS6_mulLinZS2, evalZ6_embZ5,
      (evalZ5_slice_8 x1 x2 x3 x4 x5).1, (evalZ5_slice_8 x1 x2 x3 x4 x5).2.1, (evalZ5_slice_8 x1
          x2 x3 x4 x5).2.2.1,
      m1A, m1B, m2A, m2B, m3A, m3B, hm_eq]
    rfl
  have hp_err : |evalS6 x1 x2 x3 x4 x5 0 (embS5 (mulLinS2At5K l4.1 l4.2 pin)) - L4 * Pmid8| ≤ (((1
    + X) * degErr6 X 6 : Nat) : ℝ) / pS48N := by
    rw [embS5_mulLinS2, ← hpin_ev]; exact evalS6_mulLinS3_err l4.1 l4.2 X 6 hx1X hx2X hx3X hx4X
      hx5X h0X _ hpin_deg
  -- MVT diff between `x6` and `8`
  have hx1_7 : |x1| ≤ (7 : Nat) := by push_cast; linarith only [hx1X, hX7]
  have hx2_7 : |x2| ≤ (7 : Nat) := by push_cast; linarith only [hx2X, hX7]
  have hx3_7 : |x3| ≤ (7 : Nat) := by push_cast; linarith only [hx3X, hX7]
  have hx4_7 : |x4| ≤ (7 : Nat) := by push_cast; linarith only [hx4X, hX7]
  have hx5_7 : |x5| ≤ (7 : Nat) := by push_cast; linarith only [hx5X, hX7]
  have h8_0 : (0 : ℝ) ≤ 8 := by norm_num
  have h8_9 : (8 : ℝ) ≤ ((9 : Nat) : ℝ) := by norm_num
  have hd1 := mvtZ6_sound hx1_7 hx2_7 hx3_7 hx4_7 hx5_7 hm_ev.2.1 (by exact_mod_cast hm_ev.2.2)
    h8_0 h8_9 zC1
  have hd2 := mvtZ6_sound hx1_7 hx2_7 hx3_7 hx4_7 hx5_7 hm_ev.2.1 (by exact_mod_cast hm_ev.2.2)
    h8_0 h8_9 zC2
  have hd3 := mvtZ6_sound hx1_7 hx2_7 hx3_7 hx4_7 hx5_7 hm_ev.2.1 (by exact_mod_cast hm_ev.2.2)
    h8_0 h8_9 zC3
  have hdq0 := mvtZ6_sound hx1_7 hx2_7 hx3_7 hx4_7 hx5_7 hm_ev.2.1 (by exact_mod_cast hm_ev.2.2)
    h8_0 h8_9 zQ0
  have hdq1 := mvtZ6_sound hx1_7 hx2_7 hx3_7 hx4_7 hx5_7 hm_ev.2.1 (by exact_mod_cast hm_ev.2.2)
    h8_0 h8_9 zQ1
  rw [mvtC1_79_eq] at hd1; rw [mvtC2_79_eq] at hd2; rw [mvtC3_79_eq] at hd3
  rw [mvtQ0_79_eq] at hdq0; rw [mvtQ1_79_eq] at hdq1
  have hdx5 : |x6 - 8| ≤ (dx5MaxNum : ℝ) / dx5MaxDen := hm_ev.1
  set ey1Hi := iqAbs ey1.1 + pCl32 (iqAbs ey1.2 * xi1.hi)
  set ey2Hi := iqAbs ey2.1 + pCl32 (iqAbs ey2.2 * xi2.hi)
  set ey3Hi := iqAbs ey3.1 + pCl32 (iqAbs ey3.2 * xi3.hi)
  set mvtP32 := pCl32 (l4Hi * (ey1Hi * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi * mvtC3At79))
  have hLP8 : |L4 * (Pmid8 - Pmid)| ≤ |x6 - 8| * ((mvtP32 : ℝ) / pS32) := by
    have h1 := mul_le_mul hmy1 hd1 (abs_nonneg _) (le_trans (abs_nonneg _) hmy1)
    have h2 := mul_le_mul hmy2 hd2 (abs_nonneg _) (le_trans (abs_nonneg _) hmy2)
    have h3 := mul_le_mul hmy3 hd3 (abs_nonneg _) (le_trans (abs_nonneg _) hmy3)
    have hsub : Pmid8 - Pmid =
        ((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1) * (evalZ6 x1 x2 x3 x4 x5 8 zC1
          - evalZ6 x1 x2 x3 x4 x5 x6 zC1) +
        ((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2) * (evalZ6 x1 x2 x3 x4 x5 8 zC2
          - evalZ6 x1 x2 x3 x4 x5 x6 zC2) +
        ((iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3) * (evalZ6 x1 x2 x3 x4 x5 8 zC3
          - evalZ6 x1 x2 x3 x4 x5 x6 zC3) := by dsimp [Pmid8, Pmid]; ring
    have hpd : |Pmid8 - Pmid| ≤ |x6 - 8| * (((ey1Hi : ℝ) * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi *
      mvtC3At79) / pS32) := by
      rw [hsub]
      have ht1 := abs_add_le
        (((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1) * (evalZ6 x1 x2 x3 x4 x5 8 zC1
          - evalZ6 x1 x2 x3 x4 x5 x6 zC1) +
         ((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2) * (evalZ6 x1 x2 x3 x4 x5 8 zC2
           - evalZ6 x1 x2 x3 x4 x5 x6 zC2))
        (((iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3) * (evalZ6 x1 x2 x3 x4 x5 8 zC3
          - evalZ6 x1 x2 x3 x4 x5 x6 zC3))
      have ht2 := abs_add_le
        (((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1) * (evalZ6 x1 x2 x3 x4 x5 8 zC1
          - evalZ6 x1 x2 x3 x4 x5 x6 zC1))
        (((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2) * (evalZ6 x1 x2 x3 x4 x5 8 zC2
          - evalZ6 x1 x2 x3 x4 x5 x6 zC2))
      simp only [abs_mul, abs_sub_comm (evalZ6 x1 x2 x3 x4 x5 8 _)] at ht1 ht2
      have hsum_eq :
          ((ey1Hi : ℝ) / pS32) * (|x6 - 8| * (mvtC1At79 : ℝ)) +
          ((ey2Hi : ℝ) / pS32) * (|x6 - 8| * (mvtC2At79 : ℝ)) +
          ((ey3Hi : ℝ) / pS32) * (|x6 - 8| * (mvtC3At79 : ℝ)) =
          |x6 - 8| * (((ey1Hi : ℝ) * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi *
            mvtC3At79) / pS32) := by
            ring
      linarith only [ht1, ht2, h1, h2, h3, hsum_eq]
    rw [abs_mul, abs_of_pos hL4_pos]
    have hm := mul_le_mul hL4_hi hpd (abs_nonneg _) hl4Hi_nn
    have hcl := le_pCl32' (l4Hi * (ey1Hi * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi * mvtC3At79));
      push_cast at hcl
    have hcl' := mul_le_mul_of_nonneg_left hcl (abs_nonneg (x6 - 8))
    dsimp only [mvtP32]
    linarith only [hm, hcl', show (l4Hi : ℝ) / pS32 * (|x6 - 8| * (((ey1Hi : ℝ) * mvtC1At79 + ey2Hi
      * mvtC2At79 + ey3Hi * mvtC3At79) / pS32)) =
      |x6 - 8| * ((l4Hi : ℝ) * (ey1Hi * mvtC1At79 + ey2Hi * mvtC2At79 + ey3Hi * mvtC3At79) / (pS32 *
        pS32)) by ring]
  have hq_err := rounded_slice_mvt_error (q0s := q0s) (q1s := q1s) hl4Hi_nn
    (le_trans (abs_nonneg _) hmy1) (le_trans (abs_nonneg _) hmy2)
    (le_trans (abs_nonneg _) hmy3) hdq0 hdq1 hdx5 hLP8
  have hqe := hq_err (cLin.n == 0)
  rw [embS5_mulLinS2] at hp_err
  refine hfin 1 one_pos ?_; rw [one_mul]
  simp only [nat_add_eq, Nat.cast_add, add_div, hsum_err] at hgt
  have h_lpd1 : L4 * (Ptrue - Pmid) = L4 * Ptrue - L4 * Pmid := by ring
  have h_lpd2 : L4 * (Pmid8 - Pmid) = L4 * Pmid8 - L4 * Pmid := by ring
  by_cases hc0 : (cLin.n == 0) = true
  · simp only [hc0, ↓reduceIte, embS5_mulLinS2] at hgt hqe ⊢
    linarith only [hgt, hqe, h_lpd1, h_lpd2, (abs_le.mp hp_err).2, (abs_le.mp hLPdiff).1,
      (abs_le.mp (show |L4 * (Pmid8 - Pmid)| ≤ _ by linarith only [hqe])).2]
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte, embS5_add, embS5_mulLinS2, embS5_scZS,
      evalS6_add, evalS6_scZS, evalZ6_embZ5, (evalZ5_slice_8 x1 x2 x3 x4 x5).2.2.2.1,
        (evalZ5_slice_8 x1 x2 x3 x4 x5).2.2.2.2] at hgt hqe ⊢
    have htri := abs_add_le (L4 * (Pmid8 - Pmid)) (snVal q0s * (evalZ6 x1 x2 x3 x4 x5 8 zQ0 -
      evalZ6 x1 x2 x3 x4 x5 x6 zQ0) + snVal q1s * (evalZ6 x1 x2 x3 x4 x5 8 zQ1 - evalZ6 x1 x2 x3
      x4 x5 x6 zQ1))
    linarith only [hgt, hqe, h_lpd1, h_lpd2, (abs_le.mp hp_err).2, (abs_le.mp hLPdiff).1,
      le_abs_self (L4 * (Pmid8 - Pmid) + (snVal q0s * (evalZ6 x1 x2 x3 x4 x5 8 zQ0 - evalZ6 x1 x2
        x3 x4 x5 x6 zQ0) + snVal q1s * (evalZ6 x1 x2 x3 x4 x5 8 zQ1 - evalZ6 x1 x2 x3 x4 x5 x6
        zQ1))),
      htri]

private theorem check_uy2_exact_slices (mode : Nat)
    {cLin s0 : QR} {useQuad : Bool}
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : QR} {y1 y2 y3 y4 y5 y6 : ℝ} :
    let l4 := boxL4At48 a4 b4
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    let L4 : ℝ := (l4.1 : ℝ) / pS48N + (l4.2 : ℝ) / pS48N * x4
    let ey1 := boxEYAdd ⟨0, 0⟩ a1 b1; let ey2 := boxEYAdd ⟨0, 0⟩ a2 b2
    let ey3 := boxEYAdd ⟨0, 0⟩ a3 b3
    let cw1 := boxCW48 a1 b1; let cw2 := boxCW48 a2 b2; let cw3 := boxCW48 a3 b3
    let cw4 := boxCW48 a4 b4; let cw5 := boxCW48 a5 b5
    let X := natMaxK 1 (natMaxK (xBound48K cw1.1 cw1.2) (natMaxK (xBound48K cw2.1 cw2.2)
      (natMaxK (xBound48K cw3.1 cw3.2) (natMaxK (xBound48K cw4.1 cw4.2) (xBound48K cw5.1 cw5.2)))))
    let xi1 := boxXIQ a1 b1; let xi2 := boxXIQ a2 b2; let xi3 := boxXIQ a3 b3
    let xi4 := boxXIQ a4 b4; let xi5 := boxXIQ a5 b5; let xi6 := boxXIQ a6 b6
    let ac := coarseAbsC123 xi1 xi2 xi3 xi4 xi5 xi6
    let d1 := iqRad ey1.1 + pCl32 (iqRad ey1.2 * xi1.hi)
    let d2 := iqRad ey2.1 + pCl32 (iqRad ey2.2 * xi2.hi)
    let d3 := iqRad ey3.1 + pCl32 (iqRad ey3.2 * xi3.hi)
    let l4Hi := (iqQR b4).hi
    let eps32 := pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2)))
    let Ptrue : ℝ := rho y1 * y1 * evalZ6 x1 x2 x3 x4 x5 x6 zC1 +
      rho y2 * y2 * evalZ6 x1 x2 x3 x4 x5 x6 zC2 + rho y3 * y3 * evalZ6 x1 x2 x3 x4 x5 x6 zC3
    let Pmid : ℝ :=
      ((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1) * evalZ6 x1 x2 x3 x4 x5 x6 zC1 +
      ((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2) * evalZ6 x1 x2 x3 x4 x5 x6 zC2 +
      ((iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3) * evalZ6 x1 x2 x3 x4 x5 x6 zC3
    let q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * qrDen cLin * qrDen s0))
    let q1s := snOfInt (iFlDiv (cLin.n * qrDen s0 * pS48I) (2 * qrDen cLin * s0.n))
    ∀ (_ : Bool.rec (Nat.blt 0 l4.2) true (Nat.blt 0 l4.1) = true)
    (_ : ∀ k : Int, snVal (snOfInt (k * pSh16I)) = (k : ℝ) / pS32)
    (_ : |x1| ≤ X) (_ : |x2| ≤ X) (_ : |x3| ≤ X) (_ : |x4| ≤ X) (_ : |x5| ≤ X)
    (_ : |(0 : ℝ)| ≤ X)
    (_ : |L4 * (Ptrue - Pmid)| ≤ ((eps32.toNat.mul pSh16N : Nat) : ℝ) / pS48N)
    (_ : ∀ (err : Nat) (tot : S5) (maxDeg : Nat), hasDegS6 maxDeg (embS5 tot) = true →
      Bool.casesOn useQuad (checkBound0S5K err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 (shift5DK cw1.1 cw2.1
        cw3.1 cw4.1 cw5.1 cw5.2 tot))
        (checkQuadS5K err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 (shift5DK cw1.1 cw2.1 cw3.1 cw4.1 cw5.1
          cw5.2 tot)) = true →
      (err : ℝ) / pS48N < evalS6 x1 x2 x3 x4 x5 0 (embS5 tot) + (sh5Err6 X maxDeg : ℝ) / pS48N +
        (ax5Err6 X maxDeg : ℝ) / pS48N)
    (_ : ∀ sc : ℝ, 0 < sc →
      0 < sc * (L4 * Ptrue + if (cLin.n == 0) = true then 0 else
        snVal q0s * evalZ6 x1 x2 x3 x4 x5 x6 zQ0 + snVal q1s * evalZ6 x1 x2 x3 x4 x5 x6 zQ1) →
      0 < uy2Core (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6)
    (_ : ∀ maxDeg, (totalRoundErr X maxDeg : ℝ) / pS48N =
      (((1 + X) * degErr6 X 6 : Nat) : ℝ) / pS48N + (sh5Err6 X maxDeg : ℝ) / pS48N +
        (ax5Err6 X maxDeg : ℝ) / pS48N)
    (_ : mode = 1 ∨ mode = 2) (_ : modeOkB mode a6 b6 = true)
    (_ : (qrToQ a6 : ℝ) ≤ y6 ∧ y6 ≤ qrToQ b6)
    (_ : checkUy2Core5DK mode cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true),
      0 < uy2Core (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 := by
  intro l4 x1 x2 x3 x4 x5 x6 L4 ey1 ey2 ey3 cw1 cw2 cw3 cw4 cw5
    X xi1 xi2 xi3 xi4 xi5 xi6 ac d1 d2 d3 l4Hi eps32 Ptrue Pmid q0s q1s hl4_cond hm_eq
    hx1X hx2X hx3X hx4X hx5X h0X hLPdiff hshift_sound hfin hsum_err
    hmode hmok hy6 hchk
  let m1A := snOfInt (iqMid ey1.1 * pSh16I); let m1B := snOfInt (iqMid ey1.2 * pSh16I)
  let m2A := snOfInt (iqMid ey2.1 * pSh16I); let m2B := snOfInt (iqMid ey2.2 * pSh16I)
  let m3A := snOfInt (iqMid ey3.1 * pSh16I); let m3B := snOfInt (iqMid ey3.2 * pSh16I)
  have hm_ev := modeOkB_sound hmok hy6
  unfold checkUy2Core5DK at hchk
  dsimp only at hchk
  rw [hl4_cond] at hchk
  dsimp only at hchk
  rw [show natMaxK 1 (natMaxK (xBound48K cw1.1 cw1.2) (natMaxK (xBound48K cw2.1 cw2.2)
    (natMaxK (xBound48K cw3.1 cw3.2) (natMaxK (xBound48K cw4.1 cw4.2)
      (xBound48K cw5.1 cw5.2))))) = X from rfl,
    show pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2))) =
      eps32 from rfl] at hchk
  rcases hmode with rfl | rfl
  · -- mode = 1 (`x5 = 9`, exact)
    have hm9 : y6 * y6 = 9 := hm_ev
    simp only [show Nat.beq 1 0 = false from rfl, Bool.false_and, show Nat.beq 1 2 = false from rfl,
      ↓reduceIte, Bool.false_eq_true] at hchk
    set pin := addS5K (addS5K (mulLinZS0At5K m1A m1B zC1At9) (mulLinZS1At5K m2A m2B zC2At9))
      (mulLinZS2At5K m3A m3B zC3At9)
    have hpin_deg :=
      hasDegS6_emb_pin5 m1A m1B m2A m2B m3A m3B zC1At9 zC2At9 zC3At9 hasDegZ6_emb_9_C1
      hasDegZ6_emb_9_C2 hasDegZ6_emb_9_C3
    have htot_deg := hasDegS6_emb_tot l4.1 l4.2 pin q0s q1s zQ0At9 zQ1At9 (cLin.n == 0) hpin_deg
      hasDegZ6_emb_9_Q0 hasDegZ6_emb_9_Q1
    have hgt := hshift_sound _ _ (if (cLin.n == 0) = true then 7 else 8) htot_deg hchk
    have hpin_ev : evalS6 x1 x2 x3 x4 x5 0 (embS5 pin) = Pmid := by
      simp only [pin, embS5_add, embS5_mulLinZS0, embS5_mulLinZS1, embS5_mulLinZS2,
        evalS6_add, evalS6_mulLinZS0, evalS6_mulLinZS1, evalS6_mulLinZS2, evalZ6_embZ5,
        (evalZ5_slice_9 x1 x2 x3 x4 x5).1, (evalZ5_slice_9 x1 x2 x3 x4 x5).2.1, (evalZ5_slice_9 x1
            x2 x3 x4 x5).2.2.1,
        m1A, m1B, m2A, m2B, m3A, m3B, hm_eq]
      dsimp [Pmid]; rw [show x6 = 9 from hm9]
    have hp_err : |evalS6 x1 x2 x3 x4 x5 0 (embS5 (mulLinS2At5K l4.1 l4.2 pin)) - L4 * Pmid| ≤
      (((1 +
      X) * degErr6 X 6 : Nat) : ℝ) / pS48N := by
      rw [embS5_mulLinS2, ← hpin_ev]; exact evalS6_mulLinS3_err l4.1 l4.2 X 6 hx1X hx2X hx3X hx4X
        hx5X h0X _ hpin_deg
    rw [embS5_mulLinS2] at hp_err
    refine hfin 1 one_pos ?_; rw [one_mul]
    simp only [nat_add_eq, Nat.add_zero, Nat.cast_add, add_div, hsum_err] at hgt
    by_cases hc0 : (cLin.n == 0) = true
    · simp only [hc0, ↓reduceIte, embS5_mulLinS2] at hgt ⊢
      linarith only [hgt, (abs_le.mp hp_err).2, (abs_le.mp hLPdiff).1]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, embS5_add, embS5_mulLinS2, embS5_scZS,
        evalS6_add, evalS6_scZS, evalZ6_embZ5, (evalZ5_slice_9 x1 x2 x3 x4 x5).2.2.2.1,
          (evalZ5_slice_9 x1 x2 x3 x4 x5).2.2.2.2] at hgt ⊢
      rw [show x6 = 9 from hm9]
      linarith only [hgt, (abs_le.mp hp_err).2, (abs_le.mp hLPdiff).1]
  · -- mode = 2 (`x5 = 3969/625`, exact scaled by `625^4`)
    simp only [show Nat.beq 2 0 = false from rfl, Bool.false_and, Nat.beq_refl,
      ↓reduceIte, Bool.false_eq_true] at hchk
    set pin := addS5K (addS5K (mulLinZS0At5K (snMulIntK s625_2 m1A) (snMulIntK s625_2 m1B) zC1At252)
      (mulLinZS1At5K (snMulIntK s625_1 m2A) (snMulIntK s625_1 m2B) zC2At252))
      (mulLinZS2At5K (snMulIntK s625_1 m3A) (snMulIntK s625_1 m3B) zC3At252)
    have hpin_deg := hasDegS6_emb_pin5 (snMulIntK s625_2 m1A) (snMulIntK s625_2 m1B) (snMulIntK
      s625_1 m2A) (snMulIntK s625_1 m2B) (snMulIntK s625_1 m3A) (snMulIntK s625_1 m3B) zC1At252
      zC2At252 zC3At252 hasDegZ6_emb_252_C1 hasDegZ6_emb_252_C2 hasDegZ6_emb_252_C3
    have htot_deg := hasDegS6_emb_tot l4.1 l4.2 pin (snMulIntK s625_2 q0s) q1s zQ0At252 zQ1At252
      (cLin.n == 0) hpin_deg hasDegZ6_emb_252_Q0 hasDegZ6_emb_252_Q1
    have hgt := hshift_sound _ _ (if (cLin.n == 0) = true then 7 else 8) htot_deg hchk
    have hsc_pos : (0 : ℝ) < (s625At4N : ℝ) := by norm_num [s625At4N]
    have hpin_ev : evalS6 x1 x2 x3 x4 x5 0 (embS5 pin) = (s625At4N : ℝ) * Pmid := by
      simp only [pin, embS5_add, embS5_mulLinZS0, embS5_mulLinZS1, embS5_mulLinZS2,
        evalS6_add, evalS6_mulLinZS0, evalS6_mulLinZS1, evalS6_mulLinZS2, evalZ6_embZ5,
        snMulIntK_eq', snVal_mulInt, m1A, m1B, m2A, m2B, m3A, m3B, hm_eq]
      have hs := evalZ5_slice_252 x1 x2 x3 x4 x5
      rw [← hm_ev] at hs
      dsimp [Pmid]
      linear_combination ((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1) * hs.1 +
        ((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2) * hs.2.1 +
        ((iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3) * hs.2.2.1
    have hp_err : |evalS6 x1 x2 x3 x4 x5 0 (embS5 (mulLinS2At5K l4.1 l4.2 pin)) -
      (s625At4N : ℝ) * (L4
      * Pmid)| ≤ (((1 + X) * degErr6 X 6 : Nat) : ℝ) / pS48N := by
      rw [embS5_mulLinS2, show (s625At4N : ℝ) * (L4 * Pmid) =
        L4 * ((s625At4N : ℝ) * Pmid) by ring, ←
        hpin_ev]
      exact evalS6_mulLinS3_err l4.1 l4.2 X 6 hx1X hx2X hx3X hx4X hx5X h0X _ hpin_deg
    have hLPsc : |(s625At4N : ℝ) * (L4 * (Ptrue - Pmid))| ≤ ((Nat.mul s625At4N (Nat.mul eps32.toNat
      pSh16N) : Nat) : ℝ) / pS48N := by
      rw [abs_mul, abs_of_pos hsc_pos, nat_mul_eq, Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hLPdiff (le_of_lt hsc_pos)
    rw [embS5_mulLinS2] at hp_err
    have h_lps : (s625At4N : ℝ) * (L4 * (Ptrue - Pmid)) =
      (s625At4N : ℝ) * (L4 * Ptrue) - (s625At4N :
      ℝ) * (L4 * Pmid) := by ring
    refine hfin (s625At4N : ℝ) hsc_pos ?_
    simp only [nat_add_eq, Nat.add_zero, Nat.cast_add, add_div, hsum_err] at hgt
    have hs := evalZ5_slice_252 x1 x2 x3 x4 x5; rw [← hm_ev] at hs
    by_cases hc0 : (cLin.n == 0) = true
    · simp only [hc0, ↓reduceIte, embS5_mulLinS2] at hgt ⊢
      linarith only [hgt, h_lps, (abs_le.mp hp_err).2, (abs_le.mp hLPsc).1]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, embS5_add, embS5_mulLinS2, embS5_scZS,
        evalS6_add, evalS6_scZS, evalZ6_embZ5, snMulIntK_eq', snVal_mulInt] at hgt ⊢
      have hqev : (s625_2 : ℝ) * snVal q0s * evalZ5 x1 x2 x3 x4 x5 zQ0At252 + snVal q1s * evalZ5 x1
        x2 x3 x4 x5 zQ1At252 =
          (s625At4N : ℝ) * (snVal q0s * evalZ6 x1 x2 x3 x4 x5 x6 zQ0 + snVal q1s *
            evalZ6 x1 x2 x3 x4
            x5 x6 zQ1) := by
        linear_combination snVal q0s * hs.2.2.2.1 + snVal q1s * hs.2.2.2.2
      have hdist : (s625At4N : ℝ) * (L4 * Ptrue + (snVal q0s * evalZ6 x1 x2 x3 x4 x5 x6 zQ0 + snVal
        q1s * evalZ6 x1 x2 x3 x4 x5 x6 zQ1)) =
          (s625At4N : ℝ) * (L4 * Ptrue) + (s625At4N : ℝ) * (snVal q0s *
            evalZ6 x1 x2 x3 x4 x5 x6 zQ0 +
            snVal q1s * evalZ6 x1 x2 x3 x4 x5 x6 zQ1) := by ring
      linarith only [hgt, h_lps, hdist, hqev, (abs_le.mp hp_err).2, (abs_le.mp hLPsc).1]

private theorem checkUy2Core5DK_sound
    {mode : Nat} {cLin s0 : QR} {useQuad : Bool}
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : QR}
    (hc_le0 : cLin.n ≤ 0) (hs0_pos : 0 < s0.n) (hmode_le : mode ≤ 2)
    (h1p : qrPosIccB a1 b1 = true) (h2p : qrPosIccB a2 b2 = true) (h3p : qrPosIccB a3 b3 = true)
    (h4p : qrPosIccB a4 b4 = true) (h5p : qrPosIccB a5 b5 = true) (h6p : qrPosIccB a6 b6 = true)
    (hmok : modeOkB mode a6 b6 = true) (hdsq : diffSqNonnegB a2 b2 a3 b3 a4 = true)
    (hchk : checkUy2Core5DK mode cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : (qrToQ a1 : ℝ) ≤ y1 ∧ y1 ≤ qrToQ b1) (hy2 : (qrToQ a2 : ℝ) ≤ y2 ∧ y2 ≤ qrToQ b2)
    (hy3 : (qrToQ a3 : ℝ) ≤ y3 ∧ y3 ≤ qrToQ b3) (hy4 : (qrToQ a4 : ℝ) ≤ y4 ∧ y4 ≤ qrToQ b4)
    (hy5 : (qrToQ a5 : ℝ) ≤ y5 ∧ y5 ≤ qrToQ b5) (hy6 : (qrToQ a6 : ℝ) ≤ y6 ∧ y6 ≤ qrToQ b6)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    0 < uy2Core (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 := by
  obtain ⟨_, ha1_pos, _⟩ := qrPosIccB_sound' h1p
  obtain ⟨_, ha2_pos, _⟩ := qrPosIccB_sound' h2p
  obtain ⟨_, ha3_pos, _⟩ := qrPosIccB_sound' h3p
  obtain ⟨_, ha4_pos, _⟩ := qrPosIccB_sound' h4p
  have hy2_pos : 0 < y2 := lt_of_lt_of_le ha2_pos hy2.1; have hy3_pos : 0 < y3 := lt_of_lt_of_le
    ha3_pos hy3.1
  have hy4_pos : 0 < y4 := lt_of_lt_of_le ha4_pos hy4.1; have hc_r : (qrToQ cLin : ℝ) ≤ 0 := by
    rw [qrToQ_eq_div']; exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hc_le0) (le_of_lt
      (Int.cast_pos.mpr (qrDen_pos' cLin)))
  have hs0_r : 0 < (qrToQ s0 : ℝ) := by
    rw [qrToQ_eq_div']; exact div_pos (Int.cast_pos.mpr hs0_pos) (Int.cast_pos.mpr (qrDen_pos' s0))
  have hcheck := hchk
  unfold checkUy2Core5DK at hchk; dsimp only at hchk
  set l4 := boxL4At48 a4 b4
  have hl4_posB : (Nat.blt 0 l4.1 || Nat.blt 0 l4.2) = true := by
    by_contra hf; simp only [Bool.not_eq_true] at hf
    cases hb1 : Nat.blt 0 l4.1 <;> cases hb2 : Nat.blt 0 l4.2 <;> simp [hb1, hb2] at hf hchk
  have hl4_cond : Bool.rec (Nat.blt 0 l4.2) true (Nat.blt 0 l4.1) = true := by
    cases hb1 : Nat.blt 0 l4.1 <;> cases hb2 : Nat.blt 0 l4.2 <;> simp [hb1, hb2] at hl4_posB ⊢
  rw [hl4_cond] at hchk; dsimp only at hchk
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set D : ℝ := deltaX x1 x2 x3 x4 x5 x6
  set L4 : ℝ := (l4.1 : ℝ) / pS48N + ((l4.2 : ℝ) / pS48N) * x4
  obtain ⟨hL4_pos, hL4_le_y4⟩ := boxL4_48_sound' h4p hl4_posB y4 hy4.1 hy4.2
  set ey1 := boxEYAdd ⟨0, 0⟩ a1 b1; set ey2 := boxEYAdd ⟨0, 0⟩ a2 b2; set ey3 := boxEYAdd ⟨0, 0⟩ a3
    b3
  set m1A := snOfInt (iqMid ey1.1 * pSh16I); set m1B := snOfInt (iqMid ey1.2 * pSh16I)
  set m2A := snOfInt (iqMid ey2.1 * pSh16I); set m2B := snOfInt (iqMid ey2.2 * pSh16I)
  set m3A := snOfInt (iqMid ey3.1 * pSh16I); set m3B := snOfInt (iqMid ey3.2 * pSh16I)
  have hm_eq : ∀ k : Int, snVal (snOfInt (k * pSh16I)) = (k : ℝ) / pS32 := fun k => by
    rw [snVal_ofInt, pS48_eq_mul]; push_cast; field_simp [show (pSh16I : ℝ) ≠ 0 by norm_num
      [pSh16I]]
  set cw1 := boxCW48 a1 b1; set cw2 := boxCW48 a2 b2; set cw3 := boxCW48 a3 b3
  set cw4 := boxCW48 a4 b4; set cw5 := boxCW48 a5 b5
  obtain ⟨_, hu1_w, hx1_hi, hxb1⟩ := boxCW48_sound' h1p hy1.1 hy1.2
  obtain ⟨_, hu2_w, hx2_hi, hxb2⟩ := boxCW48_sound' h2p hy2.1 hy2.2
  obtain ⟨_, hu3_w, hx3_hi, hxb3⟩ := boxCW48_sound' h3p hy3.1 hy3.2
  obtain ⟨_, hu4_w, hx4_hi, hxb4⟩ := boxCW48_sound' h4p hy4.1 hy4.2
  obtain ⟨_, hu5_w, hx5_hi, hxb5⟩ := boxCW48_sound' h5p hy5.1 hy5.2
  set u1 := x1 - (cw1.1 : ℝ) / pS48N; set u2 := x2 - (cw2.1 : ℝ) / pS48N
  set u3 := x3 - (cw3.1 : ℝ) / pS48N; set u4 := x4 - (cw4.1 : ℝ) / pS48N
  set u5 := x5 - (cw5.1 : ℝ) / pS48N
  set X := natMaxK 1 (natMaxK (xBound48K cw1.1 cw1.2) (natMaxK (xBound48K cw2.1 cw2.2) (natMaxK
    (xBound48K cw3.1 cw3.2)
             (natMaxK (xBound48K cw4.1 cw4.2) (xBound48K cw5.1 cw5.2)))))
  have hXeq : X = max 1 (max (xBound48 cw1.1 cw1.2) (max (xBound48 cw2.1 cw2.2) (max (xBound48 cw3.1
    cw3.2)
      (max (xBound48 cw4.1 cw4.2) (xBound48 cw5.1 cw5.2))))) := by
    simp only [X, natMaxK_eq', xBound48K_eq']
  have hX1 : (xBound48 cw1.1 cw1.2 : ℝ) ≤ X := by
    rw [hXeq]
    exact_mod_cast (show xBound48 cw1.1 cw1.2 ≤ _ by omega)
  have hX2 : (xBound48 cw2.1 cw2.2 : ℝ) ≤ X := by
    rw [hXeq]
    exact_mod_cast (show xBound48 cw2.1 cw2.2 ≤ _ by omega)
  have hX3 : (xBound48 cw3.1 cw3.2 : ℝ) ≤ X := by
    rw [hXeq]
    exact_mod_cast (show xBound48 cw3.1 cw3.2 ≤ _ by omega)
  have hX4 : (xBound48 cw4.1 cw4.2 : ℝ) ≤ X := by
    rw [hXeq]
    exact_mod_cast (show xBound48 cw4.1 cw4.2 ≤ _ by omega)
  have hX5 : (xBound48 cw5.1 cw5.2 : ℝ) ≤ X := by
    rw [hXeq]
    exact_mod_cast (show xBound48 cw5.1 cw5.2 ≤ _ by omega)
  have hx1X : |x1| ≤ X := le_trans hx1_hi (le_trans hxb1 hX1); have hx2X : |x2| ≤ X := le_trans
    hx2_hi (le_trans hxb2 hX2)
  have hx3X : |x3| ≤ X := le_trans hx3_hi (le_trans hxb3 hX3); have hx4X : |x4| ≤ X := le_trans
    hx4_hi (le_trans hxb4 hX4)
  have hx5X : |x5| ≤ X := le_trans hx5_hi (le_trans hxb5 hX5); have hw_le_cw : ∀ c w : Nat, (w : ℝ)
    / pS48N ≤ ((Nat.add c w : Nat) : ℝ) / pS48N := fun c w =>
    div_le_div_of_nonneg_right (by rw [nat_add_eq]; exact_mod_cast Nat.le_add_left w c) (le_of_lt
      pS48_pos)
  have hu1X : |u1| ≤ X := le_trans hu1_w (le_trans (hw_le_cw _ _) (le_trans hxb1 hX1)); have hu2X :
    |u2| ≤ X := le_trans hu2_w (le_trans (hw_le_cw _ _) (le_trans hxb2 hX2))
  have hu3X : |u3| ≤ X := le_trans hu3_w (le_trans (hw_le_cw _ _) (le_trans hxb3 hX3)); have hu4X :
    |u4| ≤ X := le_trans hu4_w (le_trans (hw_le_cw _ _) (le_trans hxb4 hX4))
  have hu5X : |u5| ≤ X := le_trans hu5_w (le_trans (hw_le_cw _ _) (le_trans hxb5 hX5))
  have h0X : |(0 : ℝ)| ≤ X := by simp
  set xi1 := boxXIQ a1 b1; set xi2 := boxXIQ a2 b2; set xi3 := boxXIQ a3 b3
  set xi4 := boxXIQ a4 b4; set xi5 := boxXIQ a5 b5; set xi6 := boxXIQ a6 b6
  set ac := coarseAbsC123 xi1 xi2 xi3 xi4 xi5 xi6
  set d1 := iqRad ey1.1 + pCl32 (iqRad ey1.2 * xi1.hi)
  set d2 := iqRad ey2.1 + pCl32 (iqRad ey2.2 * xi2.hi)
  set d3 := iqRad ey3.1 + pCl32 (iqRad ey3.2 * xi3.hi)
  set l4Hi := (iqQR b4).hi
  set eps32 := pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2)))
  set Ptrue : ℝ := rho y1 * y1 * evalZ6 x1 x2 x3 x4 x5 x6 zC1 + rho y2 * y2 * evalZ6 x1 x2 x3 x4 x5
    x6 zC2 + rho y3 * y3 * evalZ6 x1 x2 x3 x4 x5 x6 zC3
  set Pmid : ℝ := ((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1) * evalZ6 x1 x2 x3 x4 x5
    x6 zC1 +
                  ((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2) * evalZ6 x1 x2 x3 x4 x5
                    x6 zC2 +
                  ((iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3) * evalZ6 x1 x2 x3 x4 x5
                    x6 zC3
  have hL4_hi : L4 ≤ (l4Hi : ℝ) / pS32 := le_trans hL4_le_y4 (le_trans hy4.2 (iqMem'_qr b4).2); have
    hl4Hi_nn : 0 ≤ (l4Hi : ℝ) / pS32 := le_trans (le_of_lt hL4_pos) hL4_hi
  obtain ⟨hx1m, _⟩ := boxXIQ_sound' h1p hy1.1 hy1.2; obtain ⟨hx2m, _⟩ := boxXIQ_sound' h2p hy2.1
    hy2.2
  obtain ⟨hx3m, _⟩ := boxXIQ_sound' h3p hy3.1 hy3.2; obtain ⟨hx4m, _⟩ := boxXIQ_sound' h4p hy4.1
    hy4.2
  obtain ⟨hx5m, _⟩ := boxXIQ_sound' h5p hy5.1 hy5.2; obtain ⟨hx6m, _⟩ := boxXIQ_sound' h6p hy6.1
    hy6.2
  obtain ⟨hac1, hac2, hac3⟩ := coarseAbsC123_sound' hx1m hx2m hx3m hx4m hx5m hx6m
  obtain ⟨he1, hmy1⟩ := boxEY0_sound' h1p hy1.1 hy1.2
  obtain ⟨he2, hmy2⟩ := boxEY0_sound' h2p hy2.1 hy2.2
  obtain ⟨he3, hmy3⟩ := boxEY0_sound' h3p hy3.1 hy3.2
  have hLPdiff : |L4 * (Ptrue - Pmid)| ≤ ((Nat.mul eps32.toNat pSh16N : Nat) : ℝ) / pS48N := by
    have h1e := rounded_error_product _ _ d1 ac.1 he1 hac1
    have h2e := rounded_error_product _ _ d2 ac.2.1 he2 hac2
    have h3e := rounded_error_product _ _ d3 ac.2.2 he3 hac3
    have hPdiff : |Ptrue - Pmid| ≤ ((pCl32 (d1 * ac.1) : ℝ) + pCl32 (d2 * ac.2.1) + pCl32 (d3 *
      ac.2.2)) / pS32 := by
      have hsub : Ptrue - Pmid =
          (rho y1 * y1 - ((iqMid ey1.1 : ℝ) / pS32 + (iqMid ey1.2 : ℝ) / pS32 * x1)) * evalZ6 x1 x2
            x3 x4 x5 x6 zC1 +
          (rho y2 * y2 - ((iqMid ey2.1 : ℝ) / pS32 + (iqMid ey2.2 : ℝ) / pS32 * x2)) * evalZ6 x1 x2
            x3 x4 x5 x6 zC2 +
          (rho y3 * y3 - ((iqMid ey3.1 : ℝ) / pS32 + (iqMid ey3.2 : ℝ) / pS32 * x3)) * evalZ6 x1 x2
            x3 x4 x5 x6 zC3 := by dsimp [Ptrue, Pmid]; ring
      rw [hsub, add_div, add_div]
      exact le_trans (abs_add_le _ _)
        (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1e h2e)) h3e)
    exact rounded_scaled_error hL4_pos hL4_hi (by push_cast; exact hPdiff)
  set q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * qrDen cLin * qrDen s0))
  set q1s := snOfInt (iFlDiv (cLin.n * qrDen s0 * pS48I) (2 * qrDen cLin * s0.n))
  have hq0_le : snVal q0s ≤ (qrToQ cLin : ℝ) * qrToQ s0 / 2 := by
    rw [snVal_ofInt, div_le_iff₀ pS48_pos]
    have hfl := iFlDiv_le (cLin.n * s0.n * pS48I) (2 * qrDen cLin * qrDen s0) (by
      have := qrDen_pos' cLin
      have := qrDen_pos' s0
      positivity)
    push_cast at hfl; rw [pS48I_eq] at hfl; rw [qrToQ_eq_div', qrToQ_eq_div']; linarith only [hfl,
      show (cLin.n : ℝ) * s0.n * pS48N / (2 * qrDen cLin * qrDen s0) = (cLin.n : ℝ) / qrDen cLin *
      (s0.n / qrDen s0) / 2 * pS48N by ring]
  have hq1_le : snVal q1s ≤ (qrToQ cLin : ℝ) / (2 * qrToQ s0) := by
    rw [snVal_ofInt, div_le_iff₀ pS48_pos]
    have hfl := iFlDiv_le (cLin.n * qrDen s0 * pS48I) (2 * qrDen cLin * s0.n) (by
      have := qrDen_pos' cLin
      positivity)
    push_cast at hfl; rw [pS48I_eq] at hfl; rw [qrToQ_eq_div', qrToQ_eq_div']
    have hds_ne : (qrDen s0 : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr (qrDen_pos' s0))
    have hs0n_ne : (s0.n : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hs0_pos)
    linarith only [hfl, show (cLin.n : ℝ) * qrDen s0 * pS48N / (2 * qrDen cLin * s0.n) = (cLin.n :
      ℝ) / qrDen cLin / (2 * (s0.n / qrDen s0)) * pS48N by field_simp [hds_ne, hs0n_ne]]
  have hdiff_nn := diffSqNonnegB_sound' hdsq hy2.1 hy2.2 hy3.1 hy3.2 hy4.1 ha2_pos ha3_pos ha4_pos
  have hD_pos : 0 < D := hd
  have hQ_amgm_bound := rounded_amgm_correction hc_r hs0_r hdiff_nn hD_pos hq0_le hq1_le
  have hshift_sound := shifted_slice_lower_bound (useQuad := useQuad) cw1 cw2 cw3 cw4 cw5
    hu1_w hu1X hu2_w hu2X hu3_w hu3X hu4_w hu4X hu5_w hu5X
    hx1X hx2X hx3X hx4X hx5X h0X
  have hfin := uy2_positive_from_lower_bound
    hy2_pos hy3_pos hy4_pos hd hL4_pos hL4_le_y4 hQ_amgm_bound
  have hsum_err : ∀ maxDeg, (totalRoundErr X maxDeg : ℝ) / pS48N =
      (((1 + X) * degErr6 X 6 : Nat) : ℝ) / pS48N + (sh5Err6 X maxDeg : ℝ) / pS48N + (ax5Err6 X
        maxDeg : ℝ) / pS48N := fun maxDeg => by
    unfold totalRoundErr; rw [← sh5_add_ax5_eq X maxDeg]; push_cast; ring
  by_cases hmode : mode = 0
  · subst mode
    exact check_uy2_slice_eight hl4_cond hm_eq hx1X hx2X hx3X hx4X hx5X h0X hLPdiff
      hshift_sound hfin hsum_err hL4_pos hL4_hi hl4Hi_nn hmy1 hmy2 hmy3 hmok hy6 hcheck
  · exact check_uy2_exact_slices mode hl4_cond hm_eq hx1X hx2X hx3X hx4X hx5X h0X hLPdiff
      hshift_sound hfin hsum_err (by omega) hmok hy6 hcheck

private theorem deltaY_perm_eq' (slot : Fin 3) (x : Fin 6 → ℝ) :
    deltaY (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
      (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) =
      deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  fin_cases slot
  · simp [fCycPerm, deltaY, deltaX]
  · simp [fCycPerm, deltaY, deltaX]; ring
  · simp [fCycPerm, deltaY, deltaX]; ring
theorem checkUy2Leaf5D_sound (mode : Nat) (slot : Fin 3) (cLin s0 : QR) (useQuad : Bool) (b : CBox6)
    (hchk : checkUy2Leaf5D mode slot cLin s0 useQuad b = true)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  have heq : uy2Target slot (qrToQ cLin : ℝ) x =
      uy2Core (qrToQ cLin : ℝ) (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm
        slot).2.2.1)
        (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) :=
          by
    fin_cases slot <;> simp [uy2Target, fCycPerm]
  rw [heq]
  have hd_perm : 0 < deltaY (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
      (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) := by
        rwa [deltaY_perm_eq' slot x]
  unfold checkUy2Leaf5D at hchk
  have hcs : (decide (cLin.n ≤ 0) && decide (0 < s0.n) && decide (mode ≤ 2)) = true := by
    by_contra hc; simp only [Bool.not_eq_true] at hc; simp [hc] at hchk
  simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set p := fCycPerm slot
  have hbox : (qrPosIccB (b.lo p.1) (b.hi p.1) && qrPosIccB (b.lo p.2.1) (b.hi p.2.1) && qrPosIccB
    (b.lo p.2.2.1) (b.hi p.2.2.1) &&
      qrPosIccB (b.lo p.2.2.2.1) (b.hi p.2.2.2.1) && qrPosIccB (b.lo p.2.2.2.2.1) (b.hi p.2.2.2.2.1)
        &&
      qrPosIccB (b.lo p.2.2.2.2.2) (b.hi p.2.2.2.2.2) &&
      modeOkB mode (b.lo p.2.2.2.2.2) (b.hi p.2.2.2.2.2) &&
      diffSqNonnegB (b.lo p.2.1) (b.hi p.2.1) (b.lo p.2.2.1) (b.hi p.2.2.1) (b.lo p.2.2.2.1)) = true
        := by
    by_contra hb; simp only [Bool.not_eq_true] at hb; simp only [hb, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true] at hchk
  simp only [hbox, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
  simp only [Bool.and_eq_true] at hbox
  obtain ⟨⟨⟨⟨⟨⟨⟨h1p, h2p⟩, h3p⟩, h4p⟩, h5p⟩, h6p⟩, hmok⟩, hdsq⟩ := hbox
  exact checkUy2Core5DK_sound hcs.1.1 hcs.1.2 hcs.2 h1p h2p h3p h4p h5p h6p hmok hdsq hchk
    (hx p.1) (hx p.2.1) (hx p.2.2.1) (hx p.2.2.2.1) (hx p.2.2.2.2.1) (hx p.2.2.2.2.2) hd_perm
theorem checkFermat5DTree_sound (mode : Nat) (slot : Fin 3) (cLin : QR) (symPairs : List (Fin 6 ×
  Fin 6))
    (root : CBox6) (tree : FermatTree)
    (hchk : checkFermat5DTree mode slot cLin symPairs root tree = true) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x →
      (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  induction tree generalizing root with
  | leaf s0 useQuad =>
    intro x hx _ hd
    exact checkUy2Leaf5D_sound mode slot cLin s0 useQuad root hchk x hx hd
  | bisect dim cut l r ihl ihr =>
      intro x hx hsym hd
      simp only [checkFermat5DTree, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨_, _⟩, hL⟩, hR⟩ := hchk
      by_cases hle : x dim ≤ (qrToQ cut : ℝ)
      · refine ihl (boxSplitLeft root dim cut) hL x (fun i => ?_) hsym hd
        unfold tBox boxSplitLeft; by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [ite_eq_right hi]; exact hx i
      · refine ihr (boxSplitRight root dim cut) hR x (fun i => ?_) hsym hd
        unfold tBox boxSplitRight; by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
        · simp only [ite_eq_right hi]; exact hx i
  | symPrune a b =>
      intro x hx hsym _
      simp only [checkFermat5DTree, Bool.and_eq_true] at hchk
      have hmem : (a, b) ∈ symPairs := by
        unfold memSymPair at hchk; obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp hchk.1
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases p with ⟨p1, p2⟩; dsimp only at heq; obtain ⟨he1, he2⟩ := heq; subst he1; subst he2;
          exact hp
      have hle : x a ≤ x b := hsym (a, b) hmem
      have hlt : (qrToQ (root.hi b) : ℝ) < (qrToQ (root.lo a) : ℝ) := qr_lt_real' hchk.2
      have hxa : (qrToQ (root.lo a) : ℝ) ≤ x a := (hx a).1
      have hxb : x b ≤ (qrToQ (root.hi b) : ℝ) := (hx b).2
      linarith
end Kepler.Nli.LpCompact.Fermat5D
