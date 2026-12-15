/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.BaseExpr
public import LeanPool.YuHalfStability.QStab.Stage2.PairReduction

/-!
# C-B3 certificate: the generic base gap at `realArith` is the real base gap

`baseGap_real_eq` (contract with `BaseSound.lean`, W7): at `QStab.Sec9.realArith` the generic base
gap
`baseGap` of `QStab/Cert/BaseExpr.lean` equals `E G((1 + T_ρ f)/2) - (r - 1) B̂(E f)` with `ρ =
rhoOf r` and
`f = baseFun (baseSets idx)`, the quantity of `BaseReduced` (`QStab/Stage2/Conditions.lean`; (M)
Lemma 9.11 (9.29),
`refs/M/qstability_below_one_v6.txt` l. 3051-3148; `refs/check/programs/induction.py`, `base`, l.
352-379).

* `rA_*`: the `realArith` operations are the real ones.
* `ptOf`, `cubeEquiv`, `sum_cube3`: the codes `0, …, 7` enumerate `{-1, 1}³` (`code3`).
* `foldl_range_add`, `foldl_range_ite`: the left folds over `List.range n` are finite sums.
* `kf_real`, `wt_real`, `sum_K_eq_one`: the weights are the noise kernel, which sums to `1`.
* `memOf_iff`: the membership tests `memOf` are the sets `baseSets` (finite check).
* `wsum_true`, `wsum_false`, `half_one_add_T`, `one_sub_half`: `p_x = (1 + T_ρ f x)/2`, `q_x = 1 -
p_x`.
* `G_eq_G2`: `G p = G2 p (1 - p)` for every real `p` (`1 - (2p - 1)² = 4 p (1 - p)`).
* `rhoA_real`, `Ef_real`, `powS_real`, `PhatA_real`, `BhatA_real`, `EG_real`, and `baseGap_real_eq`.
-/

@[expose] public section

namespace QStab.Sec9.CB3

open QStab QStab.Sec9 Finset

/-! ## The `realArith` operations -/

theorem rA_add (a b : ℝ) : realArith.add a b = a + b := rfl

theorem rA_neg (a : ℝ) : realArith.neg a = -a := rfl

theorem rA_mul (a b : ℝ) : realArith.mul a b = a * b := rfl

theorem rA_inv (a : ℝ) : realArith.inv a = a⁻¹ := rfl

theorem rA_sqrt (a : ℝ) : realArith.sqrt a = Real.sqrt a := rfl

theorem rA_sq (a : ℝ) : realArith.sq a = a ^ 2 := by
  change a * a = a ^ 2; ring

theorem rA_ofRat (n : ℤ) (d : ℕ) : realArith.ofRat n d = (n : ℝ) / (d : ℝ) := rfl

theorem rA_sub (a b : ℝ) : realArith.sub a b = a - b := by
  change a + -b = a - b; ring

theorem rA_div (a b : ℝ) : realArith.div a b = a / b := by
  change a * b⁻¹ = a / b; ring

theorem rA_ofInt (n : ℤ) : realArith.ofInt n = (n : ℝ) := by
  change (n : ℝ) / ((1 : ℕ) : ℝ) = n; simp

theorem rA_LG : realArith.LG = ((LG : ℚ) : ℝ) := by
  change ((327 : ℤ) : ℝ) / ((500 : ℕ) : ℝ) = ((LG : ℚ) : ℝ); norm_num [LG]

theorem rA_UG : realArith.UG = ((UG : ℚ) : ℝ) := by
  change ((-6 : ℤ) : ℝ) / ((25 : ℕ) : ℝ) = ((UG : ℚ) : ℝ); norm_num [UG]

theorem rA_VG : realArith.VG = ((VG : ℚ) : ℝ) := by
  change ((113 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) = ((VG : ℚ) : ℝ); norm_num [VG]

/-! ## Codes of the points of `{-1, 1}³` -/

/-- The point of `{-1,1}³` with code `c` (bit `i` = coordinate `i`; inverse of `code3` on `c < 8`).
-/
def ptOf (c : Nat) : Fin 3 → Bool := fun i => c.testBit i.val

theorem code3_lt (x : Fin 3 → Bool) : code3 x < 8 := by
  unfold code3; split_ifs <;> omega

theorem code3_ptOf : ∀ c : Fin 8, code3 (ptOf c) = c := by decide

theorem ptOf_code3 : ∀ x : Fin 3 → Bool, ptOf (code3 x) = x := by decide

/-- `{-1, 1}³ ≃ Fin 8` by the binary code. -/
def cubeEquiv : (Fin 3 → Bool) ≃ Fin 8 where
  toFun x := ⟨code3 x, code3_lt x⟩
  invFun c := ptOf c
  left_inv x := ptOf_code3 x
  right_inv c := Fin.ext (code3_ptOf c)

/-- Sums over the cube are sums over the codes `0, …, 7`. -/
theorem sum_cube3 (F : (Fin 3 → Bool) → ℝ) : ∑ x, F x = ∑ c ∈ range 8, F (ptOf c) := by
  rw [← Fin.sum_univ_eq_sum_range (fun c => F (ptOf c)) 8]
  exact Fintype.sum_equiv cubeEquiv F (fun c : Fin 8 => F (ptOf c))
    (fun x => by simp only [cubeEquiv, Equiv.coe_fn_mk]; rw [ptOf_code3])

/-! ## Left folds over `List.range` -/

theorem foldl_range_add (g : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    (List.range n).foldl (fun acc y => acc + g y) a = a + ∑ y ∈ range n, g y := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; simp; ring

theorem foldl_range_ite (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    (List.range n).foldl (fun acc y => if P y then acc + g y else acc) a =
      a + ∑ y ∈ range n, if P y then g y else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> ring

/-! ## The noise kernel -/

theorem kf_real (ρ : ℝ) (a b : Bool) : kf realArith ρ a b = kfac ρ a b := by
  unfold kf kfac
  split_ifs <;> simp only [rA_mul, rA_add, rA_sub, rA_ofInt, rA_ofRat] <;> push_cast <;> ring

theorem wt_real (ρ : ℝ) (c d : ℕ) : wt realArith ρ c d = ∏ i : Fin 3, kfac ρ (ptOf c i) (ptOf d i)
  := by
  rw [Fin.prod_univ_three]
  simp only [wt, rA_mul, kf_real]
  rfl

theorem sum_kfac (ρ : ℝ) (a : Bool) : ∑ b : Bool, kfac ρ a b = 1 := by
  cases a <;> simp [kfac] <;> ring

theorem sum_K_eq_one (ρ : ℝ) (x : Fin 3 → Bool) : ∑ y : Fin 3 → Bool, ∏ i, kfac ρ (x i) (y i) = 1
  := by
  have h := (Finset.prod_univ_sum (fun _ : Fin 3 => (univ : Finset Bool)) (fun i b => kfac ρ (x i)
    b)).symm
  rw [Fintype.piFinset_univ] at h
  rw [h, Finset.prod_congr rfl (fun i _ => sum_kfac ρ (x i))]
  simp

/-! ## The base sets -/

theorem memOf_iff : ∀ (idx : Fin 7) (d : Fin 8), (code3 (ptOf d) ∈ baseSets idx ↔ memOf idx.val d =
  true) := by
  decide

theorem baseFun_ptOf (idx : Fin 7) {d : ℕ} (hd : d < 8) :
    baseFun (baseSets idx) (ptOf d) = if memOf idx.val d = true then 1 else -1 := by
  have h := memOf_iff idx ⟨d, hd⟩
  unfold baseFun
  by_cases hm : memOf idx.val d = true
  · rw [ite_eq_left (h.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (fun h' => hm (h.mp h')), ite_eq_right hm]

/-! ## `p_x` and `q_x` -/

theorem wsum_true (ρ : ℝ) (idx : Fin 7) (c : ℕ) :
    wsum realArith ρ (memOf idx.val) true c =
      ∑ y, (∏ i, kfac ρ (ptOf c i) (y i)) * (if code3 y ∈ baseSets idx then 1 else 0) := by
  unfold wsum
  simp only [rA_add]
  rw [foldl_range_ite (fun y => memOf idx.val y = true) (fun y => wt realArith ρ c y), rA_ofInt,
    sum_cube3]
  push_cast
  rw [zero_add]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd8 := mem_range.mp hd
  rw [wt_real, code3_ptOf ⟨d, hd8⟩]
  have h := memOf_iff idx ⟨d, hd8⟩
  rw [code3_ptOf ⟨d, hd8⟩] at h
  by_cases hm : memOf idx.val d = true
  · rw [ite_eq_left hm, ite_eq_left (h.mpr hm), mul_one]
  · rw [ite_eq_right hm, ite_eq_right (fun h' => hm (h.mp h')), mul_zero]

theorem wsum_false (ρ : ℝ) (idx : Fin 7) (c : ℕ) :
    wsum realArith ρ (memOf idx.val) false c =
      ∑ y, (∏ i, kfac ρ (ptOf c i) (y i)) * (if code3 y ∈ baseSets idx then 0 else 1) := by
  unfold wsum
  simp only [rA_add]
  rw [foldl_range_ite (fun y => memOf idx.val y = false) (fun y => wt realArith ρ c y), rA_ofInt,
    sum_cube3]
  push_cast
  rw [zero_add]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd8 := mem_range.mp hd
  rw [wt_real, code3_ptOf ⟨d, hd8⟩]
  have h := memOf_iff idx ⟨d, hd8⟩
  rw [code3_ptOf ⟨d, hd8⟩] at h
  by_cases hm : memOf idx.val d = true
  · rw [ite_eq_right (by simp [hm]), ite_eq_left (h.mpr hm), mul_zero]
  · rw [ite_eq_left (by simpa using hm), ite_eq_right (fun h' => hm (h.mp h')), mul_one]

theorem pq_sum (ρ : ℝ) (idx : Fin 7) (x : Fin 3 → Bool) :
    (∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then (1 : ℝ) else 0)) +
      (∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then (0 : ℝ) else 1)) = 1 := by
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (fun y _ => ?_)).trans (sum_K_eq_one ρ x)
  split_ifs <;> ring

theorem T_eq_pq (ρ : ℝ) (idx : Fin 7) (x : Fin 3 → Bool) :
    T ρ (baseFun (baseSets idx)) x =
      (∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then (1 : ℝ) else 0)) -
        (∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then (0 : ℝ) else 1)) := by
  unfold T baseFun
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs <;> ring

theorem half_one_add_T (ρ : ℝ) (idx : Fin 7) (x : Fin 3 → Bool) :
    (1 + T ρ (baseFun (baseSets idx)) x) / 2 =
      ∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then 1 else 0) := by
  have h1 := pq_sum ρ idx x
  rw [T_eq_pq]; linarith

theorem one_sub_half (ρ : ℝ) (idx : Fin 7) (x : Fin 3 → Bool) :
    1 - (1 + T ρ (baseFun (baseSets idx)) x) / 2 =
      ∑ y, (∏ i, kfac ρ (x i) (y i)) * (if code3 y ∈ baseSets idx then 0 else 1) := by
  have h1 := pq_sum ρ idx x
  rw [T_eq_pq]; linarith

/-! ## `G = G2` -/

theorem G_eq_G2 (p : ℝ) : G p = G2 realArith p (1 - p) := by
  have h1 : 1 - (2 * p - 1) ^ 2 = 4 * (p * (1 - p)) := by ring
  simp only [G, psi, Spec.D, hfun, lam, G2, rA_add, rA_mul, rA_sub, rA_div, rA_sqrt, rA_sq,
    rA_ofInt, rA_LG,
    rA_UG, rA_VG, h1]
  push_cast
  ring

/-! ## The remaining pieces -/

theorem rhoA_real (r : ℝ) : rhoA realArith r = rhoOf r := by
  simp only [rhoA, rhoOf, rA_sqrt, rA_sub, rA_sq, rA_ofInt]
  push_cast
  ring_nf

theorem Ef_real (idx : Fin 7) : Ef realArith (memOf idx.val) = E (baseFun (baseSets idx)) := by
  unfold Ef E
  simp only [rA_mul, rA_add, rA_ofRat, rA_ofInt]
  rw [foldl_range_add, sum_cube3]
  rw [Finset.sum_congr rfl (fun d hd => baseFun_ptOf idx (mem_range.mp hd))]
  simp only [Fintype.card_fin]
  push_cast
  rw [zero_add]
  have e : ∀ d ∈ range 8, (if memOf idx.val d = true then (1 : ℝ) else -1) =
      (if memOf idx.val d = true then ((1 : ℤ) : ℝ) else ((-1 : ℤ) : ℝ)) := by
    intro d _; push_cast; rfl
  rw [Finset.sum_congr rfl e]
  push_cast
  ring

theorem powS_real (m : ℝ) (n : ℕ) : powS realArith m n = m ^ (n + 1) := by
  induction n with
  | zero => simp [powS]
  | succ n ih => simp only [powS, rA_mul, ih]; ring

theorem ofFn_getD (c : Cell) (j : Fin 12) : (List.ofFn c.coef).getD j.val 0 = c.coef j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem PhatA_real (c : Cell) (m : ℝ) : PhatA realArith (List.ofFn c.coef) m = Phat c m := by
  unfold PhatA Phat
  simp only [rA_add, rA_mul, rA_ofRat, rA_ofInt, powS_real]
  rw [foldl_range_add, ← Fin.sum_univ_eq_sum_range]
  refine congrArg₂ (· + ·) (by push_cast; ring) (Finset.sum_congr rfl (fun j _ => ?_))
  rw [ofFn_getD]
  norm_num

theorem BhatA_real (c : Cell) (m : ℝ) : BhatA realArith (List.ofFn c.coef) m = Bhat c m := by
  unfold BhatA Bhat
  rw [rA_mul, rA_sub, rA_sq, rA_ofInt, PhatA_real]
  push_cast
  ring

theorem EG_real (ρ : ℝ) (idx : Fin 7) :
    EG realArith ρ (memOf idx.val) = E (fun x => G ((1 + T ρ (baseFun (baseSets idx)) x) / 2)) := by
  unfold EG E
  simp only [rA_mul, rA_add, rA_ofRat, rA_ofInt]
  rw [foldl_range_add, sum_cube3]
  have key : ∀ c ∈ range 8,
      G2 realArith (wsum realArith ρ (memOf idx.val) true c) (wsum realArith ρ (memOf idx.val)
        false c) =
        G ((1 + T ρ (baseFun (baseSets idx)) (ptOf c)) / 2) := by
    intro c _
    rw [wsum_true, wsum_false, ← half_one_add_T, ← one_sub_half, G_eq_G2]
  rw [Finset.sum_congr rfl key]
  simp only [Fintype.card_fin]
  push_cast
  ring

/-- **Contract with W7 (`BaseSound.lean`).** At `realArith` the generic gap is the real base gap of
`BaseReduced`. -/
theorem baseGap_real_eq (c : Cell) (idx : Fin 7) (r : ℝ) :
    baseGap realArith (List.ofFn c.coef) (memOf idx.val) r =
      E (fun x => G ((1 + T (rhoOf r) (baseFun (baseSets idx)) x) / 2)) -
        (r - 1) * Bhat c (E (baseFun (baseSets idx))) := by
  unfold baseGap
  rw [rA_sub, rA_mul, rA_sub, rA_ofInt, rhoA_real, EG_real, BhatA_real, Ef_real]
  push_cast
  ring

end QStab.Sec9.CB3
