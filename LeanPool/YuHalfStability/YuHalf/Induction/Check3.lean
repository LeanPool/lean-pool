/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Duality.GeometricMeans
public import LeanPool.YuHalfStability.YuHalf.Cert.Check3Eval
public import LeanPool.YuHalfStability.YuHalf.Profile.IsoProfile
public import LeanPool.YuHalfStability.QStab.Stage2.Conditions

/-!
# `YuHalf.Induction.Check3`: Base case for at most three active coordinates

The lower bound in Proposition 4.22(3) follows from `check3All_true`.

Connects `YuHalf.Cert.Check3Eval.check3All_true` to `ℝ` and arbitrary finite hypercubes `ι → Bool`:
1. Reduces any monotone Boolean `f : (ι → Bool) → ℝ` with `(QStab.Sec9.activeSet f).card ≤ 3` to a
   monotone Boolean function on `Fin 3 → Bool` preserving `E`, `T_ρ`, `y_gm`, `z_gm`, `IsConst`, and
   `IsDictator`
   (matching `QStab/Stage2/Conditions.lean` and `QStab/Cert/BaseBridge.lean`).
2. Connects the 20 monotone 8-bit masks in `Check3Eval.mono3List` (`2` constants, `3` dictators,
`15` strict
   functions) and `evalGVertexOverS` across all 64 contiguous `d`-intervals covering `(0, 1/20]` to
   `y_gm d f` and `z_gm d f`, proving **`base_case_le_three`**!
-/

@[expose] public section

namespace YuHalf.Induction

open YuHalf.Cert
open YuHalf.Cert.Check3Eval
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Kernel
open YuHalf.Profile
open YuHalf.Duality

universe u

/-! ## 1. Active-Coordinate Factoring `(ι → Bool) → (Fin 3 → Bool)` -/

private lemma fc_eq_zero_of_not_mem_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {S : Finset ι} {i : ι}
    (hiS : i ∈ S) (hi : i ∉ QStab.Sec9.activeSet f) :
    QStab.fc f S = 0 := by
  have hna : ∀ x, f (Function.update x i true) = f (Function.update x i false) := by
    intro x
    by_contra hne
    apply hi
    simp only [QStab.Sec9.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hne⟩
  unfold QStab.fc
  rw [← QStab.Compression.E_secS i (fun x => f x * QStab.chi S x)]
  have hzero : QStab.secS i (fun x => f x * QStab.chi S x) = fun _ => 0 := by
    funext x
    unfold QStab.secS
    dsimp only
    have hchi : ∀ b : Bool, QStab.chi S (Function.update x i b) =
        QStab.sgn b * ∏ j ∈ S.erase i, QStab.sgn (x j) := by
      intro b
      unfold QStab.chi
      rw [← Finset.mul_prod_erase S _ hiS, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hna x, hchi true, hchi false]
    simp [QStab.sgn]
  rw [hzero, QStab.E_const]

private lemma eq_of_eq_on_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x y : ι → Bool}
    (hxy : ∀ i ∈ QStab.Sec9.activeSet f, x i = y i) :
    f x = f y := by
  rw [QStab.fourier_expansion f x, QStab.fourier_expansion f y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ⊆ QStab.Sec9.activeSet f
  · congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hS hi)]
  · obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hS
    rw [fc_eq_zero_of_not_mem_activeSet hiS hiA, zero_mul, zero_mul]

private lemma E_chi_eq {β : Type*} [Fintype β] [DecidableEq β] (S : Finset β) :
    QStab.E (QStab.chi S) = if S = ∅ then 1 else 0 := by
  have h := QStab.E_chi_mul_chi S ∅
  simpa only [QStab.chi_empty, mul_one] using h

private lemma E_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (g : (α → Bool) → ℝ) :
    QStab.E (fun x : β → Bool => g (fun a => x (emb a))) = QStab.E g := by
  have hg : (fun x : β → Bool => g (fun a => x (emb a))) =
      fun x => ∑ U : Finset α, QStab.fc g U * QStab.chi (U.map emb) x := by
    funext x
    rw [QStab.fourier_expansion g (fun a => x (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [QStab.Sec9.chi_comp_proj]
  rw [hg, QStab.E_sum]
  simp_rw [QStab.E_smul, E_chi_eq, Finset.map_eq_empty]
  simp [QStab.fc_empty]

private lemma T_sum {ι γ : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (s : Finset γ)
    (F : γ → (ι → Bool) → ℝ) (x : ι → Bool) :
    QStab.T ρ (fun y => ∑ c ∈ s, F c y) x = ∑ c ∈ s, QStab.T ρ (F c) x := by
  unfold QStab.T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma T_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (ρ : ℝ) (g : (α → Bool) → ℝ) (x : β → Bool) :
    QStab.T ρ (fun y : β → Bool => g (fun a => y (emb a))) x = QStab.T ρ g (fun a => x (emb a)) :=
      by
  have hg : (fun y : β → Bool => g (fun a => y (emb a))) =
      fun y => ∑ U : Finset α, QStab.fc g U * QStab.chi (U.map emb) y := by
    funext y
    rw [QStab.fourier_expansion g (fun a => y (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [QStab.Sec9.chi_comp_proj]
  rw [hg, T_sum, QStab.T_eq_sum_fc]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [QStab.T_smul, QStab.T_chi, Finset.card_map, ← QStab.Sec9.chi_comp_proj]
  ring

private lemma y_gm_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (d : ℝ) (g : (α → Bool) → ℝ) :
    yGm d (fun x : β → Bool => g (fun a => x (emb a))) = yGm d g := by
  unfold yGm
  simp_rw [T_comp_proj emb (1 - 2 * d) g]
  rw [E_comp_proj emb (fun y => GKern ((1 + QStab.T (1 - 2 * d) g y) / 2))]

private lemma z_gm_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (d : ℝ) (g : (α → Bool) → ℝ) :
    zGm d (fun x : β → Bool => g (fun a => x (emb a))) = zGm d g := by
  unfold zGm
  simp_rw [T_comp_proj emb (1 - 2 * d) g]
  rw [E_comp_proj emb (fun y => GKern ((1 - QStab.T (1 - 2 * d) g y) / 2))]

/-! ## 2. `{0, 1}³` Binary Coding & Classification Into `Check3Eval.mono3List` -/

private def ptOf (c : Nat) : Fin 3 → Bool := fun i => c.testBit i.val

private lemma code3_lt (x : Fin 3 → Bool) : QStab.Sec9.code3 x < 8 := by
  unfold QStab.Sec9.code3; split_ifs <;> omega

private lemma code3_ptOf : ∀ c : Fin 8, QStab.Sec9.code3 (ptOf c.val) = c.val := by decide

private lemma ptOf_code3 : ∀ x : Fin 3 → Bool, ptOf (QStab.Sec9.code3 x) = x := by decide

private def cubeEquiv : (Fin 3 → Bool) ≃ Fin 8 where
  toFun x := ⟨QStab.Sec9.code3 x, code3_lt x⟩
  invFun c := ptOf c.val
  left_inv x := ptOf_code3 x
  right_inv c := Fin.ext (code3_ptOf c)

private lemma sum_cube3_fin8 (F : (Fin 3 → Bool) → ℝ) :
    ∑ x, F x = ∑ c : Fin 8, F (ptOf c.val) :=
  Fintype.sum_equiv cubeEquiv F (fun c : Fin 8 => F (ptOf c.val))
    (fun x => by simp only [cubeEquiv, Equiv.coe_fn_mk]; rw [ptOf_code3])

private lemma sum_cube3 (F : (Fin 3 → Bool) → ℝ) :
    ∑ x, F x = ∑ c ∈ Finset.range 8, F (ptOf c) := by
  rw [sum_cube3_fin8, Fin.sum_univ_eq_sum_range (fun c => F (ptOf c)) 8]

private def maskFun (mask : Nat) (x : Fin 3 → Bool) : ℝ :=
  QStab.sgn (bitAt mask (QStab.Sec9.code3 x) == 1)

private def eval8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (x : Fin 3 → Bool) : Bool :=
  match x 0, x 1, x 2 with
  | false, false, false => b0
  | true,  false, false => b1
  | false, true,  false => b2
  | true,  true,  false => b3
  | false, false, true  => b4
  | true,  false, true  => b5
  | false, true,  true  => b6
  | true,  true,  true  => b7

private def mono8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (!b0 || b1) && (!b0 || b2) && (!b0 || b4) &&
  (!b1 || b3) && (!b1 || b5) &&
  (!b2 || b3) && (!b2 || b6) &&
  (!b4 || b5) && (!b4 || b6) &&
  (!b3 || b7) && (!b5 || b7) && (!b6 || b7)

private def maskOf8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) +
  (if b2 then 4 else 0) + (if b3 then 8 else 0) +
  (if b4 then 16 else 0) + (if b5 then 32 else 0) +
  (if b6 then 64 else 0) + (if b7 then 128 else 0)

private lemma mono8_to_mono3List :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      mono8 b0 b1 b2 b3 b4 b5 b6 b7 = true →
      (maskOf8 b0 b1 b2 b3 b4 b5 b6 b7 ∈ mono3List) ∧
      (∀ x : Fin 3 → Bool,
        eval8 b0 b1 b2 b3 b4 b5 b6 b7 x =
          (bitAt (maskOf8 b0 b1 b2 b3 b4 b5 b6 b7) (QStab.Sec9.code3 x) == 1)) := by
  decide

private def pt3 (b0 b1 b2 : Bool) : Fin 3 → Bool := ![b0, b1, b2]

private lemma pt3_le {b0 b1 b2 c0 c1 c2 : Bool} (h0 : b0 ≤ c0) (h1 : b1 ≤ c1) (h2 : b2 ≤ c2) :
    pt3 b0 b1 b2 ≤ pt3 c0 c1 c2 := by
  intro i; fin_cases i <;> assumption

private lemma eq_pt3 (x : Fin 3 → Bool) : pt3 (x 0) (x 1) (x 2) = x := by
  funext i; fin_cases i <;> rfl

open Classical in
private lemma sgn_decide_eq {v : ℝ} (hv : v = 1 ∨ v = -1) :
    QStab.sgn (decide (v = 1)) = v := by
  rcases hv with rfl | rfl <;> norm_num [QStab.sgn]

private lemma imp_of_sgn_le {a b : Bool} (h : QStab.sgn a ≤ QStab.sgn b) : (!a || b) = true := by
  cases a <;> cases b <;> first | rfl | norm_num [QStab.sgn] at h

private lemma exists_mask_of_fin3_mono {g : (Fin 3 → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : Monotone g) :
    ∃ mask ∈ mono3List, g = maskFun mask := by
  classical
  let b (b0 b1 b2 : Bool) : Bool := decide (g (pt3 b0 b1 b2) = 1)
  have hb_sgn : ∀ b0 b1 b2, QStab.sgn (b b0 b1 b2) = g (pt3 b0 b1 b2) :=
    fun b0 b1 b2 => sgn_decide_eq (hB (pt3 b0 b1 b2))
  have h_edge : ∀ {b0 b1 b2 c0 c1 c2 : Bool}, b0 ≤ c0 → b1 ≤ c1 → b2 ≤ c2 →
      (!b b0 b1 b2 || b c0 c1 c2) = true := by
    intro b0 b1 b2 c0 c1 c2 h0 h1 h2
    apply imp_of_sgn_le
    rw [hb_sgn, hb_sgn]
    exact hmono (pt3_le h0 h1 h2)
  have hmono8 : mono8 (b false false false) (b true false false) (b false true false)
      (b true true false) (b false false true) (b true false true)
      (b false true true) (b true true true) = true := by
    unfold mono8
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact h_edge (by decide) (by decide) (by decide)
  obtain ⟨hmem, heval⟩ := mono8_to_mono3List _ _ _ _ _ _ _ _ hmono8
  refine ⟨_, hmem, funext fun x => ?_⟩
  conv_lhs => rw [← eq_pt3 x, ← hb_sgn (x 0) (x 1) (x 2)]
  have hgx : b (x 0) (x 1) (x 2) = eval8 (b false false false) (b true false false)
      (b false true false) (b true true false) (b false false true) (b true false true)
      (b false true true) (b true true true) x := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [eval8, h0, h1, h2]
  rw [hgx, heval x]
  rfl

/-! ## 3. Unpacking `check3All_true` & Finite Properties on `mono3List` -/

private lemma checkMono3List_mono3List : checkMono3List mono3List 0 0 0 = true := by
  have h1 := (band_eq_true_iff.mp check3All_true).1
  exact (band_eq_true_iff.mp h1).2

private lemma checkMono3List_sound (l : List Nat) :
    ∀ nC nD nS, checkMono3List l nC nD nS = true →
      ∀ mask ∈ l,
        (popcount8 mask = 0 ∨ popcount8 mask = 8) ∨
        isDict3 mask = true ∨
        checkStrictMaskLoop mask (dualMask3 mask)
          (SValPt (B.ofRat (Int.ofNat (popcount8 mask)) 8)) 64 = true := by
  induction l with
  | nil =>
    intro _ _ _ _ _ hmem
    cases hmem
  | cons hd tl ih =>
    intro nC nD nS h mask hmem
    unfold checkMono3List at h
    dsimp only at h
    rcases List.mem_cons.mp hmem with rfl | htl
    · cases hc : bor (Nat.beq (popcount8 mask) 0) (Nat.beq (popcount8 mask) 8)
      · rw [hc, bsel_false] at h
        cases hdict : isDict3 mask
        · rw [hdict, bsel_false] at h
          exact Or.inr (Or.inr (band_eq_true_iff.mp h).1)
        · exact Or.inr (Or.inl rfl)
      · rcases bor_eq_true_iff.mp hc with h0 | h8
        · exact Or.inl (Or.inl (Nat.eq_of_beq_eq_true h0))
        · exact Or.inl (Or.inr (Nat.eq_of_beq_eq_true h8))
    · cases hc : bor (Nat.beq (popcount8 hd) 0) (Nat.beq (popcount8 hd) 8)
      · rw [hc, bsel_false] at h
        cases hdict : isDict3 hd
        · rw [hdict, bsel_false] at h
          exact ih _ _ _ (band_eq_true_iff.mp h).2 mask htl
        · rw [hdict, bsel_true] at h
          exact ih _ _ _ h mask htl
      · rw [hc, bsel_true] at h
        exact ih _ _ _ h mask htl

private lemma checkStrictMaskLoop_sound (mask dualM : Nat) (sc : B) :
    ∀ n, checkStrictMaskLoop mask dualM sc n = true →
      ∀ idx < n,
        B.le minStrictMargin
          (B.sub (B.sqrt (B.mul (avgGOverS mask (dIntervalAt idx))
                                (avgGOverS dualM (dIntervalAt idx)))) sc) = true := by
  intro n
  induction n with
  | zero =>
    intro _ _ hlt; omega
  | succ m ih =>
    intro h idx hlt
    unfold checkStrictMaskLoop at h
    obtain ⟨hHere, hRest⟩ := band_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · exact ih hRest idx hlt'
    · exact hHere

private lemma mono3List_dual_mem : ∀ m ∈ mono3List, dualMask3 m ∈ mono3List := by decide

private lemma mono3List_popcount_zero :
    ∀ m ∈ mono3List, popcount8 m = 0 →
      ∀ x : Fin 3 → Bool, (bitAt m (QStab.Sec9.code3 x) == 1) = false := by decide

private lemma mono3List_popcount_eight :
    ∀ m ∈ mono3List, popcount8 m = 8 →
      ∀ x : Fin 3 → Bool, (bitAt m (QStab.Sec9.code3 x) == 1) = true := by decide

private lemma mono3List_dict :
    ∀ m ∈ mono3List, isDict3 m = true →
      ∃ i : Fin 3, ∀ x : Fin 3 → Bool, (bitAt m (QStab.Sec9.code3 x) == 1) = x i := by decide

private lemma mono3List_popcount_le : ∀ m ∈ mono3List, popcount8 m ≤ 8 := by decide

private lemma mono3List_popcount_sum :
    ∀ m ∈ mono3List, ∑ c : Fin 8, bitAt m c.val = popcount8 m := by decide

private lemma mono3List_bitAt_dichotomy :
    ∀ m ∈ mono3List, ∀ c : Fin 8, bitAt m c.val = 0 ∨ bitAt m c.val = 1 := by decide

private lemma mono3List_dual_bit :
    ∀ m ∈ mono3List, ∀ z : Fin 3 → Bool,
      (bitAt (dualMask3 m) (QStab.Sec9.code3 z) == 1) =
        !(bitAt m (QStab.Sec9.code3 (fun i => !z i)) == 1) := by decide

private lemma sgn_not (b : Bool) : QStab.sgn (!b) = -QStab.sgn b := by
  cases b <;> norm_num [QStab.sgn]

private lemma maskFun_dual_eq {m : Nat} (hm : m ∈ mono3List) :
    maskFun (dualMask3 m) = fDual (maskFun m) := by
  funext z
  unfold maskFun fDual
  rw [mono3List_dual_bit m hm z, sgn_not]

private lemma half_one_add_E_maskFun {m : Nat} (hm : m ∈ mono3List) :
    (1 + QStab.E (maskFun m)) / 2 = (popcount8 m : ℝ) / 8 := by
  have hsum : ∑ z : Fin 3 → Bool, maskFun m z = 2 * (popcount8 m : ℝ) - 8 := by
    rw [sum_cube3_fin8]
    have hpt : ∀ c : Fin 8, maskFun m (ptOf c.val) = 2 * (bitAt m c.val : ℝ) - 1 := by
      intro c
      unfold maskFun
      rw [code3_ptOf c]
      rcases mono3List_bitAt_dichotomy m hm c with h0 | h1
      · rw [h0]; norm_num [QStab.sgn]
      · rw [h1]; norm_num [QStab.sgn]
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    have hpop : (∑ c : Fin 8, (bitAt m c.val : ℝ)) = (popcount8 m : ℝ) := by
      exact_mod_cast mono3List_popcount_sum m hm
    rw [hpop]
    norm_num
  unfold QStab.E
  rw [hsum]
  simp only [Fintype.card_fin]
  ring

/-! ## 4. Dictators on `Fin 3 → Bool` -/

private lemma y_gm_dictator_fin3 {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) (i : Fin 3) :
    yGm d (fun x : Fin 3 → Bool => QStab.sgn (x i)) = 1 := by
  set g : (Fin 3 → Bool) → ℝ := fun x => QStab.sgn (x i)
  set F : (Fin 3 → Bool) → ℝ := fun x => GKern ((1 + QStab.T (1 - 2 * d) g x) / 2)
  have hcomp := QStab.E_comp_not F
  have hsum := QStab.E_add F (fun x => F (fun j => !x j))
  have hpt : ∀ x : Fin 3 → Bool, F x + F (fun j => !x j) = 2 * sReal d := by
    intro x
    dsimp [F, g]
    rw [QStab.T_sgn, QStab.T_sgn]
    have hsym := G_kern_add_symm d
    unfold sReal
    cases hx : x i <;> simp only [Bool.not_true, Bool.not_false, QStab.sgn, ite_true,
      Bool.false_eq_true, ite_false, mul_one, mul_neg]
    · rw [show (1 + -(1 - 2 * d)) / 2 = d by ring,
          show (1 + (1 - 2 * d)) / 2 = 1 - d by ring, hsym]
    · rw [show (1 + (1 - 2 * d)) / 2 = 1 - d by ring,
          show (1 + -(1 - 2 * d)) / 2 = d by ring, add_comm, hsym]
  have hfun : (fun x => F x + F (fun j => !x j)) = fun _ => 2 * sReal d := funext hpt
  rw [hfun, QStab.E_const, hcomp] at hsum
  have hEF : QStab.E F = sReal d := by linarith
  have hs : 0 < sReal d := s_real_pos hd0 (by linarith)
  unfold yGm
  exact (div_eq_one_iff_eq hs.ne').mpr hEF

private lemma z_gm_dictator_fin3 {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) (i : Fin 3) :
    zGm d (fun x : Fin 3 → Bool => QStab.sgn (x i)) = 1 := by
  rw [← y_gm_fDual]
  have hfD : fDual (fun x : Fin 3 → Bool => QStab.sgn (x i)) = fun x => QStab.sgn (x i) := by
    funext x
    unfold fDual
    dsimp only
    rw [sgn_not, neg_neg]
  rw [hfD]
  exact y_gm_dictator_fin3 hd0 hd1 i

/-! ## 5. Soundness of `dIntervalAt`, `evalGVertexOverS`, and `avgGOverS` -/

private lemma exists_nat_unit_step {N : ℕ} (hN : 0 < N) {u : ℝ} (hu0 : 0 ≤ u) (huN : u ≤ N) :
    ∃ k < N, (k : ℝ) ≤ u ∧ u ≤ (k : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by omega, by simpa using hu0, by simpa using huN⟩
    · rcases le_or_gt u (m : ℝ) with hle | hgt
      · obtain ⟨k, hk, hlo, hhi⟩ := ih hm hle
        exact ⟨k, by omega, hlo, hhi⟩
      · exact ⟨m, by omega, hgt.le, by simpa [Nat.cast_succ] using huN⟩

private lemma dIntervalAt_cover {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) :
    ∃ idx < 64, Bmem (dIntervalAt idx) d := by
  rcases le_or_gt d (16 / 3200) with hfine | hcoarse
  · obtain ⟨idx, hidx, hlo, hhi⟩ :=
      exists_nat_unit_step (by omega : 0 < 16)
        (by linarith : 0 ≤ 3200 * d)
        (by push_cast; linarith : 3200 * d ≤ (16 : ℕ))
    refine ⟨idx, by omega, ?_⟩
    unfold dIntervalAt
    have hblt : Nat.blt idx 16 = true := Nat.blt_eq.mpr hidx
    rw [hblt, bsel_true]
    have ha := Bmem_ofRat (Int.ofNat idx) 3200
    have hb := Bmem_ofRat (Int.ofNat (Nat.add idx 1)) 3200
    refine Bmem_hull ha hb ?_
    have h1 : ((Int.ofNat idx : ℤ) : ℝ) / (3200 : ℕ) ≤ d := by
      simp only [Int.ofNat_eq_natCast]; push_cast; linarith
    have h2 : d ≤ ((Int.ofNat (Nat.add idx 1) : ℤ) : ℝ) / (3200 : ℕ) := by
      simp only [Nat.add_eq, Int.ofNat_eq_natCast]; push_cast; linarith
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  · obtain ⟨j, hj, hlo, hhi⟩ :=
      exists_nat_unit_step (by omega : 0 < 48)
        (by linarith : 0 ≤ (3200 * d - 16) / 3)
        (by push_cast; linarith : (3200 * d - 16) / 3 ≤ (48 : ℕ))
    refine ⟨16 + j, by omega, ?_⟩
    unfold dIntervalAt
    have hblt : Nat.blt (16 + j) 16 = false := by
      cases hb : Nat.blt (16 + j) 16
      · rfl
      · have := Nat.blt_eq.mp hb; omega
    rw [hblt, bsel_false]
    have hsub : Nat.sub (16 + j) 16 = j := Nat.add_sub_cancel_left 16 j
    dsimp only
    rw [hsub]
    have ha := Bmem_ofRat (Int.ofNat (Nat.add 16 (Nat.mul 3 j))) 3200
    have hb := Bmem_ofRat (Int.ofNat (Nat.add 16 (Nat.mul 3 (Nat.add j 1)))) 3200
    refine Bmem_hull ha hb ?_
    have h1 : ((Int.ofNat (Nat.add 16 (Nat.mul 3 j)) : ℤ) : ℝ) / (3200 : ℕ) ≤ d := by
      simp only [Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast]; push_cast; linarith
    have h2 : d ≤ ((Int.ofNat (Nat.add 16 (Nat.mul 3 (Nat.add j 1))) : ℤ) : ℝ) / (3200 : ℕ) := by
      simp only [Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast]; push_cast; linarith
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩

private def hd3 (x y : Fin 8) : Nat := popcount3Bits (Nat.xor x.val y.val)

private def hdWeight (h : Nat) (d : ℝ) : ℝ :=
  if h = 0 then (1 - d) ^ 3
  else if h = 1 then d * (1 - d) ^ 2
  else if h = 2 then d ^ 2 * (1 - d)
  else if h = 3 then d ^ 3
  else 0

private lemma hd3_eq_sum :
    ∀ x y : Fin 8,
      hd3 x y = (if ptOf x.val 0 = ptOf y.val 0 then 0 else 1) +
                (if ptOf x.val 1 = ptOf y.val 1 then 0 else 1) +
                (if ptOf x.val 2 = ptOf y.val 2 then 0 else 1) := by decide

private lemma hd3_cases :
    ∀ x y : Fin 8, (x = y ∧ hd3 x y = 0) ∨ hd3 x y = 1 ∨ hd3 x y = 2 ∨ hd3 x y = 3 := by decide

private lemma kfac_one_sub_two_mul (d : ℝ) (a b : Bool) :
    QStab.kfac (1 - 2 * d) a b = if a = b then 1 - d else d := by
  unfold QStab.kfac; split_ifs <;> ring

private lemma prod_kfac_eq_hdWeight (x y : Fin 8) (d : ℝ) :
    ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i) = hdWeight (hd3 x y) d := by
  rw [Fin.prod_univ_three, hd3_eq_sum x y]
  simp only [kfac_one_sub_two_mul]
  by_cases h0 : ptOf x.val 0 = ptOf y.val 0 <;>
    by_cases h1 : ptOf x.val 1 = ptOf y.val 1 <;>
    by_cases h2 : ptOf x.val 2 = ptOf y.val 2 <;>
    { simp only [h0, h1, h2, ↓reduceIte]
      dsimp [hdWeight]
      ring }

private lemma countDiffLoop_eq_cards :
    ∀ m ∈ mono3List, ∀ x : Fin 8,
      countDiffLoop m (bitAt m x.val) x.val 8 (0, 0, 0) =
        ((Finset.univ.filter (fun y : Fin 8 => decide (bitAt m y.val ≠ bitAt m x.val ∧ hd3 x y =
          1))).card,
         (Finset.univ.filter (fun y : Fin 8 => decide (bitAt m y.val ≠ bitAt m x.val ∧ hd3 x y =
           2))).card,
         (Finset.univ.filter (fun y : Fin 8 => decide (bitAt m y.val ≠ bitAt m x.val ∧ hd3 x y =
           3))).card) := by
  decide

private lemma countDiffLoop_sum_le :
    ∀ m ∈ mono3List, ∀ x : Fin 8,
      let (c1, c2, c3) := countDiffLoop m (bitAt m x.val) x.val 8 (0, 0, 0)
      c1 + c2 + c3 ≤ 7 := by decide

private lemma diff_kernel_sum_eq {m : Nat} (hm : m ∈ mono3List) (x : Fin 8) (d : ℝ) :
    let (c1, c2, c3) := countDiffLoop m (bitAt m x.val) x.val 8 (0, 0, 0)
    (∑ y : Fin 8, if bitAt m y.val ≠ bitAt m x.val then
        ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i) else 0) =
      d * ((c1 : ℝ) * (1 - d) ^ 2 + ((c2 : ℝ) * (d * (1 - d)) + (c3 : ℝ) * d ^ 2)) := by
  have hcards := countDiffLoop_eq_cards m hm x
  dsimp only
  rw [hcards]
  dsimp only
  have hterm : ∀ y : Fin 8,
      (if bitAt m y.val ≠ bitAt m x.val then
        ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i) else 0) =
      (if decide (bitAt m y.val ≠ bitAt m x.val ∧ hd3 x y = 1) = true then d * (1 - d) ^ 2 else 0) +
      (if decide (bitAt m y.val ≠ bitAt m x.val ∧ hd3 x y = 2) = true then d ^ 2 * (1 - d) else 0) +
      (if decide (bitAt m y.val ≠ bitAt m x.val ∧ hd3 x y = 3) = true then d ^ 3 else 0) := by
    intro y
    rw [prod_kfac_eq_hdWeight]
    rcases hd3_cases x y with ⟨rfl, h0⟩ | h1 | h2 | h3
    · simp [h0]
    · by_cases hb : bitAt m y.val ≠ bitAt m x.val <;> simp [hb, h1, hdWeight]
    · by_cases hb : bitAt m y.val ≠ bitAt m x.val <;> simp [hb, h2, hdWeight]
    · by_cases hb : bitAt m y.val ≠ bitAt m x.val <;> simp [hb, h3, hdWeight]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  ring

private lemma vertex_prob_diff {m : Nat} (hm : m ∈ mono3List) (x : Fin 8) (d : ℝ) :
    let bx := bitAt m x.val
    let (c1, c2, c3) := countDiffLoop m bx x.val 8 (0, 0, 0)
    let qR := (c1 : ℝ) * (1 - d) ^ 2 + ((c2 : ℝ) * (d * (1 - d)) + (c3 : ℝ) * d ^ 2)
    let px := (1 + QStab.T (1 - 2 * d) (maskFun m) (ptOf x.val)) / 2
    (bx = 1 → px = 1 - d * qR) ∧ (bx = 0 → px = d * qR) := by
  dsimp only
  have hksum : ∑ y : Fin 8, ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i) = 1
    := by
    rw [← sum_cube3_fin8 (fun z => ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (z i))]
    exact QStab.kernel_sum_one (1 - 2 * d) (ptOf x.val)
  have hT : QStab.T (1 - 2 * d) (maskFun m) (ptOf x.val) =
      ∑ y : Fin 8, (∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i)) *
        QStab.sgn (bitAt m y.val == 1) := by
    unfold QStab.T maskFun
    rw [sum_cube3_fin8]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [code3_ptOf y]
  have hdsum := diff_kernel_sum_eq hm x d
  dsimp only at hdsum
  constructor
  · intro hbx1
    have h1 : 1 - (1 + QStab.T (1 - 2 * d) (maskFun m) (ptOf x.val)) / 2 =
        ∑ y : Fin 8, if bitAt m y.val ≠ bitAt m x.val then
          ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i) else 0 := by
      rw [hT]
      have hlhs : 1 - (1 + ∑ y : Fin 8, (∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf
        y.val i)) *
            QStab.sgn (bitAt m y.val == 1)) / 2 =
          ((∑ y : Fin 8, ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i)) -
           (∑ y : Fin 8, (∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i)) *
             QStab.sgn (bitAt m y.val == 1))) / 2 := by
        rw [hksum]; ring
      rw [hlhs, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hbx1]
      rcases mono3List_bitAt_dichotomy m hm y with hy0 | hy1
      · rw [hy0]; simp [QStab.sgn]
      · rw [hy1]; simp [QStab.sgn]
    linarith [h1, hdsum]
  · intro hbx0
    have h0 : (1 + QStab.T (1 - 2 * d) (maskFun m) (ptOf x.val)) / 2 =
        ∑ y : Fin 8, if bitAt m y.val ≠ bitAt m x.val then
          ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i) else 0 := by
      rw [hT]
      have hlhs : (1 + ∑ y : Fin 8, (∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val
        i)) *
            QStab.sgn (bitAt m y.val == 1)) / 2 =
          ((∑ y : Fin 8, ∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i)) +
           (∑ y : Fin 8, (∏ i : Fin 3, QStab.kfac (1 - 2 * d) (ptOf x.val i) (ptOf y.val i)) *
             QStab.sgn (bitAt m y.val == 1))) / 2 := by
        rw [hksum]
      rw [hlhs, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hbx0]
      rcases mono3List_bitAt_dichotomy m hm y with hy0 | hy1
      · rw [hy0]; simp [QStab.sgn]
      · rw [hy1]; simp [QStab.sgn]
    linarith [h0, hdsum]

private lemma s_real_eq_sqrt_mul_sDen {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) :
    sReal d = Real.sqrt d * (2 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d)))) := by
  unfold sReal bKern
  have h1md : 0 ≤ 1 - d := by linarith
  have hden : 0 < 1 + Real.sqrt (1 - d) := by positivity
  have hsq1 : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md
  have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  field_simp [hden.ne']
  calc (Real.sqrt d + Real.sqrt (1 - d) - 1) * (1 + Real.sqrt (1 - d))
      = Real.sqrt d * (1 + Real.sqrt (1 - d)) + Real.sqrt (1 - d) ^ 2 - 1 := by ring
    _ = Real.sqrt d * (1 + Real.sqrt (1 - d)) + (1 - d) - 1 := by rw [hsq1]
    _ = Real.sqrt d * (1 + Real.sqrt (1 - d)) - Real.sqrt d ^ 2 := by rw [hsqd]; ring
    _ = Real.sqrt d * (1 + Real.sqrt (1 - d) - Real.sqrt d) := by ring

private lemma Bmem_fourL : Bmem YuHalf.Cert.KernelEval.fourL (4 * cLReal) :=
  Bmem_mul Bmem_four Bmem_cL

private lemma Bmem_evalGVertexOverS {m : Nat} (hm : m ∈ mono3List) (x : Fin 8)
    {dIv : B} {d : ℝ} (hd : Bmem dIv d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) :
    Bmem (evalGVertexOverS m x.val dIv)
      (GKern ((1 + QStab.T (1 - 2 * d) (maskFun m) (ptOf x.val)) / 2) / sReal d) := by
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  set sDenR : ℝ := 2 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d)))
  have hs_eq : sReal d = Real.sqrt d * sDenR := s_real_eq_sqrt_mul_sDen hd0 hd1
  have hc_sum_raw := countDiffLoop_sum_le m hm x
  dsimp only at hc_sum_raw
  have hvp := vertex_prob_diff hm x d
  dsimp only at hvp
  rcases h123 : countDiffLoop m (bitAt m x.val) x.val 8 (0, 0, 0) with ⟨c1, c2, c3⟩
  rw [h123] at hc_sum_raw hvp
  dsimp only at hc_sum_raw hvp
  set qR : ℝ := (c1 : ℝ) * (1 - d) ^ 2 + ((c2 : ℝ) * (d * (1 - d)) + (c3 : ℝ) * d ^ 2)
  have h1md0 : 0 ≤ 1 - d := by linarith
  have hqR_nn : 0 ≤ qR := by dsimp [qR]; positivity
  have hqR_le : qR ≤ 7 := by
    have hc123R : (c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ) ≤ 7 := by exact_mod_cast hc_sum_raw
    have h1 : (1 - d) ^ 2 ≤ 1 := by nlinarith
    have h2 : d * (1 - d) ≤ 1 := by nlinarith
    have h3 : d ^ 2 ≤ 1 := by nlinarith
    have hc1_nn : (0 : ℝ) ≤ c1 := Nat.cast_nonneg c1
    have hc2_nn : (0 : ℝ) ≤ c2 := Nat.cast_nonneg c2
    have hc3_nn : (0 : ℝ) ≤ c3 := Nat.cast_nonneg c3
    dsimp [qR]; nlinarith
  have hdq_le : d * qR ≤ (3 / 4) ^ 2 := by nlinarith
  have hom : Bmem (B.sub B.one dIv) (1 - d) := Bmem_sub Bmem_one hd
  have hbc1 : Bmem (B.ofInt (Int.ofNat c1)) (c1 : ℝ) := by
    simpa using Bmem_ofInt (Int.ofNat c1)
  have hbc2 : Bmem (B.ofInt (Int.ofNat c2)) (c2 : ℝ) := by
    simpa using Bmem_ofInt (Int.ofNat c2)
  have hbc3 : Bmem (B.ofInt (Int.ofNat c3)) (c3 : ℝ) := by
    simpa using Bmem_ofInt (Int.ofNat c3)
  have hqB : Bmem (B.add (B.mul (B.ofInt (Int.ofNat c1)) (B.sq (B.sub B.one dIv)))
      (B.add (B.mul (B.ofInt (Int.ofNat c2)) (B.mul dIv (B.sub B.one dIv)))
             (B.mul (B.ofInt (Int.ofNat c3)) (B.sq dIv)))) qR :=
    Bmem_add (Bmem_mul hbc1 (Bmem_sq hom))
      (Bmem_add (Bmem_mul hbc2 (Bmem_mul hd hom)) (Bmem_mul hbc3 (Bmem_sq hd)))
  have hsdB : Bmem (B.sqrtNonneg dIv) (Real.sqrt d) := Bmem_sqrtNonneg hd
  have hsDenB : Bmem (B.mul B.two (B.sub B.one
      (B.div (B.sqrtNonneg dIv) (B.add B.one (B.sqrt (B.sub B.one dIv)))))) sDenR :=
    Bmem_mul Bmem_two (Bmem_sub Bmem_one (Bmem_div hsdB (Bmem_add Bmem_one (Bmem_sqrt hom))))
  unfold evalGVertexOverS
  dsimp only
  rw [h123]
  dsimp only
  rcases mono3List_bitAt_dichotomy m hm x with hbx0 | hbx1
  · have hbeq : Nat.beq (bitAt m x.val) 1 = false := by rw [hbx0]; rfl
    rw [hbeq, bsel_false, hvp.2 hbx0]
    set t : ℝ := Real.sqrt (d * qR)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = d * qR := Real.sq_sqrt (mul_nonneg hd0.le hqR_nn)
    have ht1 : t ≤ 3 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact Real.sqrt_le_sqrt hdq_le
    have htB : Bmem (B.sqrtNonneg (B.mul dIv _)) t := Bmem_sqrtNonneg (Bmem_mul hd hqB)
    have hpsiB := Bmem_psiVal htB ht0 ht1
    have hval_eq : GKern (d * qR) / sReal d =
        ((Real.sqrt d * qR) * (4 * cLReal - t * psiKern t)) / sDenR := by
      rw [← ht2, G_kern_corner_zero ht0 ht1, hs_eq]
      have hnum : 4 * cLReal * t ^ 2 - t ^ 3 * psiKern t =
          Real.sqrt d * ((Real.sqrt d * qR) * (4 * cLReal - t * psiKern t)) := by
        calc 4 * cLReal * t ^ 2 - t ^ 3 * psiKern t
            = t ^ 2 * (4 * cLReal - t * psiKern t) := by ring
          _ = (d * qR) * (4 * cLReal - t * psiKern t) := by rw [ht2]
          _ = ((Real.sqrt d * Real.sqrt d) * qR) * (4 * cLReal - t * psiKern t) := by
              rw [Real.mul_self_sqrt hd0.le]
          _ = Real.sqrt d * ((Real.sqrt d * qR) * (4 * cLReal - t * psiKern t)) := by ring
      rw [hnum, mul_div_mul_left _ _ hsd_pos.ne']
    rw [hval_eq]
    exact Bmem_div (Bmem_mul (Bmem_mul hsdB hqB) (Bmem_sub Bmem_fourL (Bmem_mul htB hpsiB))) hsDenB
  · have hbeq : Nat.beq (bitAt m x.val) 1 = true := by rw [hbx1]; rfl
    rw [hbeq, bsel_true, hvp.1 hbx1]
    rcases Nat.eq_zero_or_pos c1 with rfl | hc1_pos
    · have hblt : Nat.blt 0 0 = false := rfl
      rw [hblt, bsel_false]
      set q2R : ℝ := (c2 : ℝ) * (1 - d) + (c3 : ℝ) * d
      have hq2_nn : 0 ≤ q2R := by dsimp [q2R]; positivity
      have hqR_eq : qR = d * q2R := by dsimp [qR, q2R]; simp; ring
      set sqQ2R : ℝ := Real.sqrt q2R
      set t : ℝ := d * sqQ2R
      have ht0 : 0 ≤ t := by dsimp [t, sqQ2R]; positivity
      have ht2 : t ^ 2 = d * qR := by
        dsimp [t, sqQ2R]
        rw [mul_pow, Real.sq_sqrt hq2_nn, hqR_eq]
        ring
      have ht1 : t ≤ 3 / 4 := by
        have : t ^ 2 ≤ (3 / 4) ^ 2 := by rw [ht2]; exact hdq_le
        nlinarith
      have hq2B : Bmem (B.add (B.mul (B.ofInt (Int.ofNat c2)) (B.sub B.one dIv))
          (B.mul (B.ofInt (Int.ofNat c3)) dIv)) q2R :=
        Bmem_add (Bmem_mul hbc2 hom) (Bmem_mul hbc3 hd)
      have hsqQ2B : Bmem (B.sqrtNonneg _) sqQ2R := Bmem_sqrtNonneg hq2B
      have htB : Bmem (B.mul dIv _) t := Bmem_mul hd hsqQ2B
      have hgtB := Bmem_gtildeVal htB ht0 ht1
      have hval_eq : GKern (1 - d * qR) / sReal d =
          ((Real.sqrt d * sqQ2R) * gtildeKern t) / sDenR := by
        rw [← ht2, G_kern_corner_one ht0 ht1, hs_eq]
        have hnum : t * gtildeKern t =
            Real.sqrt d * ((Real.sqrt d * sqQ2R) * gtildeKern t) := by
          calc t * gtildeKern t
              = (d * sqQ2R) * gtildeKern t := rfl
            _ = ((Real.sqrt d * Real.sqrt d) * sqQ2R) * gtildeKern t := by
                rw [Real.mul_self_sqrt hd0.le]
            _ = Real.sqrt d * ((Real.sqrt d * sqQ2R) * gtildeKern t) := by ring
        rw [hnum, mul_div_mul_left _ _ hsd_pos.ne']
      rw [hval_eq]
      exact Bmem_div (Bmem_mul (Bmem_mul hsdB hsqQ2B) hgtB) hsDenB
    · have hblt : Nat.blt 0 c1 = true := Nat.blt_eq.mpr hc1_pos
      rw [hblt, bsel_true]
      set sqQR : ℝ := Real.sqrt qR
      set t : ℝ := Real.sqrt d * sqQR
      have ht0 : 0 ≤ t := by dsimp [t, sqQR]; positivity
      have ht2 : t ^ 2 = d * qR := by
        dsimp [t, sqQR]
        rw [mul_pow, Real.sq_sqrt hd0.le, Real.sq_sqrt hqR_nn]
      have ht1 : t ≤ 3 / 4 := by
        have : t ^ 2 ≤ (3 / 4) ^ 2 := by rw [ht2]; exact hdq_le
        nlinarith
      have hsqQB : Bmem (B.sqrt _) sqQR := Bmem_sqrt hqB
      have htB : Bmem (B.mul (B.sqrtNonneg dIv) _) t := Bmem_mul hsdB hsqQB
      have hgtB := Bmem_gtildeVal htB ht0 ht1
      have hval_eq : GKern (1 - d * qR) / sReal d = (sqQR * gtildeKern t) / sDenR := by
        rw [← ht2, G_kern_corner_one ht0 ht1, hs_eq]
        dsimp [t]
        rw [mul_assoc, mul_div_mul_left _ _ hsd_pos.ne']
      rw [hval_eq]
      exact Bmem_div (Bmem_mul hsqQB hgtB) hsDenB

private lemma Bmem_sumVerticesLoop (m : Nat) (dIv : B) (v : Nat → ℝ) :
    ∀ n ≤ 8, (∀ x < n, Bmem (evalGVertexOverS m x dIv) (v x)) →
      ∀ (accB : B) (accR : ℝ), Bmem accB accR →
        Bmem (sumVerticesLoop m dIv n accB) (accR + ∑ x ∈ Finset.range n, v x) := by
  intro n
  induction n with
  | zero =>
    intro _ _ accB accR hacc
    unfold sumVerticesLoop
    simpa using hacc
  | succ k ih =>
    intro hk hv accB accR hacc
    unfold sumVerticesLoop
    have hnext : Bmem (B.add accB (evalGVertexOverS m k dIv)) (accR + v k) :=
      Bmem_add hacc (hv k (by omega))
    have hih := ih (by omega) (fun x hx => hv x (by omega)) _ _ hnext
    have heq_sum : accR + ∑ x ∈ Finset.range (k + 1), v x =
        accR + v k + ∑ x ∈ Finset.range k, v x := by
      rw [Finset.sum_range_succ]; ring
    rwa [heq_sum]

private lemma Bmem_avgGOverS {m : Nat} (hm : m ∈ mono3List)
    {dIv : B} {d : ℝ} (hd : Bmem dIv d) (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) :
    Bmem (avgGOverS m dIv) (yGm d (maskFun m)) := by
  let v (x : Nat) : ℝ :=
    GKern ((1 + QStab.T (1 - 2 * d) (maskFun m) (ptOf x)) / 2) / sReal d
  have hsumB : Bmem (sumVerticesLoop m dIv 8 B.zero) (0 + ∑ x ∈ Finset.range 8, v x) :=
    Bmem_sumVerticesLoop m dIv v 8 le_rfl
      (fun x hx => Bmem_evalGVertexOverS hm ⟨x, hx⟩ hd hd0 hd1) B.zero 0 Bmem_zero
  rw [zero_add] at hsumB
  have hy_eq : yGm d (maskFun m) = (∑ x ∈ Finset.range 8, v x) / 8 := by
    unfold yGm QStab.E
    rw [sum_cube3]
    simp only [Fintype.card_fin, v, ← Finset.sum_div]
    ring
  rw [hy_eq]
  exact Bmem_div hsumB Bmem_eight

/-! ## 6. Base Case on `Fin 3 → Bool` and Reduction From Arbitrary `ι → Bool` -/

private lemma base_case_fin3 {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f3 : (Fin 3 → Bool) → ℝ} (hf3 : QStab.IsBoolean f3) (hmono3 : Monotone f3) :
    SIso ((1 + QStab.E f3) / 2) ≤ Real.sqrt (yGm d f3 * zGm d f3) ∧
    (Real.sqrt (yGm d f3 * zGm d f3) = SIso ((1 + QStab.E f3) / 2) →
      QStab.Sec9.IsConst f3 ∨ QStab.IsDictator f3) := by
  obtain ⟨mask, hmem, rfl⟩ := exists_mask_of_fin3_mono hf3 hmono3
  rcases checkMono3List_sound mono3List 0 0 0 checkMono3List_mono3List mask hmem with
    (h0 | h8) | hdict | hstrict
  · have hconst_fn : maskFun mask = fun _ => -1 := by
      funext x; unfold maskFun
      rw [mono3List_popcount_zero mask hmem h0 x]; rfl
    rw [hconst_fn, QStab.E_const, show (1 + (-1 : ℝ)) / 2 = 0 by ring, S_iso_zero]
    exact ⟨Real.sqrt_nonneg _, fun _ => Or.inl (fun _ _ => rfl)⟩
  · have hconst_fn : maskFun mask = fun _ => 1 := by
      funext x; unfold maskFun
      rw [mono3List_popcount_eight mask hmem h8 x]; rfl
    rw [hconst_fn, QStab.E_const, show (1 + (1 : ℝ)) / 2 = 1 by ring, S_iso_one]
    exact ⟨Real.sqrt_nonneg _, fun _ => Or.inl (fun _ _ => rfl)⟩
  · obtain ⟨i, hi⟩ := mono3List_dict mask hmem hdict
    have hdict_fn : maskFun mask = fun x => QStab.sgn (x i) := by
      funext x; unfold maskFun; rw [hi x]
    rw [hdict_fn, QStab.E_sgn, show (1 + (0 : ℝ)) / 2 = 1 / 2 by ring, S_iso_half,
      y_gm_dictator_fin3 hd0 hd1 i, z_gm_dictator_fin3 hd0 hd1 i]
    exact ⟨by norm_num, fun _ => Or.inr ⟨i, Or.inl (fun _ => rfl)⟩⟩
  · obtain ⟨idx, hidx, hdB⟩ := dIntervalAt_cover hd0 hd1
    have hleB := checkStrictMaskLoop_sound mask (dualMask3 mask)
      (SValPt (B.ofRat (Int.ofNat (popcount8 mask)) 8)) 64 hstrict idx hidx
    have hyB : Bmem (avgGOverS mask (dIntervalAt idx)) (yGm d (maskFun mask)) :=
      Bmem_avgGOverS hmem hdB hd0 hd1
    have hzB : Bmem (avgGOverS (dualMask3 mask) (dIntervalAt idx)) (zGm d (maskFun mask)) := by
      rw [← y_gm_fDual, ← maskFun_dual_eq hmem]
      exact Bmem_avgGOverS (mono3List_dual_mem mask hmem) hdB hd0 hd1
    set c : ℝ := (1 + QStab.E (maskFun mask)) / 2
    have hc_eq : c = (popcount8 mask : ℝ) / 8 := half_one_add_E_maskFun hmem
    have hk_le : popcount8 mask ≤ 8 := mono3List_popcount_le mask hmem
    have hc0 : 0 ≤ c := by rw [hc_eq]; positivity
    have hc1 : c ≤ 1 := by
      rw [hc_eq]
      have : (popcount8 mask : ℝ) ≤ 8 := by exact_mod_cast hk_le
      linarith
    have hcRatB : Bmem (B.ofRat (Int.ofNat (popcount8 mask)) 8) c := by
      rw [hc_eq]
      simpa using Bmem_ofRat (Int.ofNat (popcount8 mask)) 8
    have hscB : Bmem (SValPt (B.ofRat (Int.ofNat (popcount8 mask)) 8)) (SIso c) :=
      Bmem_SValPt hcRatB hc0 hc1
    have hgapB := Bmem_sub (Bmem_sqrt (Bmem_mul hyB hzB)) hscB
    have hmarginB : Bmem minStrictMargin ((2221670 : ℝ) / 100000000) := by
      simpa [minStrictMargin] using Bmem_ofRat 2221670 100000000
    have hgap_ge := B.le_sound hleB hmarginB hgapB
    have hlt : SIso c < Real.sqrt (yGm d (maskFun mask) * zGm d (maskFun mask)) := by linarith
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne'⟩

private lemma pullback_const_or_dict {ι α : Type*} (emb_ι : α ↪ ι) (emb3 : α ↪ Fin 3)
    (f : (ι → Bool) → ℝ) (f_α : (α → Bool) → ℝ) (f3 : (Fin 3 → Bool) → ℝ)
    (hf_eq : ∀ x : ι → Bool, f x = f_α (fun a => x (emb_ι a)))
    (hf3_eq : ∀ z : Fin 3 → Bool, f3 z = f_α (fun a => z (emb3 a)))
    (h3 : QStab.Sec9.IsConst f3 ∨ QStab.IsDictator f3) :
    QStab.Sec9.IsConst f ∨ QStab.IsDictator f := by
  classical
  obtain ⟨lift3, hlift3⟩ : ∃ g : (α → Bool) → (Fin 3 → Bool),
      g = fun y k => if h : ∃ a : α, emb3 a = k then y (Classical.choose h) else false := ⟨_, rfl⟩
  have hproj_lift3 : ∀ (y : α → Bool) (a : α), lift3 y (emb3 a) = y a := by
    intro y a
    have hex : ∃ a' : α, emb3 a' = emb3 a := ⟨a, rfl⟩
    rw [hlift3]
    dsimp only
    rw [dite_eq_left hex, emb3.injective (Classical.choose_spec hex)]
  have hf_via_f3 : ∀ x : ι → Bool, f x = f3 (lift3 (fun a => x (emb_ι a))) := by
    intro x
    rw [hf_eq x, hf3_eq]
    congr 1; funext a; exact (hproj_lift3 (fun a' => x (emb_ι a')) a).symm
  rcases h3 with hc3 | ⟨k, hk | hk⟩
  · exact Or.inl fun x y => by rw [hf_via_f3 x, hf_via_f3 y]; exact hc3 _ _
  · have hk_range : ∃ a : α, emb3 a = k := by
      by_contra hno
      have hz : (fun a => (Function.update (fun _ : Fin 3 => false) k true) (emb3 a)) =
          (fun a => (fun _ : Fin 3 => false) (emb3 a)) := by
        funext a
        exact Function.update_of_ne (fun h => hno ⟨a, h⟩) true (fun _ : Fin 3 => false)
      have heq_f3 : f3 (Function.update (fun _ : Fin 3 => false) k true) = f3 (fun _ => false) := by
        rw [hf3_eq, hf3_eq, hz]
      rw [hk, hk] at heq_f3
      norm_num [QStab.sgn] at heq_f3
    obtain ⟨a, rfl⟩ := hk_range
    refine Or.inr ⟨emb_ι a, Or.inl fun x => ?_⟩
    rw [hf_via_f3 x, hk, hproj_lift3]
  · have hk_range : ∃ a : α, emb3 a = k := by
      by_contra hno
      have hz : (fun a => (Function.update (fun _ : Fin 3 => false) k true) (emb3 a)) =
          (fun a => (fun _ : Fin 3 => false) (emb3 a)) := by
        funext a
        exact Function.update_of_ne (fun h => hno ⟨a, h⟩) true (fun _ : Fin 3 => false)
      have heq_f3 : f3 (Function.update (fun _ : Fin 3 => false) k true) = f3 (fun _ => false) := by
        rw [hf3_eq, hf3_eq, hz]
      rw [hk, hk] at heq_f3
      norm_num [QStab.sgn] at heq_f3
    obtain ⟨a, rfl⟩ := hk_range
    refine Or.inr ⟨emb_ι a, Or.inr fun x => ?_⟩
    rw [hf_via_f3 x, hk, hproj_lift3]

/-- **Proposition 4.22(3) (`base_case_le_three`):**
For every finite hypercube `ι → Bool`, `d ∈ (0, 1/20]`,
and
monotone Boolean `f : (ι → Bool) → ℝ` depending on at most 3 active coordinates:
* `S_iso ((1 + E f) / 2) ≤ √(y_gm d f * z_gm d f)`;
* if equality holds, then `f` is constant (`QStab.Sec9.IsConst f`) or a dictator (`QStab.IsDictator
f`). -/
theorem base_case_le_three {ι : Type u} [Fintype ι] [DecidableEq ι]
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20)
    {f : (ι → Bool) → ℝ} (hf : QStab.IsBoolean f) (hmono : Monotone f)
    (hcard : (QStab.Sec9.activeSet f).card ≤ 3) :
    SIso ((1 + QStab.E f) / 2) ≤ Real.sqrt (yGm d f * zGm d f) ∧
    (Real.sqrt (yGm d f * zGm d f) = SIso ((1 + QStab.E f) / 2) →
      QStab.Sec9.IsConst f ∨ QStab.IsDictator f) := by
  classical
  have hcard_α : Fintype.card {i : ι // i ∈ QStab.Sec9.activeSet f} ≤ Fintype.card (Fin 3) := by
    simpa [Fintype.card_coe] using hcard
  obtain ⟨emb3⟩ := Function.Embedding.nonempty_of_card_le hcard_α
  let emb_ι : {i : ι // i ∈ QStab.Sec9.activeSet f} ↪ ι := Function.Embedding.subtype _
  obtain ⟨f_α, hf_α_def⟩ : ∃ g : ({i : ι // i ∈ QStab.Sec9.activeSet f} → Bool) → ℝ,
      g = fun y => f (fun i => if h : i ∈ QStab.Sec9.activeSet f then y ⟨i, h⟩ else false) :=
    ⟨_, rfl⟩
  have hf_eq : f = fun x : ι → Bool => f_α (fun a => x (emb_ι a)) := by
    funext x
    rw [hf_α_def]
    dsimp only
    apply eq_of_eq_on_activeSet
    intro i hi
    rw [dite_eq_left hi]
    rfl
  obtain ⟨f3, hf3_def⟩ : ∃ g : (Fin 3 → Bool) → ℝ, g = fun z => f_α (fun a => z (emb3 a)) :=
    ⟨_, rfl⟩
  have hf3 : QStab.IsBoolean f3 := by
    intro z
    rw [hf3_def, hf_α_def]
    exact hf _
  have hmono3 : Monotone f3 := by
    intro z1 z2 hz
    rw [hf3_def, hf_α_def]
    apply hmono
    intro i
    dsimp only
    split_ifs with hi
    · exact hz (emb3 ⟨i, hi⟩)
    · exact le_rfl
  have hEf : QStab.E f = QStab.E f3 := by
    rw [hf_eq, hf3_def, E_comp_proj emb_ι f_α, E_comp_proj emb3 f_α]
  have hyf : yGm d f = yGm d f3 := by
    rw [hf_eq, hf3_def, y_gm_comp_proj emb_ι d f_α, y_gm_comp_proj emb3 d f_α]
  have hzf : zGm d f = zGm d f3 := by
    rw [hf_eq, hf3_def, z_gm_comp_proj emb_ι d f_α, z_gm_comp_proj emb3 d f_α]
  obtain ⟨hle3, heq3⟩ := base_case_fin3 hd0 hd1 hf3 hmono3
  rw [hEf, hyf, hzf]
  exact ⟨hle3, fun heq =>
    pullback_const_or_dict emb_ι emb3 f f_α f3 (congr_fun hf_eq) (congr_fun hf3_def) (heq3 heq)⟩

end YuHalf.Induction
