/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesBase

/-!
# Bridges

Kepler.Nli.Engines.LpCompact.Bridges — End-to-End DAG Fold & Tree Soundness for `LpCompact`.

Re-exports `Kepler.Nli.Engines.LpCompact.BridgesBase` (Analytic Bridges 1–4 + Compositional
`FoldI evalLpFunI` block folds) and proves vocabulary, compositional fold, and end-to-end
tree soundness for all 4 DAG builders (`cleanDeriv_pos_of_tree`, `dirtyDeriv_pos_of_tree`,
`eulerTaum_pos_of_tree`, `cosElim_pos_of_tree`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain arctan_shift_lo
  euler_deltaX_eq dX4_S_eq deltaXY sumX)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Filter
open scoped Topology


/-! ## 6. Vocab + Fold + End-to-End Tree Soundness for ALL 4 DAG Builders -/

theorem vocab_list {l1 l2 : List (OxI.NNode 6)}
    (h1 : ∀ nd ∈ l1, nd.op ≤ 7 ∨ nd.op = 11) (h2 : ∀ nd ∈ l2, nd.op ≤ 7 ∨ nd.op = 11) :
    ∀ nd ∈ l1 ++ l2, nd.op ≤ 7 ∨ nd.op = 11 := fun nd h => by
  rcases List.mem_append.mp h with h | h; exact h1 nd h; exact h2 nd h

theorem vocab_lpPrelude : ∀ nd ∈ lpPreludeNodes, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [lpPreludeNodes, mk2, mkc, mk7, List.mem_cons, List.not_mem_nil, or_false]
    at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_lpDelta (s0 s1 s2 s3 : OxI.QR) (base : Nat) :
    ∀ nd ∈ lpDeltaBlock s0 s1 s2 s3 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [lpDeltaBlock, mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_lpDih (k tag base : Nat) :
    ∀ nd ∈ lpDihBlock k tag base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold lpDihBlock
  generalize cycPerm k = tup
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  dsimp only
  intro nd h
  split at h
  · rcases List.mem_append.mp h with h | h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
  · split at h
    · rcases List.mem_append.mp h with h | h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases List.mem_append.mp h with h | h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_xrr (a b c base : Nat) : ∀ nd ∈ xrrBlock a b c base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [xrrBlock, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_rho (yi base : Nat) : ∀ nd ∈ rhoBlock yi base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [rhoBlock, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp

theorem vocab_ups (a b c base : Nat) : ∀ nd ∈ upsBlock a b c base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [upsBlock, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_d4 (x1 x2 x3 x4 x5 x6 s base : Nat) :
    ∀ nd ∈ d4Block x1 x2 x3 x4 x5 x6 s base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; simp only [d4Block, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem vocab_appendAffine (cy : Fin 6 → OxI.QR) :
    ∀ (m k accIdx base : Nat), 6 - k = m →
      ∀ nd ∈ appendAffineTerms cy k accIdx base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro m
  induction m with
  | zero => intro k accIdx base hk; unfold appendAffineTerms; rw [hk]; simp [appendAffineAux]
  | succ m ih =>
    intro k accIdx base hk
    have hk1 : 6 - (k + 1) = m := by omega
    have hdef : ∀ k' a' b', appendAffineAux cy (6 - k') k' a' b' = appendAffineTerms cy k' a' b' :=
      fun _ _ _ => rfl
    unfold appendAffineTerms; rw [hk]; dsimp only [appendAffineAux]; simp only [(by omega : k < 6),
      ↓reduceDIte]
    simp only [← hk1, hdef]
    split
    · exact ih (k + 1) accIdx base (by omega)
    · apply vocab_list
      · intro nd h; simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> simp
      · exact ih (k + 1) (base + 2) (base + 3) (by omega)

/-! ### DAG 1: `mkCleanDerivNodes` (`num1` clean-slot derivative) -/

/-- Exact clean-slot `num1` target matching `mkCleanDerivNodes slot negate aDih`. -/
noncomputable def cleanDerivTarget (slot : Fin 3) (negate : Bool) (a : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let raw := match slot.val with
    | 0 => num1 (rho (x 0) + a) (rho (x 1)) (rho (x 2)) (xrr (x 1) (x 2) (x 3)) (xrr (x 0) (x 2) (x
      4)) (xrr (x 0) (x 1) (x 5))
    | 1 => num1 (rho (x 1)) (rho (x 2)) (rho (x 0) + a) (xrr (x 0) (x 2) (x 4)) (xrr (x 0) (x 1) (x
      5)) (xrr (x 1) (x 2) (x 3))
    | _ => num1 (rho (x 2)) (rho (x 0) + a) (rho (x 1)) (xrr (x 0) (x 1) (x 5)) (xrr (x 1) (x 2) (x
      3)) (xrr (x 0) (x 2) (x 4))
  if negate then -raw else raw

private theorem fold_xrrBlock (a b c : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv
  acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (xrrBlock a.val b.val c.val acc.length) acc =
        some ((fun x => (x c * x c - (x a - x b) * (x a - x b)) * 4 * (x a * x b)⁻¹) :: more ++ acc)
          ∧
      more.length = 6 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ acc) j.val = some (fun x => x j) := fun m j => by
    rw [idxGetG_append m acc j.val (by omega)]; exact hinv.hy j
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => x a - x b
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n0 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => x c * x c - n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => n2 x * 4
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => x a * x b
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => (n4 x)⁻¹
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n3 x * n5 x
  have s0 : evalLpFunI acc (mk2 3 a.val b.val) = some n0 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hy a, hinv.hy b]
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 4 base base) = some n1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc]
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 3 (6 + c.val) (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n1, n0] acc (6 + c.val) (by omega), hinv.hx c,
        show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 _ acc]
  have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (base + 2) 16) = some n3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_head_lp n2 _ acc,
        idxGetG_append _ acc 16 (by omega), hinv.hc4]
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 a.val b.val) = some n4 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [get_y _ a, get_y _ b]
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 4) 0) = some n5 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_lp n4 _
      acc]
  have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base + 3) (base + 5)) = some n6 :=
    by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4] _
      acc n3,
        show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5
          _ acc]
  refine ⟨[n5, n4, n3, n2, n1, n0], ?_, rfl⟩
  unfold xrrBlock
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
    (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 rfl))))))

theorem fold_rhoBlock_pre (i : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (rhoBlock i.val acc.length) acc = some ((fun x => rho (x i)) :: more ++ acc)
        ∧
      more.length = 2 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => x i - 2
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * ((25 / 13 : ℝ) * const1)
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => 1 + n1 x
  have hn2 : n2 = (fun x => rho (x i)) := funext fun x => by dsimp only [n2, n1, n0]; rw [rho_eq];
    ring
  have s0 : evalLpFunI acc (mk2 3 i.val 14) = some n0 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hy i, hinv.hc2]
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 4 base 22) = some n1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc,
        idxGetG_append [n0] acc 22 (by omega), hinv.hRhoSlope]
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 2 13 (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n1, n0] acc 13 (by omega), hinv.hc1,
        show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc]
  refine ⟨[n1, n0], ?_, rfl⟩
  rw [← hn2]; unfold rhoBlock; exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl))

theorem fold_mkCleanDerivNodes (slot : Fin 3) (negate : Bool) (aDih : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkCleanDerivNodes slot negate aDih) [] = some (ff :: fs) ∧
      (∀ x, (∀ i : Fin 6, 0 < x i) → ff x = cleanDerivTarget slot negate (qrToQ aDih : ℝ) x) := by
  have hxrr_eq : ∀ a b c : ℝ, 0 < a → 0 < b →
      (c * c - (a - b) * (a - b)) * 4 * (a * b)⁻¹ = xrr a b c := by
    intro a b c ha hb; unfold xrr
    have hab : a * b ≠ 0 := mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)
    have h2ab : 2 * a * b ≠ 0 := by positivity
    apply mul_right_cancel₀ h2ab
    have hL : (c * c - (a - b) * (a - b)) * 4 * (a * b)⁻¹ * (2 * a * b) =
        8 * (c * c - (a - b) * (a - b)) := by
      have h1 : (a * b)⁻¹ * (a * b) = 1 := inv_mul_cancel₀ hab
      linear_combination (8 * (c * c - (a - b) * (a - b))) * h1
    have hR : 8 * (1 - (a * a + b * b - c * c) / (2 * a * b)) * (2 * a * b) =
        8 * (2 * a * b - (a * a + b * b - c * c)) := by
      have hdiv : (a * a + b * b - c * c) / (2 * a * b) * (2 * a * b) = a * a + b * b - c * c :=
        div_mul_cancel₀ _ h2ab
      linear_combination (-8) * hdiv
    rw [hL, hR]; ring
  have hnum1_eq : ∀ e1 e2 e3 u v w : ℝ,
      (u * ((16 - u) * e1 - (8 - v) * e2 - (8 - w) * e3) - (v - w) * (e2 - e3) * 8) * 4 =
        num1 e1 e2 e3 u v w := by intros; unfold num1; ring
  have hstep : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6)
      (hp0 : (i1.val == 0) = true ∨ (i2.val == 0) = true ∨ (i3.val == 0) = true),
      ∃ ff fs,
        FoldI evalLpFunI
          (lpPreludeNodes ++
           xrrBlock i2.val i3.val i4.val 24 ++
           xrrBlock i1.val i3.val i5.val 31 ++
           xrrBlock i1.val i2.val i6.val 38 ++
           rhoBlock i1.val 45 ++ rhoBlock i2.val 48 ++ rhoBlock i3.val 51 ++
           [mkc aDih, mk2 2 (if i1.val == 0 then 47 else if i2.val == 0 then 50 else 53) 54] ++
           (let e1 := if i1.val == 0 then 55 else 47
            let e2 := if i2.val == 0 then 55 else 50
            let e3 := if i3.val == 0 then 55 else 53
            [mkc ⟨8, 0⟩, mkc ⟨16, 0⟩, mk2 3 57 30, mk2 3 56 37, mk2 3 56 44,
             mk2 4 58 e1, mk2 4 59 e2, mk2 4 60 e3, mk2 3 61 62, mk2 3 64 63,
             mk2 4 30 65, mk2 3 37 44, mk2 3 e2 e3, mk2 4 67 68, mk2 4 69 56,
             mk2 3 66 70, mk2 4 71 16]) ++
           (if negate then [mk2 3 12 72] else [])) [] = some (ff :: fs) ∧
        (∀ x, (∀ i : Fin 6, 0 < x i) →
          let e1v := if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
          let e2v := if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
          let e3v := if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
          let raw := num1 e1v e2v e3v (xrr (x i2) (x i3) (x i4)) (xrr (x i1) (x i3) (x i5)) (xrr (x
            i1) (x i2) (x i6))
          ff x = if negate then -raw else raw) := by
    intro i1 i2 i3 i4 i5 i6 hp0
    obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
    obtain ⟨mu, hfu, hlu⟩ := fold_xrrBlock i2 i3 i4 acc0 hinv0
    rw [hlen0] at hfu
    set fu : (Fin 6 → ℝ) → ℝ := fun x => (x i4 * x i4 - (x i2 - x i3) * (x i2 - x i3)) * 4 * (x i2 *
      x i3)⁻¹
    set acc1 := (fu :: mu) ++ acc0
    have hinv1 : LpPreludeInv acc1 := hinv0.append (fu :: mu)
    have hlen1 : acc1.length = 31 := by simp [acc1, hlu, hlen0]
    obtain ⟨mv, hfv, hlv⟩ := fold_xrrBlock i1 i3 i5 acc1 hinv1
    rw [hlen1] at hfv
    set fv : (Fin 6 → ℝ) → ℝ := fun x => (x i5 * x i5 - (x i1 - x i3) * (x i1 - x i3)) * 4 * (x i1 *
      x i3)⁻¹
    set acc2 := (fv :: mv) ++ acc1
    have hinv2 : LpPreludeInv acc2 := hinv1.append (fv :: mv)
    have hlen2 : acc2.length = 38 := by simp [acc2, hlv, hlen1]
    obtain ⟨mw, hfw, hlw⟩ := fold_xrrBlock i1 i2 i6 acc2 hinv2
    rw [hlen2] at hfw
    set fw : (Fin 6 → ℝ) → ℝ := fun x => (x i6 * x i6 - (x i1 - x i2) * (x i1 - x i2)) * 4 * (x i1 *
      x i2)⁻¹
    set acc3 := (fw :: mw) ++ acc2
    have hinv3 : LpPreludeInv acc3 := hinv2.append (fw :: mw)
    have hlen3 : acc3.length = 45 := by simp [acc3, hlw, hlen2]
    obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock_pre i1 acc3 hinv3
    rw [hlen3] at hfr1
    set fr1 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i1)
    set acc4 := (fr1 :: mr1) ++ acc3
    have hinv4 : LpPreludeInv acc4 := hinv3.append (fr1 :: mr1)
    have hlen4 : acc4.length = 48 := by simp [acc4, hlr1, hlen3]
    obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock_pre i2 acc4 hinv4
    rw [hlen4] at hfr2
    set fr2 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i2)
    set acc5 := (fr2 :: mr2) ++ acc4
    have hinv5 : LpPreludeInv acc5 := hinv4.append (fr2 :: mr2)
    have hlen5 : acc5.length = 51 := by simp [acc5, hlr2, hlen4]
    obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock_pre i3 acc5 hinv5
    rw [hlen5] at hfr3
    set fr3 : (Fin 6 → ℝ) → ℝ := fun x => rho (x i3)
    set acc6 := (fr3 :: mr3) ++ acc5
    have hinv6 : LpPreludeInv acc6 := hinv5.append (fr3 :: mr3)
    have hlen6 : acc6.length = 54 := by simp [acc6, hlr3, hlen5]
    have hgu : idxGetG acc6 30 = some fu := by
      rw [show acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1) ++ (fw :: mw) ++ (fv :: mv)) ++
        (fu :: (mu ++ acc0)) by simp [acc6, acc5, acc4, acc3, acc2, acc1],
          idxGetG_append _ _ 30 (by simp [hlu, hlen0]), show 30 = (mu ++ acc0).length by simp [hlu,
            hlen0]]
      exact idxGetG_cons_top fu _
    have hgv : idxGetG acc6 37 = some fv := by
      rw [show acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1) ++ (fw :: mw)) ++ (fv :: (mv ++
        acc1)) by simp [acc6, acc5, acc4, acc3, acc2],
          idxGetG_append _ _ 37 (by simp [hlv, hlen1]), show 37 = (mv ++ acc1).length by simp [hlv,
            hlen1]]
      exact idxGetG_cons_top fv _
    have hgw : idxGetG acc6 44 = some fw := by
      rw [show acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1)) ++ (fw :: (mw ++ acc2)) by simp
        [acc6, acc5, acc4, acc3],
          idxGetG_append _ _ 44 (by simp [hlw, hlen2]), show 44 = (mw ++ acc2).length by simp [hlw,
            hlen2]]
      exact idxGetG_cons_top fw _
    have hgr1 : idxGetG acc6 47 = some fr1 := by
      rw [show acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2)) ++ (fr1 :: (mr1 ++ acc3)) by simp [acc6, acc5,
        acc4],
          idxGetG_append _ _ 47 (by simp [hlr1, hlen3]), show 47 = (mr1 ++ acc3).length by simp
            [hlr1, hlen3]]
      exact idxGetG_cons_top fr1 _
    have hgr2 : idxGetG acc6 50 = some fr2 := by
      rw [show acc6 = (fr3 :: mr3) ++ (fr2 :: (mr2 ++ acc4)) by simp [acc6, acc5],
          idxGetG_append _ _ 50 (by simp [hlr2, hlen4]), show 50 = (mr2 ++ acc4).length by simp
            [hlr2, hlen4]]
      exact idxGetG_cons_top fr2 _
    have hgr3 : idxGetG acc6 53 = some fr3 := by
      rw [show acc6 = fr3 :: (mr3 ++ acc5) by simp [acc6], show 53 = (mr3 ++ acc5).length by simp
        [hlr3, hlen5]]
      exact idxGetG_cons_top fr3 _
    set fa : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
    set fr0 : (Fin 6 → ℝ) → ℝ := if i1.val == 0 then fr1 else if i2.val == 0 then fr2 else fr3
    set fpa : (Fin 6 → ℝ) → ℝ := fun x => fr0 x + fa x
    have hba0 : evalLpFunI acc6 (mkc aDih) = some fa := rfl
    have hba1 : evalLpFunI ([fa] ++ acc6) (mk2 2 (if i1.val == 0 then 47 else if i2.val == 0 then 50
      else 53) 54) = some fpa := by
      simp only [evalLpFunI, evalLpFun, mk2]
      have hlookup : idxGetG ([fa] ++ acc6) (if i1.val == 0 then 47 else if i2.val == 0 then 50 else
        53) = some fr0 := by
        by_cases c1 : (i1.val == 0) = true
        · simp only [c1, ↓reduceIte, fr0]; rw [idxGetG_append [fa] acc6 47 (by omega), hgr1]
        · by_cases c2 : (i2.val == 0) = true
          · simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, fr0]; rw [idxGetG_append [fa] acc6 50
            (by omega), hgr2]
          · simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, fr0]; rw [idxGetG_append [fa] acc6 53
            (by omega), hgr3]
      rw [hlookup, show 54 = acc6.length + [].length from by simp [hlen6], get_head_lp fa [] acc6]
    set acc7 := [fpa, fa] ++ acc6
    have hfoldBa : FoldI evalLpFunI
        [mkc aDih, mk2 2 (if i1.val == 0 then 47 else if i2.val == 0 then 50 else 53) 54] acc6 =
          some acc7 :=
      fold_cons_eq hba0 (fold_cons_eq hba1 rfl)
    have hinv7 : LpPreludeInv acc7 := hinv6.append [fpa, fa]
    have hlen7 : acc7.length = 56 := by simp [acc7, hlen6]
    have hgu7 : idxGetG acc7 30 = some fu := by rw [idxGetG_append [fpa, fa] acc6 30 (by omega),
      hgu]
    have hgv7 : idxGetG acc7 37 = some fv := by rw [idxGetG_append [fpa, fa] acc6 37 (by omega),
      hgv]
    have hgw7 : idxGetG acc7 44 = some fw := by rw [idxGetG_append [fpa, fa] acc6 44 (by omega),
      hgw]
    have hgpa7 : idxGetG acc7 55 = some fpa := by
      rw [show 55 = acc6.length + [fa].length from by simp [hlen6]]; exact get_head_lp fpa [fa] acc6
    set fe1 : (Fin 6 → ℝ) → ℝ := if i1.val == 0 then fpa else fr1
    set fe2 : (Fin 6 → ℝ) → ℝ := if i2.val == 0 then fpa else fr2
    set fe3 : (Fin 6 → ℝ) → ℝ := if i3.val == 0 then fpa else fr3
    have hge1 : idxGetG acc7 (if i1.val == 0 then 55 else 47) = some fe1 := by
      by_cases c1 : (i1.val == 0) = true
      · simp only [c1, ↓reduceIte, fe1]; exact hgpa7
      · simp only [c1, Bool.false_eq_true, ↓reduceIte, fe1]; rw [idxGetG_append [fpa, fa] acc6 47
        (by omega), hgr1]
    have hge2 : idxGetG acc7 (if i2.val == 0 then 55 else 50) = some fe2 := by
      by_cases c2 : (i2.val == 0) = true
      · simp only [c2, ↓reduceIte, fe2]; exact hgpa7
      · simp only [c2, Bool.false_eq_true, ↓reduceIte, fe2]; rw [idxGetG_append [fpa, fa] acc6 50
        (by omega), hgr2]
    have hge3 : idxGetG acc7 (if i3.val == 0 then 55 else 53) = some fe3 := by
      by_cases c3 : (i3.val == 0) = true
      · simp only [c3, ↓reduceIte, fe3]; exact hgpa7
      · simp only [c3, Bool.false_eq_true, ↓reduceIte, fe3]; rw [idxGetG_append [fpa, fa] acc6 53
        (by omega), hgr3]
    have hq8 : (qrToQ ⟨8, 0⟩ : ℝ) = 8 := by norm_num [qrToQ_def]
    have hq16 : (qrToQ ⟨16, 0⟩ : ℝ) = 16 := by norm_num [qrToQ_def]
    obtain ⟨k0, h_k0⟩ := opaque_fn (fun _ => 8)
    obtain ⟨k1, h_k1⟩ := opaque_fn (fun _ => 16)
    obtain ⟨k2, h_k2⟩ := opaque_fn (fun x => 16 - fu x)
    obtain ⟨k3, h_k3⟩ := opaque_fn (fun x => 8 - fv x)
    obtain ⟨k4, h_k4⟩ := opaque_fn (fun x => 8 - fw x)
    obtain ⟨k5, h_k5⟩ := opaque_fn (fun x => k2 x * fe1 x)
    obtain ⟨k6, h_k6⟩ := opaque_fn (fun x => k3 x * fe2 x)
    obtain ⟨k7, h_k7⟩ := opaque_fn (fun x => k4 x * fe3 x)
    obtain ⟨k8, h_k8⟩ := opaque_fn (fun x => k5 x - k6 x)
    obtain ⟨k9, h_k9⟩ := opaque_fn (fun x => k8 x - k7 x)
    obtain ⟨k10, h_k10⟩ := opaque_fn (fun x => fu x * k9 x)
    obtain ⟨k11, h_k11⟩ := opaque_fn (fun x => fv x - fw x)
    obtain ⟨k12, h_k12⟩ := opaque_fn (fun x => fe2 x - fe3 x)
    obtain ⟨k13, h_k13⟩ := opaque_fn (fun x => k11 x * k12 x)
    obtain ⟨k14, h_k14⟩ := opaque_fn (fun x => k13 x * 8)
    obtain ⟨k15, h_k15⟩ := opaque_fn (fun x => k10 x - k14 x)
    obtain ⟨k16, h_k16⟩ := opaque_fn (fun x => k15 x * 4)
    have b0 : evalLpFunI acc7 (mkc ⟨8, 0⟩) = some k0 := by
      simp only [evalLpFunI, evalLpFun, mkc]; rw [h_k0]; exact some_eq_some_of_fun_lp fun _ => hq8
    have b1 : evalLpFunI ([k0] ++ acc7) (mkc ⟨16, 0⟩) = some k1 := by
      simp only [evalLpFunI, evalLpFun, mkc]; rw [h_k1]; exact some_eq_some_of_fun_lp fun _ => hq16
    have b2 : evalLpFunI ([k1, k0] ++ acc7) (mk2 3 57 30) = some k2 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 57 = acc7.length + [k0].length from by simp [hlen7], get_head_lp k1 _ acc7,
          idxGetG_append _ acc7 30 (by omega), hgu7, h_k2, h_k1]
    have b3 : evalLpFunI ([k2, k1, k0] ++ acc7) (mk2 3 56 37) = some k3 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 56 = acc7.length + [].length from by simp [hlen7], get_in_m_lp [k2, k1] _ acc7 k0,
          idxGetG_append _ acc7 37 (by omega), hgv7, h_k3, h_k0]
    have b4 : evalLpFunI ([k3, k2, k1, k0] ++ acc7) (mk2 3 56 44) = some k4 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 56 = acc7.length + [].length from by simp [hlen7], get_in_m_lp [k3, k2, k1] _ acc7
        k0,
          idxGetG_append _ acc7 44 (by omega), hgw7, h_k4, h_k0]
    have b5 : evalLpFunI ([k4, k3, k2, k1, k0] ++ acc7) (mk2 4 58 (if i1.val == 0 then 55 else 47))
      = some k5 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 58 = acc7.length + [k1, k0].length from by simp [hlen7], get_in_m_lp [k4, k3] _ acc7
        k2,
          idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge1]; rw [h_k5]
    have b6 : evalLpFunI ([k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 59 (if i2.val == 0 then 55 else
      50)) = some k6 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 59 = acc7.length + [k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k5, k4] _
        acc7 k3,
          idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge2]; rw [h_k6]
    have b7 : evalLpFunI ([k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 60 (if i3.val == 0 then 55
      else 53)) = some k7 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 60 = acc7.length + [k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k6, k5]
        _ acc7 k4,
          idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge3]; rw [h_k7]
    have b8 : evalLpFunI ([k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 3 61 62) = some k8 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 61 = acc7.length + [k4, k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp [k7,
        k6] _ acc7 k5,
          show 62 = acc7.length + [k5, k4, k3, k2, k1, k0].length from by simp [hlen7], get_in_m_lp
            [k7] _ acc7 k6]; rw [h_k8]
    have b9 : evalLpFunI ([k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 3 64 63) = some k9 :=
      by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 64 = acc7.length + [k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7],
        get_head_lp k8 _ acc7,
          show 63 = acc7.length + [k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7],
            get_in_m_lp [k8] _ acc7 k7]; rw [h_k9]
    have b10 : evalLpFunI ([k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4 30 65) = some
      k10 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [idxGetG_append _ acc7 30 (by omega), hgu7,
          show 65 = acc7.length + [k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp [hlen7],
            get_head_lp k9 _ acc7]; rw [h_k10]
    have b11 : evalLpFunI ([k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 3 37 44) =
      some k11 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [idxGetG_append _ acc7 37 (by omega), hgv7, idxGetG_append _ acc7 44 (by omega), hgw7]; rw
        [h_k11]
    have b12 : evalLpFunI ([k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7)
        (mk2 3 (if i2.val == 0 then 55 else 50) (if i3.val == 0 then 55 else 53)) = some k12 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge2,
          idxGetG_append _ acc7 _ (by split_ifs <;> omega), hge3, h_k12]
    have b13 : evalLpFunI ([k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7) (mk2 4
      67 68) = some k13 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 67 = acc7.length + [k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp
        [hlen7], get_in_m_lp [k12] _ acc7 k11,
          show 68 = acc7.length + [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by
            simp [hlen7], get_head_lp k12 _ acc7]; rw [h_k13]
    have b14 : evalLpFunI ([k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++ acc7)
      (mk2 4 69 56) = some k14 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 69 = acc7.length + [k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length
        from by simp [hlen7], get_head_lp k13 _ acc7,
          show 56 = acc7.length + [].length from by simp [hlen7], get_in_m_lp [k13, k12, k11, k10,
            k9, k8, k7, k6, k5, k4, k3, k2, k1] _ acc7 k0, h_k14, h_k0]
    have b15 : evalLpFunI ([k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++
      acc7) (mk2 3 66 70) = some k15 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 66 = acc7.length + [k9, k8, k7, k6, k5, k4, k3, k2, k1, k0].length from by simp
        [hlen7], get_in_m_lp [k14, k13, k12, k11] _ acc7 k10,
          show 70 = acc7.length + [k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1,
            k0].length from by simp [hlen7], get_head_lp k14 _ acc7]; rw [h_k15]
    have b16 : evalLpFunI ([k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] ++
      acc7) (mk2 4 71 16) = some k16 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show 71 = acc7.length + [k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1,
        k0].length from by simp [hlen7], get_head_lp k15 _ acc7,
          idxGetG_append _ acc7 16 (by omega), hinv7.hc4]; rw [h_k16]
    set mBody : List ((Fin 6 → ℝ) → ℝ) := [k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5,
      k4, k3, k2, k1, k0]
    have hfoldBody : FoldI evalLpFunI
        (let e1 := if i1.val == 0 then 55 else 47
         let e2 := if i2.val == 0 then 55 else 50
         let e3 := if i3.val == 0 then 55 else 53
         [mkc ⟨8, 0⟩, mkc ⟨16, 0⟩, mk2 3 57 30, mk2 3 56 37, mk2 3 56 44,
          mk2 4 58 e1, mk2 4 59 e2, mk2 4 60 e3, mk2 3 61 62, mk2 3 64 63,
          mk2 4 30 65, mk2 3 37 44, mk2 3 e2 e3, mk2 4 67 68, mk2 4 69 56,
          mk2 3 66 70, mk2 4 71 16]) acc7 = some (mBody ++ acc7) :=
      fold_cons_eq b0 (fold_cons_eq b1 (fold_cons_eq b2 (fold_cons_eq b3
        (fold_cons_eq b4 (fold_cons_eq b5 (fold_cons_eq b6 (fold_cons_eq b7
        (fold_cons_eq b8 (fold_cons_eq b9 (fold_cons_eq b10 (fold_cons_eq b11
        (fold_cons_eq b12 (fold_cons_eq b13 (fold_cons_eq b14 (fold_cons_eq b15
        (fold_cons_eq b16 rfl))))))))))))))))
    have htot := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
        hfold0 hfu) hfv) hfw) hfr1) hfr2) hfr3) hfoldBa) hfoldBody
    have hk16_eq : ∀ x, (∀ i : Fin 6, 0 < x i) →
        k16 x = num1 (if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1))
          (if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2))
          (if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3))
          (xrr (x i2) (x i3) (x i4)) (xrr (x i1) (x i3) (x i5)) (xrr (x i1) (x i2) (x i6)) := by
      intro x hpos
      have he1v : fe1 x = if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1) := by
        dsimp only [fe1, fpa, fr0, fr1, fa]; by_cases c1 : (i1.val == 0) = true <;> simp [c1]
      have he2v : fe2 x = if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2) := by
        dsimp only [fe2, fpa, fr0, fr2, fa]
        by_cases c2 : (i2.val == 0) = true
        · rcases hp0 with h1 | h2 | h3
          · have : i1 = i2 := Fin.ext (by simp_all); subst this; simp [c2, fr1]
          · by_cases c1 : (i1.val == 0) = true
            · have : i1 = i2 := Fin.ext (by simp_all); subst this; simp [c2, fr1]
            · simp [c1, c2]
          · by_cases c1 : (i1.val == 0) = true
            · have : i1 = i2 := Fin.ext (by simp_all); subst this; simp [c2, fr1]
            · simp [c1, c2]
        · simp [c2]
      have he3v : fe3 x = if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3) := by
        dsimp only [fe3, fpa, fr0, fr3, fa]
        by_cases c3 : (i3.val == 0) = true
        · by_cases c1 : (i1.val == 0) = true
          · have : i1 = i3 := Fin.ext (by simp_all); subst this; simp [c3, fr1]
          · by_cases c2 : (i2.val == 0) = true
            · have : i2 = i3 := Fin.ext (by simp_all); subst this; simp [c1, c3, fr2]
            · simp [c1, c2, c3]
        · simp [c3]
      have hu : fu x = xrr (x i2) (x i3) (x i4) := hxrr_eq _ _ _ (hpos i2) (hpos i3)
      have hv : fv x = xrr (x i1) (x i3) (x i5) := hxrr_eq _ _ _ (hpos i1) (hpos i3)
      have hw : fw x = xrr (x i1) (x i2) (x i6) := hxrr_eq _ _ _ (hpos i1) (hpos i2)
      simp only [h_k16, h_k15, h_k14, h_k13, h_k12, h_k11, h_k10, h_k9, h_k8, h_k7, h_k6, h_k5,
        h_k4, h_k3, h_k2]
      rw [he1v, he2v, he3v, hu, hv, hw, hnum1_eq]
    cases negate with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ⟨k16, _, htot, fun x hpos => hk16_eq x hpos⟩
    | true =>
      simp only [↓reduceIte]
      have sneg : evalLpFunI (mBody ++ acc7) (mk2 3 12 72) = some (fun x => 0 - k16 x) := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [idxGetG_append mBody acc7 12 (by omega), hinv7.hc0,
            show 72 = acc7.length + [k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2,
              k1, k0].length from by simp [hlen7],
            get_head_lp k16 _ acc7]
      refine ⟨fun x => 0 - k16 x, _, fold_append_chain htot (fold_cons_eq sneg rfl), fun x hpos =>
        by
        dsimp only; rw [hk16_eq x hpos]; ring⟩
  fin_cases slot
  · obtain ⟨ff, fs, hf, hfeq⟩ := hstep 0 1 2 3 4 5 (Or.inl rfl)
    refine ⟨ff, fs, ?_, fun x hpos => ?_⟩
    · unfold mkCleanDerivNodes cycPerm; simp only [List.append_assoc] at hf ⊢; exact hf
    · rw [hfeq x hpos]; simp [cleanDerivTarget]
  · obtain ⟨ff, fs, hf, hfeq⟩ := hstep 1 2 0 4 5 3 (Or.inr (Or.inr rfl))
    refine ⟨ff, fs, ?_, fun x hpos => ?_⟩
    · unfold mkCleanDerivNodes cycPerm; simp only [List.append_assoc] at hf ⊢; exact hf
    · rw [hfeq x hpos]; simp only [cleanDerivTarget]
      rw [xrr_sym_p22 (x 2) (x 0) (x 4), xrr_sym_p22 (x 1) (x 0) (x 5), xrr_sym_p22 (x 1) (x 2) (x
        3)]; simp
  · obtain ⟨ff, fs, hf, hfeq⟩ := hstep 2 0 1 5 3 4 (Or.inr (Or.inl rfl))
    refine ⟨ff, fs, ?_, fun x hpos => ?_⟩
    · unfold mkCleanDerivNodes cycPerm; simp only [List.append_assoc] at hf ⊢; exact hf
    · rw [hfeq x hpos]; simp only [cleanDerivTarget]
      rw [xrr_sym_p22 (x 2) (x 1) (x 3), xrr_sym_p22 (x 2) (x 0) (x 4)]; simp


/-- Compositional fold of `upsBlock`. -/
theorem fold_upsBlock (a b c : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (upsBlock (6 + a.val) (6 + b.val) (6 + c.val) acc.length) acc =
        some ((fun x => upsX (x a * x a) (x b * x b) (x c * x c)) :: more ++ acc) ∧
      more.length = 5 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  set Xa : (Fin 6 → ℝ) → ℝ := fun x => x a * x a
  set Xb : (Fin 6 → ℝ) → ℝ := fun x => x b * x b
  set Xc : (Fin 6 → ℝ) → ℝ := fun x => x c * x c
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => Xa x + Xb x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x - Xc x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n1 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => Xa x * Xb x
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => n3 x * 4
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => n4 x - n2 x
  have hn5 : n5 = fun x => upsX (x a * x a) (x b * x b) (x c * x c) := by
    funext x; unfold upsX; simp only [n5, n4, n3, n2, n1, n0, Xa, Xb, Xc]; ring
  have s0 : evalLpFunI acc (mk2 2 (6 + a.val) (6 + b.val)) = some n0 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hx a, hinv.hx b]
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 base (6 + c.val)) = some n1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc,
        idxGetG_append [n0] acc (6 + c.val) (by omega), hinv.hx c]
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 (base + 1) (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc]
  have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + a.val) (6 + b.val)) = some n3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n2, n1, n0] acc (6 + a.val) (by omega), hinv.hx a,
        idxGetG_append [n2, n1, n0] acc (6 + b.val) (by omega), hinv.hx b]
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (base + 3) 16) = some n4 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_head_lp n3 _ acc,
        idxGetG_append [n3, n2, n1, n0] acc 16 (by omega), hinv.hc4]
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 4) (base + 2)) = some n5 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_lp n4 _
      acc,
        show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n4, n3] [n1,
          n0] acc n2]
  refine ⟨[n4, n3, n2, n1, n0], ?_, rfl⟩
  rw [← hn5]
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
    (fold_cons_eq s5 rfl)))))

/-- Compositional fold of `d4Block` when `idxS` holds `sumX`. -/
theorem fold_d4Block (i1 i2 i3 i4 i5 i6 : Fin 6) (idxS : Nat)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc)
    (hS : idxGetG acc idxS = some sumX) (hSlt : idxS < acc.length)
    (hpermSum : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5
      + x i6 * x i6 = sumX x) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (d4Block (6 + i1.val) (6 + i2.val) (6 + i3.val) (6 + i4.val) (6 + i5.val) (6
        + i6.val) idxS acc.length) acc =
        some ((fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x
          i5) (x i6 * x i6)) :: more ++ acc) ∧
      more.length = 8 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x i3 * x i3
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x i6 * x i6
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => X5 x - X3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => X2 x - X6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  have hn8 : n8 = fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x
    i5) (x i6 * x i6) := by
    funext x; simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hpermSum x]; exact dX4_S_eq _ _
      _ _ _ _
  have s0 : evalLpFunI acc (mk2 3 (6 + i5.val) (6 + i3.val)) = some n0 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hx i5, hinv.hx i3]
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 (6 + i2.val) (6 + i6.val)) = some n1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n0] acc (6 + i2.val) (by omega), hinv.hx i2,
        idxGetG_append [n0] acc (6 + i6.val) (by omega), hinv.hx i6]
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc,
        show base = acc.length + [].length from by simp [base], get_in_m_lp [n1] [] acc n0]
  have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4.val) 15) = some n3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n2, n1, n0] acc (6 + i4.val) (by omega), hinv.hx i4,
        idxGetG_append [n2, n1, n0] acc 15 (by omega), hinv.hc3]
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1.val) 14) = some n4 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n3, n2, n1, n0] acc (6 + i1.val) (by omega), hinv.hx i1,
        idxGetG_append [n3, n2, n1, n0] acc 14 (by omega), hinv.hc2]
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 idxS (base + 4)) = some n5 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n4, n3, n2, n1, n0] acc idxS hSlt, hS,
        show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_lp n4 _
          acc]
  have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some n6 :=
    by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5
      _ acc,
        show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4]
          [n2, n1, n0] acc n3]
  have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1.val) (base + 6)) = some
    n7 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n6, n5, n4, n3, n2, n1, n0] acc (6 + i1.val) (by omega), hinv.hx i1,
        show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp [base],
          get_head_lp n6 _ acc]
  have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) =
    some n8 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n7, n6, n5,
      n4, n3] [n1, n0] acc n2,
        show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
          get_head_lp n7 _ acc]
  refine ⟨[n7, n6, n5, n4, n3, n2, n1, n0], ?_, rfl⟩
  rw [← hn8]
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
    (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 rfl))))))))

/-- Compositional fold of `rhoBlock`. -/
theorem fold_rhoBlock (i : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (rhoBlock i.val acc.length) acc =
        some ((fun x => rho (x i)) :: more ++ acc) ∧
      more.length = 2 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => x i - 2
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * ((25 / 13 : ℝ) * const1)
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => 1 + n1 x
  have hn2 : n2 = fun x => rho (x i) := by funext x; rw [rho_eq]; simp only [n2, n1, n0]; ring
  have s0 : evalLpFunI acc (mk2 3 i.val 14) = some n0 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hy i, hinv.hc2]
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 4 base 22) = some n1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc,
        idxGetG_append [n0] acc 22 (by omega), hinv.hRhoSlope]
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 2 13 (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_append [n1, n0] acc 13 (by omega), hinv.hc1,
        show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc]
  refine ⟨[n1, n0], ?_, rfl⟩
  rw [← hn2]; exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl))

end Kepler.Nli.Engines.LpCompact
