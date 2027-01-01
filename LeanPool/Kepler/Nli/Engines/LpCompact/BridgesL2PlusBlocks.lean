/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusMath

/-!
# LpCompact L2+ Shared Block Folds & Vocab Lemmas

Modular sub-module of `BridgesL2Plus`: `scaleBlock`, `negSinPoly11Block`,
`cosSinPolyBlock`, `deltaFromABlock`, `d4Block_gen`, and `mMpBlock`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY euler_deltaX_eq)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Filter
open scoped Topology BigOperators


theorem foldI_preserves_suffix (l : List (OxI.NNode 6)) (a a' : List ((Fin 6 → ℝ) → ℝ))
    (h : FoldI evalLpFunI l a = some a') : ∃ p, a' = p ++ a := by
  induction l generalizing a a' with
  | nil => simp only [FoldI] at h; cases h; exact ⟨[], rfl⟩
  | cons n ns ih =>
    simp only [FoldI] at h
    cases he : evalLpFunI a n with
    | none => simp [he] at h
    | some v =>
      simp only [he] at h
      obtain ⟨p, hp⟩ := ih (v :: a) a' h
      exact ⟨p ++ [v], by simpa [List.append_assoc] using hp⟩


theorem lp_hd (acc : List ((Fin 6 → ℝ) → ℝ)) {base : Nat} (hb : acc.length = base)
    (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ))
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = f :: q := by rfl) :
    idxGetG (m ++ acc) (base + q.length) = some f := by
  subst hb; exact get_head_lp f q acc hm

theorem lp_st (acc : List ((Fin 6 → ℝ) → ℝ)) {base : Nat} (hb : acc.length = base)
    (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ))
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = p ++ f :: q := by rfl) :
    idxGetG (m ++ acc) (base + q.length) = some f := by
  subst hb; exact get_in_m_lp p q acc f hm

/-! ## 4. Shared L2+ Block Folds & Vocab Lemmas -/

theorem qrToQ_eq_real (q : OxI.QR) : (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by
  simp only [qrToQ_def]
  push_cast; rfl

theorem qrToQ_twoCLin (q : OxI.QR) :
    (qrToQ (if (q.d + 1) % 2 == 0 then ⟨q.n, (q.d + 1) / 2 - 1⟩ else ⟨2 * q.n, q.d⟩) : ℝ) =
      2 * (qrToQ q : ℝ) := by
  by_cases h : (q.d + 1) % 2 = 0
  · have hbe : ((q.d + 1) % 2 == 0) = true := decide_eq_true h
    simp only [hbe, ↓reduceIte, qrToQ_eq_real]
    have hdiv : 2 * ((q.d + 1) / 2) = q.d + 1 := by omega
    have hge1 : 1 ≤ (q.d + 1) / 2 := by omega
    have hd_eq : (((q.d + 1) / 2 - 1 : Nat) : ℝ) + 1 = ((q.d : ℝ) + 1) / 2 := by
      have h1 : (((q.d + 1) / 2 - 1 : Nat) : ℝ) + 1 = (((q.d + 1) / 2 : Nat) : ℝ) := by
        exact_mod_cast (show (q.d + 1) / 2 - 1 + 1 = (q.d + 1) / 2 by omega)
      have h2 : (2 : ℝ) * (((q.d + 1) / 2 : Nat) : ℝ) = (q.d : ℝ) + 1 := by exact_mod_cast hdiv
      linarith
    rw [hd_eq]; field_simp [show (q.d : ℝ) + 1 ≠ 0 by positivity]
  · have hbe : ((q.d + 1) % 2 == 0) = false := decide_eq_false h
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, qrToQ_eq_real]
    push_cast; ring

theorem vocab_scaleBlock (q : OxI.QR) (a base : Nat) :
    ∀ nd ∈ scaleBlock q a base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold scaleBlock at h
  split_ifs at h
  · simp at h
  · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
  · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl
    <;> simp

theorem vocab_negSinPoly11Block (tIdx base : Nat) :
    ∀ nd ∈ negSinPoly11Block tIdx base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold negSinPoly11Block at h
  simp only [mk2, mkc, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem vocab_cosSinPolyBlock (uIdx base : Nat) :
    ∀ nd ∈ cosSinPolyBlock uIdx base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold cosSinPolyBlock at h
  simp only [mk2, mkc, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem vocab_deltaFromABlock (x1 x2 x3 a1 a2 a3 base : Nat) :
    ∀ nd ∈ deltaFromABlock x1 x2 x3 a1 a2 a3 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold deltaFromABlock at h
  simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem vocab_mMpBlock (slot : Fin 3) (aDih : OxI.QR) :
    ∀ nd ∈ (mMpBlock slot aDih).nodes, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h
  fin_cases slot <;>
  · unfold mMpBlock cycPerm at h; dsimp only at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> simp
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
    · by_cases hz : (aDih.n == 0) = true
      · simp [hz] at h
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, mkc, mk2, List.mem_cons, List.not_mem_nil,
        or_false] at h
        rcases h with rfl | rfl <;> simp
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

/-- Compositional fold of `scaleBlock q a acc.length`. -/
theorem fold_scaleBlock (q : OxI.QR) (a : Nat) (acc : List ((Fin 6 → ℝ) → ℝ)) (fa : (Fin 6 → ℝ) → ℝ)
    (hinv : LpPreludeInv acc) (ha : idxGetG acc a = some fa) (halt : a < acc.length) :
    ∃ (fOut : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (scaleBlock q a acc.length) acc = some (more ++ acc) ∧
      more.length = (scaleBlock q a acc.length).length ∧
      idxGetG (more ++ acc) (scaleIdx q a acc.length) = some fOut ∧
      (∀ x, fOut x = (qrToQ q : ℝ) * fa x) := by
  unfold scaleBlock scaleIdx
  by_cases h1 : (q.n == Int.ofNat (q.d + 1)) = true
  · simp only [h1, ↓reduceIte]
    have hq1 : (qrToQ q : ℝ) = 1 := by
      have hn : q.n = Int.ofNat (q.d + 1) := by simpa using h1
      rw [qrToQ_eq_real, hn]
      have hcast : ((Int.ofNat (q.d + 1) : Int) : ℝ) = (q.d : ℝ) + 1 := by
        change ((q.d + 1 : Nat) : ℝ) = (q.d : ℝ) + 1; push_cast; rfl
      rw [hcast]
      exact div_self (by positivity)
    exact ⟨fa, [], rfl, rfl, ha, fun x => by rw [hq1, one_mul]⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases hm1 : (q.n == -Int.ofNat (q.d + 1)) = true
    · simp only [hm1, ↓reduceIte]
      have hqm1 : (qrToQ q : ℝ) = -1 := by
        have hn : q.n = -Int.ofNat (q.d + 1) := by simpa using hm1
        rw [qrToQ_eq_real, hn, Int.cast_neg]
        have hcast : ((Int.ofNat (q.d + 1) : Int) : ℝ) = (q.d : ℝ) + 1 := by
          change ((q.d + 1 : Nat) : ℝ) = (q.d : ℝ) + 1; push_cast; rfl
        rw [hcast]
        have hpos : (q.d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
      set fNeg : (Fin 6 → ℝ) → ℝ := fun x => 0 - fa x
      have s0 : evalLpFunI acc (mk2 3 12 a) = some fNeg := by
        simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hc0, ha]
      refine ⟨fNeg, [fNeg], fold_cons_eq s0 rfl, rfl, ?_, fun x => by rw [hqm1]; simp [fNeg]⟩
      exact idxGetG_cons_top fNeg acc
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
      set fc : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ q : ℝ)
      set fm : (Fin 6 → ℝ) → ℝ := fun x => fa x * fc x
      have s0 : evalLpFunI acc (mkc q) = some fc := rfl
      have s1 : evalLpFunI ([fc] ++ acc) (mk2 4 a acc.length) = some fm := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [idxGetG_append [fc] acc a halt, ha, show acc.length = acc.length + [].length from by
          simp,
            get_head_lp fc [] acc]
      refine ⟨fm, [fm, fc], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_, fun x => by
        simp [fm, fc]
        ring⟩
      rw [show acc.length + 1 = acc.length + [fc].length from by simp]
      exact get_head_lp fm [fc] acc

/-- Compositional fold of `negSinPoly11Block tIdx acc.length`. -/
theorem fold_negSinPoly11Block (tIdx : Nat) (acc : List ((Fin 6 → ℝ) → ℝ)) (ft : (Fin 6 → ℝ) → ℝ)
    (ht : idxGetG acc tIdx = some ft) (htlt : tIdx < acc.length) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (negSinPoly11Block tIdx acc.length) acc =
        some ((fun x => negSinPoly11 (ft x)) :: more ++ acc) ∧
      more.length = 17 := by
  set base := acc.length
  have hq11 : (qrToQ ⟨1, 39916799⟩ : ℝ) = 1 / 39916800 := by norm_num [qrToQ_eq_real]
  have hq9  : (qrToQ ⟨-1, 362879⟩ : ℝ) = -1 / 362880 := by norm_num [qrToQ_eq_real]
  have hq7  : (qrToQ ⟨1, 5039⟩ : ℝ) = 1 / 5040 := by norm_num [qrToQ_eq_real]
  have hq5  : (qrToQ ⟨-1, 119⟩ : ℝ) = -1 / 120 := by norm_num [qrToQ_eq_real]
  have hq3  : (qrToQ ⟨1, 5⟩ : ℝ) = 1 / 6 := by norm_num [qrToQ_eq_real]
  have hq1  : (qrToQ ⟨-1, 0⟩ : ℝ) = -1 := by norm_num [qrToQ_eq_real]
  obtain ⟨p0, h_p0⟩ := opaque_fn (fun x => ft x * ft x)
  obtain ⟨p1, h_p1⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 39916799⟩ : ℝ))
  obtain ⟨p2, h_p2⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨-1, 362879⟩ : ℝ))
  obtain ⟨p3, h_p3⟩ := opaque_fn (fun x => p0 x * p1 x)
  obtain ⟨p4, h_p4⟩ := opaque_fn (fun x => p2 x + p3 x)
  obtain ⟨p5, h_p5⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 5039⟩ : ℝ))
  obtain ⟨p6, h_p6⟩ := opaque_fn (fun x => p0 x * p4 x)
  obtain ⟨p7, h_p7⟩ := opaque_fn (fun x => p5 x + p6 x)
  obtain ⟨p8, h_p8⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨-1, 119⟩ : ℝ))
  obtain ⟨p9, h_p9⟩ := opaque_fn (fun x => p0 x * p7 x)
  obtain ⟨p10, h_p10⟩ := opaque_fn (fun x => p8 x + p9 x)
  obtain ⟨p11, h_p11⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 5⟩ : ℝ))
  obtain ⟨p12, h_p12⟩ := opaque_fn (fun x => p0 x * p10 x)
  obtain ⟨p13, h_p13⟩ := opaque_fn (fun x => p11 x + p12 x)
  obtain ⟨p14, h_p14⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨-1, 0⟩ : ℝ))
  obtain ⟨p15, h_p15⟩ := opaque_fn (fun x => p0 x * p13 x)
  obtain ⟨p16, h_p16⟩ := opaque_fn (fun x => p14 x + p15 x)
  obtain ⟨p17, h_p17⟩ := opaque_fn (fun x => ft x * p16 x)
  have hp17 : p17 = fun x => negSinPoly11 (ft x) := by
    funext x; unfold negSinPoly11
    simp only [h_p17, h_p16, h_p15, h_p14, h_p13, h_p12, h_p11, h_p10, h_p9, h_p8, h_p7, h_p6,
      h_p5, h_p4, h_p3, h_p2, h_p1, h_p0, hq11, hq9, hq7, hq5, hq3, hq1]
  have gt : ∀ m : List ((Fin 6 → ℝ) → ℝ), idxGetG (m ++ acc) tIdx = some ft := fun m => by
    rw [idxGetG_append m acc tIdx htlt, ht]
  have s0 : evalLpFunI acc (mk2 4 tIdx tIdx) = some p0 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [ht, h_p0]
  have s1 : evalLpFunI ([p0] ++ acc) (mkc ⟨1, 39916799⟩) = some p1 := by
    rw [h_p1]
    rfl
  have s2 : evalLpFunI ([p1, p0] ++ acc) (mkc ⟨-1, 362879⟩) = some p2 := by
    rw [h_p2]
    rfl
  have s3 : evalLpFunI ([p2, p1, p0] ++ acc) (mk2 4 base (base+1)) = some p3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+1 = base + [p0].length from rfl, lp_st acc rfl p1 [p2] [p0], show base = base +
      [].length from rfl, lp_st acc rfl p0 [p2, p1] [], h_p3]
  have s4 : evalLpFunI ([p3, p2, p1, p0] ++ acc) (mk2 2 (base+2) (base+3)) = some p4 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+2 = base + [p1, p0].length from rfl, lp_st acc rfl p2 [p3] _, show base+3 = base +
      [p2, p1, p0].length from rfl, lp_hd acc rfl p3 _, h_p4]
  have s5 : evalLpFunI ([p4, p3, p2, p1, p0] ++ acc) (mkc ⟨1, 5039⟩) = some p5 := by
    rw [h_p5]
    rfl
  have s6 : evalLpFunI ([p5, p4, p3, p2, p1, p0] ++ acc) (mk2 4 base (base+4)) = some p6 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+4 = base + [p3, p2, p1, p0].length from rfl, lp_st acc rfl p4 [p5] _, show base =
      base + [].length from rfl, lp_st acc rfl p0 [p5, p4, p3, p2, p1] [], h_p6]
  have s7 : evalLpFunI ([p6, p5, p4, p3, p2, p1, p0] ++ acc) (mk2 2 (base+5) (base+6)) = some p7 :=
    by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+5 = base + [p4, p3, p2, p1, p0].length from rfl, lp_st acc rfl p5 [p6] _, show
      base+6 = base + [p5, p4, p3, p2, p1, p0].length from rfl, lp_hd acc rfl p6 _, h_p7]
  have s8 : evalLpFunI ([p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mkc ⟨-1, 119⟩) = some p8 := by
    rw [h_p8]
    rfl
  have s9 : evalLpFunI ([p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mk2 4 base (base+7)) = some p9
    := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+7 = base + [p6, p5, p4, p3, p2, p1, p0].length from rfl, lp_st acc rfl p7 [p8] _,
      show base = base + [].length from rfl, lp_st acc rfl p0 [p8, p7, p6, p5, p4, p3, p2, p1] [],
      h_p9]
  have s10 : evalLpFunI ([p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mk2 2 (base+8) (base+9))
    = some p10 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+8 = base + [p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, lp_st acc rfl p8 [p9]
      _, show base+9 = base + [p8, p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, lp_hd acc rfl p9
      _, h_p10]
  have s11 : evalLpFunI ([p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mkc ⟨1, 5⟩) = some
    p11 := by rw [h_p11]; rfl
  have s12 : evalLpFunI ([p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mk2 4 base
    (base+10)) = some p12 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+10 = base + [p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, lp_st acc
      rfl p10 [p11] _, show base = base + [].length from rfl, lp_st acc rfl p0 [p11, p10, p9, p8,
      p7, p6, p5, p4, p3, p2, p1] [], h_p12]
  have s13 : evalLpFunI ([p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mk2 2
    (base+11) (base+12)) = some p13 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+11 = base + [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, lp_st
      acc rfl p11 [p12] _, show base+12 = base + [p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1,
      p0].length from rfl, lp_hd acc rfl p12 _, h_p13]
  have s14 : evalLpFunI ([p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mkc
    ⟨-1, 0⟩) = some p14 := by rw [h_p14]; rfl
  have s15 : evalLpFunI ([p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ acc)
    (mk2 4 base (base+13)) = some p15 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+13 = base + [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length from
      rfl, lp_st acc rfl p13 [p14] _, show base = base + [].length from rfl, lp_st acc rfl p0 [p14,
      p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1] [], h_p15]
  have s16 : evalLpFunI ([p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++
    acc) (mk2 2 (base+14) (base+15)) = some p16 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show base+14 = base + [p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0].length
      from rfl, lp_st acc rfl p14 [p15] _, show base+15 = base + [p14, p13, p12, p11, p10, p9, p8,
      p7, p6, p5, p4, p3, p2, p1, p0].length from rfl, lp_hd acc rfl p15 _, h_p16]
  have s17 : evalLpFunI ([p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]
    ++ acc) (mk2 4 tIdx (base+16)) = some p17 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [gt _, show base+16 = base + [p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2,
      p1, p0].length from rfl, lp_hd acc rfl p16 _, h_p17]
  refine ⟨[p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0], ?_, rfl⟩
  rw [← hp17]
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
    (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
    (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
    (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 rfl)))))))))))))))))

private theorem fold_cosPolyPrefix (uIdx : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    (fu : (Fin 6 → ℝ) → ℝ) (hu : idxGetG acc uIdx = some fu) :
    let base := acc.length
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI
        [mk2 4 uIdx uIdx, mkc ⟨-1, 3628799⟩, mkc ⟨1, 40319⟩, mk2 4 base (base+1),
         mk2 2 (base+2) (base+3), mkc ⟨-1, 719⟩, mk2 4 base (base+4), mk2 2 (base+5) (base+6),
         mkc ⟨1, 23⟩, mk2 4 base (base+7), mk2 2 (base+8) (base+9), mkc ⟨-1, 1⟩,
         mk2 4 base (base+10), mk2 2 (base+11) (base+12), mkc ⟨1, 0⟩, mk2 4 base (base+13),
         mk2 2 (base+14) (base+15)] acc = some (more ++ acc) ∧
      more.length = 17 ∧
      idxGetG (more ++ acc) base = some (fun x => fu x * fu x) ∧
      idxGetG (more ++ acc) (base + 16) = some (fun x => cosPoly10 (fu x)) := by
  set base := acc.length
  have hc10 : (qrToQ ⟨-1, 3628799⟩ : ℝ) = -1 / 3628800 := by norm_num [qrToQ_eq_real]
  have hc8  : (qrToQ ⟨1, 40319⟩ : ℝ) = 1 / 40320 := by norm_num [qrToQ_eq_real]
  have hc6  : (qrToQ ⟨-1, 719⟩ : ℝ) = -1 / 720 := by norm_num [qrToQ_eq_real]
  have hc4  : (qrToQ ⟨1, 23⟩ : ℝ) = 1 / 24 := by norm_num [qrToQ_eq_real]
  have hc2  : (qrToQ ⟨-1, 1⟩ : ℝ) = -1 / 2 := by norm_num [qrToQ_eq_real]
  have hc0  : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by norm_num [qrToQ_eq_real]
  obtain ⟨c0, h_c0⟩ := opaque_fn (fun x => fu x * fu x)
  obtain ⟨c1, h_c1⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨-1, 3628799⟩ : ℝ))
  obtain ⟨c2, h_c2⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 40319⟩ : ℝ))
  obtain ⟨c3, h_c3⟩ := opaque_fn (fun x => c0 x * c1 x)
  obtain ⟨c4, h_c4⟩ := opaque_fn (fun x => c2 x + c3 x)
  obtain ⟨c5, h_c5⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨-1, 719⟩ : ℝ))
  obtain ⟨c6, h_c6⟩ := opaque_fn (fun x => c0 x * c4 x)
  obtain ⟨c7, h_c7⟩ := opaque_fn (fun x => c5 x + c6 x)
  obtain ⟨c8, h_c8⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 23⟩ : ℝ))
  obtain ⟨c9, h_c9⟩ := opaque_fn (fun x => c0 x * c7 x)
  obtain ⟨c10, h_c10⟩ := opaque_fn (fun x => c8 x + c9 x)
  obtain ⟨c11, h_c11⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨-1, 1⟩ : ℝ))
  obtain ⟨c12, h_c12⟩ := opaque_fn (fun x => c0 x * c10 x)
  obtain ⟨c13, h_c13⟩ := opaque_fn (fun x => c11 x + c12 x)
  obtain ⟨c14, h_c14⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 0⟩ : ℝ))
  obtain ⟨c15, h_c15⟩ := opaque_fn (fun x => c0 x * c13 x)
  obtain ⟨c16, h_c16⟩ := opaque_fn (fun x => c14 x + c15 x)
  have hcos : c16 = fun x => cosPoly10 (fu x) := by
    funext x; unfold cosPoly10
    simp only [h_c16, h_c15, h_c14, h_c13, h_c12, h_c11, h_c10, h_c9, h_c8, h_c7, h_c6, h_c5, h_c4,
      h_c3, h_c2, h_c1, h_c0, hc10, hc8, hc6, hc4, hc2, hc0]
  set mCos := [c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0]
  have hfoldCos : FoldI evalLpFunI
      [mk2 4 uIdx uIdx, mkc ⟨-1, 3628799⟩, mkc ⟨1, 40319⟩, mk2 4 base (base+1), mk2 2 (base+2)
          (base+3),
       mkc ⟨-1, 719⟩, mk2 4 base (base+4), mk2 2 (base+5) (base+6), mkc ⟨1, 23⟩, mk2 4 base
         (base+7),
       mk2 2 (base+8) (base+9), mkc ⟨-1, 1⟩, mk2 4 base (base+10), mk2 2 (base+11) (base+12),
       mkc ⟨1, 0⟩, mk2 4 base (base+13), mk2 2 (base+14) (base+15)] acc = some (mCos ++ acc) := by
    have r0 : evalLpFunI acc (mk2 4 uIdx uIdx) = some c0 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [hu, h_c0]
    have r1 : evalLpFunI ([c0] ++ acc) (mkc ⟨-1, 3628799⟩) = some c1 := by
      rw [h_c1]
      rfl
    have r2 : evalLpFunI ([c1, c0] ++ acc) (mkc ⟨1, 40319⟩) = some c2 := by
      rw [h_c2]
      rfl
    have r3 : evalLpFunI ([c2, c1, c0] ++ acc) (mk2 4 base (base+1)) = some c3 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+1 = base + [c0].length from rfl, lp_st
        acc rfl c1 [c2] [c0], show base = base + [].length from rfl, lp_st acc rfl c0 [c2, c1] [],
        h_c3]
    have r4 : evalLpFunI ([c3, c2, c1, c0] ++ acc) (mk2 2 (base+2) (base+3)) = some c4 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+2 = base + [c1, c0].length from rfl,
        lp_st acc rfl c2 [c3] _, show base+3 = base + [c2, c1, c0].length from rfl, lp_hd acc rfl c3
        _, h_c4]
    have r5 : evalLpFunI ([c4, c3, c2, c1, c0] ++ acc) (mkc ⟨-1, 719⟩) = some c5 := by
      rw [h_c5]
      rfl
    have r6 : evalLpFunI ([c5, c4, c3, c2, c1, c0] ++ acc) (mk2 4 base (base+4)) = some c6 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+4 = base + [c3, c2, c1, c0].length from
        rfl, lp_st acc rfl c4 [c5] _, show base = base + [].length from rfl, lp_st acc rfl c0 [c5,
        c4, c3, c2, c1] [], h_c6]
    have r7 : evalLpFunI ([c6, c5, c4, c3, c2, c1, c0] ++ acc) (mk2 2 (base+5) (base+6)) = some c7
      := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+5 = base + [c4, c3, c2, c1, c0].length
        from rfl, lp_st acc rfl c5 [c6] _, show base+6 = base + [c5, c4, c3, c2, c1, c0].length from
        rfl, lp_hd acc rfl c6 _, h_c7]
    have r8 : evalLpFunI ([c7, c6, c5, c4, c3, c2, c1, c0] ++ acc) (mkc ⟨1, 23⟩) = some c8 := by
      rw [h_c8]
      rfl
    have r9 : evalLpFunI ([c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc) (mk2 4 base (base+7)) = some
      c9 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+7 = base + [c6, c5, c4, c3, c2, c1,
        c0].length from rfl, lp_st acc rfl c7 [c8] _, show base = base + [].length from rfl, lp_st
        acc rfl c0 [c8, c7, c6, c5, c4, c3, c2, c1] [], h_c9]
    have r10 : evalLpFunI ([c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc) (mk2 2 (base+8)
      (base+9)) = some c10 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+8 = base + [c7, c6, c5, c4, c3, c2, c1,
        c0].length from rfl, lp_st acc rfl c8 [c9] _, show base+9 = base + [c8, c7, c6, c5, c4, c3,
        c2, c1, c0].length from rfl, lp_hd acc rfl c9 _, h_c10]
    have r11 : evalLpFunI ([c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc) (mkc ⟨-1, 1⟩) =
      some c11 := by rw [h_c11]; rfl
    have r12 : evalLpFunI ([c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc) (mk2 4 base
      (base+10)) = some c12 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+10 = base + [c9, c8, c7, c6, c5, c4, c3,
        c2, c1, c0].length from rfl, lp_st acc rfl c10 [c11] _, show base = base + [].length from
        rfl, lp_st acc rfl c0 [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1] [], h_c12]
    have r13 : evalLpFunI ([c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc) (mk2 2
      (base+11) (base+12)) = some c13 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+11 = base + [c10, c9, c8, c7, c6, c5,
        c4, c3, c2, c1, c0].length from rfl, lp_st acc rfl c11 [c12] _, show base+12 = base + [c11,
        c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0].length from rfl, lp_hd acc rfl c12 _, h_c13]
    have r14 : evalLpFunI ([c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc) (mkc
      ⟨1, 0⟩) = some c14 := by rw [h_c14]; rfl
    have r15 : evalLpFunI ([c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc)
      (mk2 4 base (base+13)) = some c15 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+13 = base + [c12, c11, c10, c9, c8, c7,
        c6, c5, c4, c3, c2, c1, c0].length from rfl, lp_st acc rfl c13 [c14] _, show base = base +
        [].length from rfl, lp_st acc rfl c0 [c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
        c2, c1] [], h_c15]
    have r16 : evalLpFunI ([c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++
      acc) (mk2 2 (base+14) (base+15)) = some c16 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+14 = base + [c13, c12, c11, c10, c9, c8,
        c7, c6, c5, c4, c3, c2, c1, c0].length from rfl, lp_st acc rfl c14 [c15] _, show base+15 =
        base + [c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0].length from rfl,
        lp_hd acc rfl c15 _, h_c16]
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 (fold_cons_eq r13 (fold_cons_eq r14
      (fold_cons_eq r15 (fold_cons_eq r16 rfl))))))))))))))))
  refine ⟨mCos, hfoldCos, rfl, ?_, ?_⟩
  · rw [← h_c0]
    exact lp_st acc rfl c0 [c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
      []
  · rw [← hcos]
    exact lp_hd acc rfl c16 _

/-- Compositional fold of `cosSinPolyBlock uIdx acc.length` (31 nodes: `cosPoly10` at `+16`,
`sinPoly9` at `+30`). -/
theorem fold_cosSinPolyBlock (uIdx : Nat) (acc : List ((Fin 6 → ℝ) → ℝ)) (fu : (Fin 6 → ℝ) → ℝ)
    (hu : idxGetG acc uIdx = some fu) (hult : uIdx < acc.length) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (cosSinPolyBlock uIdx acc.length) acc = some (more ++ acc) ∧
      more.length = 31 ∧
      idxGetG (more ++ acc) (acc.length + 16) = some (fun x => cosPoly10 (fu x)) ∧
      idxGetG (more ++ acc) (acc.length + 30) = some (fun x => sinPoly9 (fu x)) := by
  set base := acc.length
  obtain ⟨mCos, hfoldCos, hlenCos, hCosSquare, hcos⟩ := fold_cosPolyPrefix uIdx acc fu hu
  have hc0 : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by norm_num [qrToQ_eq_real]
  have hs9  : (qrToQ ⟨1, 362879⟩ : ℝ) = 1 / 362880 := by norm_num [qrToQ_eq_real]
  have hs7  : (qrToQ ⟨-1, 5039⟩ : ℝ) = -1 / 5040 := by norm_num [qrToQ_eq_real]
  have hs5  : (qrToQ ⟨1, 119⟩ : ℝ) = 1 / 120 := by norm_num [qrToQ_eq_real]
  have hs3  : (qrToQ ⟨-1, 5⟩ : ℝ) = -1 / 6 := by norm_num [qrToQ_eq_real]
  obtain ⟨c17, h_c17⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 362879⟩ : ℝ))
  obtain ⟨c18, h_c18⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨-1, 5039⟩ : ℝ))
  obtain ⟨c19, h_c19⟩ := opaque_fn (fun x => (fun x => fu x * fu x) x * c17 x)
  obtain ⟨c20, h_c20⟩ := opaque_fn (fun x => c18 x + c19 x)
  obtain ⟨c21, h_c21⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 119⟩ : ℝ))
  obtain ⟨c22, h_c22⟩ := opaque_fn (fun x => (fun x => fu x * fu x) x * c20 x)
  obtain ⟨c23, h_c23⟩ := opaque_fn (fun x => c21 x + c22 x)
  obtain ⟨c24, h_c24⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨-1, 5⟩ : ℝ))
  obtain ⟨c25, h_c25⟩ := opaque_fn (fun x => (fun x => fu x * fu x) x * c23 x)
  obtain ⟨c26, h_c26⟩ := opaque_fn (fun x => c24 x + c25 x)
  obtain ⟨c27, h_c27⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ ⟨1, 0⟩ : ℝ))
  obtain ⟨c28, h_c28⟩ := opaque_fn (fun x => (fun x => fu x * fu x) x * c26 x)
  obtain ⟨c29, h_c29⟩ := opaque_fn (fun x => c27 x + c28 x)
  obtain ⟨c30, h_c30⟩ := opaque_fn (fun x => fu x * c29 x)
  have hsin : c30 = fun x => sinPoly9 (fu x) := by
    funext x; unfold sinPoly9
    simp only [h_c30, h_c29, h_c28, h_c27, h_c26, h_c25, h_c24, h_c23, h_c22, h_c21, h_c20, h_c19,
      h_c18, h_c17, hs9, hs7, hs5, hs3, hc0]
  have gu : ∀ m : List ((Fin 6 → ℝ) → ℝ), idxGetG (m ++ acc) uIdx = some fu := fun m => by
    rw [idxGetG_append m acc uIdx hult, hu]
  set mSin := [c30, c29, c28, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c17]
  set accC := mCos ++ acc
  have hlenC : accC.length = base + 17 := by
    simp only [accC, List.length_append, hlenCos, base]
    omega
  have gc0 : ∀ m : List ((Fin 6 → ℝ) → ℝ),
      idxGetG (m ++ accC) base = some (fun x => fu x * fu x) := fun m => by
    rw [idxGetG_append m accC base (by rw [hlenC]; omega)]
    exact hCosSquare
  have guC : ∀ m : List ((Fin 6 → ℝ) → ℝ), idxGetG (m ++ accC) uIdx = some fu := fun m => by
    rw [show m ++ accC = (m ++ mCos) ++ acc by simp [accC, List.append_assoc]]; exact gu _
  have hfoldSin : FoldI evalLpFunI
      [mkc ⟨1, 362879⟩, mkc ⟨-1, 5039⟩, mk2 4 base (base+17), mk2 2 (base+18) (base+19),
       mkc ⟨1, 119⟩, mk2 4 base (base+20), mk2 2 (base+21) (base+22), mkc ⟨-1, 5⟩,
       mk2 4 base (base+23), mk2 2 (base+24) (base+25), mkc ⟨1, 0⟩, mk2 4 base (base+26),
       mk2 2 (base+27) (base+28), mk2 4 uIdx (base+29)] accC = some (mSin ++ accC) := by
    have s17 : evalLpFunI accC (mkc ⟨1, 362879⟩) = some c17 := by
      rw [h_c17]
      rfl
    have s18 : evalLpFunI ([c17] ++ accC) (mkc ⟨-1, 5039⟩) = some c18 := by
      rw [h_c18]
      rfl
    have s19 : evalLpFunI ([c18, c17] ++ accC) (mk2 4 base (base+17)) = some c19 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [gc0 _, show base+17 = base + 17 + [].length from
        rfl, lp_st accC hlenC c17 [c18] [], h_c19]
    have s20 : evalLpFunI ([c19, c18, c17] ++ accC) (mk2 2 (base+18) (base+19)) = some c20 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+18 = base + 17 + [c17].length from rfl,
        lp_st accC hlenC c18 [c19] _, show base+19 = base + 17 + [c18, c17].length from rfl, lp_hd
        accC hlenC c19 _, h_c20]
    have s21 : evalLpFunI ([c20, c19, c18, c17] ++ accC) (mkc ⟨1, 119⟩) = some c21 := by
      rw [h_c21]
      rfl
    have s22 : evalLpFunI ([c21, c20, c19, c18, c17] ++ accC) (mk2 4 base (base+20)) = some c22 :=
      by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [gc0 _, show base+20 = base + 17 + [c19, c18,
        c17].length from rfl, lp_st accC hlenC c20 [c21] _, h_c22]
    have s23 : evalLpFunI ([c22, c21, c20, c19, c18, c17] ++ accC) (mk2 2 (base+21) (base+22)) =
      some c23 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+21 = base + 17 + [c20, c19, c18,
        c17].length from rfl, lp_st accC hlenC c21 [c22] _, show base+22 = base + 17 + [c21, c20,
        c19, c18, c17].length from rfl, lp_hd accC hlenC c22 _, h_c23]
    have s24 : evalLpFunI ([c23, c22, c21, c20, c19, c18, c17] ++ accC) (mkc ⟨-1, 5⟩) =
        some c24 := by
      rw [h_c24]
      rfl
    have s25 : evalLpFunI ([c24, c23, c22, c21, c20, c19, c18, c17] ++ accC) (mk2 4 base (base+23))
      = some c25 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [gc0 _, show base+23 = base + 17 + [c22, c21, c20,
        c19, c18, c17].length from rfl, lp_st accC hlenC c23 [c24] _, h_c25]
    have s26 : evalLpFunI ([c25, c24, c23, c22, c21, c20, c19, c18, c17] ++ accC) (mk2 2 (base+24)
      (base+25)) = some c26 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+24 = base + 17 + [c23, c22, c21, c20,
        c19, c18, c17].length from rfl, lp_st accC hlenC c24 [c25] _, show base+25 = base + 17 +
        [c24, c23, c22, c21, c20, c19, c18, c17].length from rfl, lp_hd accC hlenC c25 _, h_c26]
    have s27 : evalLpFunI ([c26, c25, c24, c23, c22, c21, c20, c19, c18, c17] ++ accC) (mkc ⟨1, 0⟩)
      = some c27 := by rw [h_c27]; rfl
    have s28 : evalLpFunI ([c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c17] ++ accC) (mk2 4
      base (base+26)) = some c28 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [gc0 _, show base+26 = base + 17 + [c25, c24, c23,
        c22, c21, c20, c19, c18, c17].length from rfl, lp_st accC hlenC c26 [c27] _, h_c28]
    have s29 : evalLpFunI ([c28, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c17] ++ accC)
      (mk2 2 (base+27) (base+28)) = some c29 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+27 = base + 17 + [c26, c25, c24, c23,
        c22, c21, c20, c19, c18, c17].length from rfl, lp_st accC hlenC c27 [c28] _, show base+28 =
        base + 17 + [c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c17].length from rfl, lp_hd
        accC hlenC c28 _, h_c29]
    have s30 : evalLpFunI ([c29, c28, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c17] ++
      accC) (mk2 4 uIdx (base+29)) = some c30 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [guC _, show base+29 = base + 17 + [c28, c27, c26,
        c25, c24, c23, c22, c21, c20, c19, c18, c17].length from rfl, lp_hd accC hlenC c29 _, h_c30]
    exact fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19 (fold_cons_eq s20 (fold_cons_eq s21
      (fold_cons_eq s22 (fold_cons_eq s23 (fold_cons_eq s24 (fold_cons_eq s25 (fold_cons_eq s26
      (fold_cons_eq s27 (fold_cons_eq s28 (fold_cons_eq s29 (fold_cons_eq s30 rfl)))))))))))))
  refine ⟨mSin ++ mCos, ?_, by simp [mSin, hlenCos], ?_, ?_⟩
  · have hall := fold_append_chain hfoldCos hfoldSin
    unfold cosSinPolyBlock; simpa [List.append_assoc] using hall
  · rw [List.append_assoc, idxGetG_append mSin accC (base + 16) (by rw [hlenC]; omega)]
    exact hcos
  · rw [List.append_assoc, ← hsin, show base + 30 = base + 17 + [c29, c28, c27, c26, c25, c24, c23,
    c22, c21, c20, c19, c18, c17].length from by simp [List.length_cons]]
    exact lp_hd accC hlenC c30 _

/-- Compositional fold of `deltaFromABlock` (15 nodes). -/
theorem fold_deltaFromABlock (x1 x2 x3 a1 a2 a3 : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    (X1 X2 X3 A1 A2 A3 : (Fin 6 → ℝ) → ℝ) (hinv : LpPreludeInv acc)
    (hx1 : idxGetG acc x1 = some X1) (hx1l : x1 < acc.length)
    (hx2 : idxGetG acc x2 = some X2) (hx2l : x2 < acc.length)
    (hx3 : idxGetG acc x3 = some X3) (hx3l : x3 < acc.length)
    (ha1 : idxGetG acc a1 = some A1) (ha1l : a1 < acc.length)
    (ha2 : idxGetG acc a2 = some A2) (ha2l : a2 < acc.length)
    (ha3 : idxGetG acc a3 = some A3) (ha3l : a3 < acc.length) :
    ∃ (fDel : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (deltaFromABlock x1 x2 x3 a1 a2 a3 acc.length) acc = some (fDel :: more ++
        acc) ∧
      more.length = 14 ∧
      (∀ x, fDel x = X1 x * 4 * (X2 x * X3 x) - X1 x * (A1 x * A1 x) - X2 x * (A2 x * A2 x) -
        X3 x * (A3 x * A3 x) + (A1 x * A2 x) * A3 x) := by
  set base := acc.length
  have h24 : 24 ≤ base := hinv.hlen
  obtain ⟨d0, h_d0⟩ := opaque_fn (fun x => X1 x * 4)
  obtain ⟨d1, h_d1⟩ := opaque_fn (fun x => X2 x * X3 x)
  obtain ⟨d2, h_d2⟩ := opaque_fn (fun x => d0 x * d1 x)
  obtain ⟨d3, h_d3⟩ := opaque_fn (fun x => A1 x * A1 x)
  obtain ⟨d4, h_d4⟩ := opaque_fn (fun x => X1 x * d3 x)
  obtain ⟨d5, h_d5⟩ := opaque_fn (fun x => d2 x - d4 x)
  obtain ⟨d6, h_d6⟩ := opaque_fn (fun x => A2 x * A2 x)
  obtain ⟨d7, h_d7⟩ := opaque_fn (fun x => X2 x * d6 x)
  obtain ⟨d8, h_d8⟩ := opaque_fn (fun x => d5 x - d7 x)
  obtain ⟨d9, h_d9⟩ := opaque_fn (fun x => A3 x * A3 x)
  obtain ⟨d10, h_d10⟩ := opaque_fn (fun x => X3 x * d9 x)
  obtain ⟨d11, h_d11⟩ := opaque_fn (fun x => d8 x - d10 x)
  obtain ⟨d12, h_d12⟩ := opaque_fn (fun x => A1 x * A2 x)
  obtain ⟨d13, h_d13⟩ := opaque_fn (fun x => d12 x * A3 x)
  obtain ⟨d14, h_d14⟩ := opaque_fn (fun x => d11 x + d13 x)
  have g1 : ∀ m, idxGetG (m ++ acc) x1 = some X1 := fun m => by rw [idxGetG_append m acc x1 hx1l,
    hx1]
  have g2 : ∀ m, idxGetG (m ++ acc) x2 = some X2 := fun m => by rw [idxGetG_append m acc x2 hx2l,
    hx2]
  have g3 : ∀ m, idxGetG (m ++ acc) x3 = some X3 := fun m => by rw [idxGetG_append m acc x3 hx3l,
    hx3]
  have ga1 : ∀ m, idxGetG (m ++ acc) a1 = some A1 := fun m => by rw [idxGetG_append m acc a1 ha1l,
    ha1]
  have ga2 : ∀ m, idxGetG (m ++ acc) a2 = some A2 := fun m => by rw [idxGetG_append m acc a2 ha2l,
    ha2]
  have ga3 : ∀ m, idxGetG (m ++ acc) a3 = some A3 := fun m => by rw [idxGetG_append m acc a3 ha3l,
    ha3]
  have r0 : evalLpFunI acc (mk2 4 x1 16) = some d0 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw
    [hx1, hinv.hc4, h_d0]
  have r1 : evalLpFunI ([d0] ++ acc) (mk2 4 x2 x3) = some d1 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [g2 _, g3 _, h_d1]
  have r2 : evalLpFunI ([d1, d0] ++ acc) (mk2 4 base (base+1)) = some d2 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+1 = base + [d0].length from rfl, lp_hd acc
      rfl d1 _, show base = base + [].length from rfl, lp_st acc rfl d0 [d1] [], h_d2]
  have r3 : evalLpFunI ([d2, d1, d0] ++ acc) (mk2 4 a1 a1) = some d3 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [ga1 _, h_d3]
  have r4 : evalLpFunI ([d3, d2, d1, d0] ++ acc) (mk2 4 x1 (base+3)) = some d4 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [g1 _, show base+3 = base + [d2, d1, d0].length from
      rfl, lp_hd acc rfl d3 _, h_d4]
  have r5 : evalLpFunI ([d4, d3, d2, d1, d0] ++ acc) (mk2 3 (base+2) (base+4)) = some d5 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+2 = base + [d1, d0].length from rfl, lp_st
      acc rfl d2 [d4, d3] _, show base+4 = base + [d3, d2, d1, d0].length from rfl, lp_hd acc rfl d4
      _, h_d5]
  have r6 : evalLpFunI ([d5, d4, d3, d2, d1, d0] ++ acc) (mk2 4 a2 a2) = some d6 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [ga2 _, h_d6]
  have r7 : evalLpFunI ([d6, d5, d4, d3, d2, d1, d0] ++ acc) (mk2 4 x2 (base+6)) = some d7 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [g2 _, show base+6 = base + [d5, d4, d3, d2, d1,
      d0].length from rfl, lp_hd acc rfl d6 _, h_d7]
  have r8 : evalLpFunI ([d7, d6, d5, d4, d3, d2, d1, d0] ++ acc) (mk2 3 (base+5) (base+7)) = some d8
    := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+5 = base + [d4, d3, d2, d1, d0].length
      from rfl, lp_st acc rfl d5 [d7, d6] _, show base+7 = base + [d6, d5, d4, d3, d2, d1,
      d0].length from rfl, lp_hd acc rfl d7 _, h_d8]
  have r9 : evalLpFunI ([d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ acc) (mk2 4 a3 a3) = some d9 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [ga3 _, h_d9]
  have r10 : evalLpFunI ([d9, d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ acc) (mk2 4 x3 (base+9)) = some
    d10 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [g3 _, show base+9 = base + [d8, d7, d6, d5, d4, d3,
      d2, d1, d0].length from rfl, lp_hd acc rfl d9 _, h_d10]
  have r11 : evalLpFunI ([d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ acc) (mk2 3 (base+8)
    (base+10)) = some d11 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+8 = base + [d7, d6, d5, d4, d3, d2, d1,
      d0].length from rfl, lp_st acc rfl d8 [d10, d9] _, show base+10 = base + [d9, d8, d7, d6, d5,
      d4, d3, d2, d1, d0].length from rfl, lp_hd acc rfl d10 _, h_d11]
  have r12 : evalLpFunI ([d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ acc) (mk2 4 a1 a2) =
    some d12 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [ga1 _, ga2 _, h_d12]
  have r13 : evalLpFunI ([d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ acc) (mk2 4
    (base+12) a3) = some d13 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+12 = base + [d11, d10, d9, d8, d7, d6, d5,
      d4, d3, d2, d1, d0].length from rfl, lp_hd acc rfl d12 _, ga3 _, h_d13]
  have r14 : evalLpFunI ([d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ acc) (mk2 2
    (base+11) (base+13)) = some d14 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+11 = base + [d10, d9, d8, d7, d6, d5, d4,
      d3, d2, d1, d0].length from rfl, lp_st acc rfl d11 [d13, d12] _, show base+13 = base + [d12,
      d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0].length from rfl, lp_hd acc rfl d13 _, h_d14]
  refine ⟨d14, [d13, d12, d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0], ?_, rfl, fun x => ?_⟩
  · exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 (fold_cons_eq r13 (fold_cons_eq r14
        rfl))))))))))))))
  · simp only [h_d14, h_d13, h_d12, h_d11, h_d10, h_d9, h_d8, h_d7, h_d6, h_d5, h_d4, h_d3, h_d2,
    h_d1, h_d0]

/-- Generalized compositional fold of `d4Block` for arbitrary input node indices (used by
`mkSimplexConcNodes`). -/
theorem fold_d4Block_gen (ix1 ix2 ix3 ix4 ix5 ix6 idxS : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    (F1 F2 F3 F4 F5 F6 FS : (Fin 6 → ℝ) → ℝ) (hinv : LpPreludeInv acc)
    (h1 : idxGetG acc ix1 = some F1) (h1l : ix1 < acc.length)
    (h2 : idxGetG acc ix2 = some F2) (h2l : ix2 < acc.length)
    (h3 : idxGetG acc ix3 = some F3) (_h3l : ix3 < acc.length)
    (h4 : idxGetG acc ix4 = some F4) (h4l : ix4 < acc.length)
    (h5 : idxGetG acc ix5 = some F5) (_h5l : ix5 < acc.length)
    (h6 : idxGetG acc ix6 = some F6) (h6l : ix6 < acc.length)
    (hS : idxGetG acc idxS = some FS) (hSl : idxS < acc.length)
    (hsum : ∀ x, F1 x + F2 x + F3 x + F4 x + F5 x + F6 x = FS x) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (d4Block ix1 ix2 ix3 ix4 ix5 ix6 idxS acc.length) acc =
        some ((fun x => deltaX4 (F1 x) (F2 x) (F3 x) (F4 x) (F5 x) (F6 x)) :: more ++ acc) ∧
      more.length = 8 := by
  set base := acc.length
  have h24 : 24 ≤ base := hinv.hlen
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => F5 x - F3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => F2 x - F6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => F4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => F1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => FS x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => F1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  have hn8 : n8 = fun x => deltaX4 (F1 x) (F2 x) (F3 x) (F4 x) (F5 x) (F6 x) := by
    funext x; simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hsum x]; unfold deltaX4; ring
  have s0 : evalLpFunI acc (mk2 3 ix5 ix3) = some n0 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [h5, h3]
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 ix2 ix6) = some n1 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_append [n0] acc ix2 h2l, h2, idxGetG_append
      [n0] acc ix6 h6l, h6]
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base+1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+1 = base + [n0].length from rfl,
      get_head_lp n1 [n0] acc, show base = base + [].length from rfl, get_in_m_lp [n1] [] acc n0]
  have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 ix4 15) = some n3 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_append _ acc ix4 h4l, h4, idxGetG_append _
      acc 15 (by omega), hinv.hc3]
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 ix1 14) = some n4 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_append _ acc ix1 h1l, h1, idxGetG_append _
      acc 14 (by omega), hinv.hc2]
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 idxS (base+4)) = some n5 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_append _ acc idxS hSl, hS, show base+4 =
      base + [n3, n2, n1, n0].length from rfl, get_head_lp n4 _ acc]
  have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base+5) (base+3)) = some n6 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+5 = base + [n4, n3, n2, n1, n0].length
      from rfl, get_head_lp n5 _ acc, show base+3 = base + [n2, n1, n0].length from rfl, get_in_m_lp
      [n5, n4] [n2, n1, n0] acc n3]
  have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 ix1 (base+6)) = some n7 := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_append _ acc ix1 h1l, h1, show base+6 = base
      + [n5, n4, n3, n2, n1, n0].length from rfl, get_head_lp n6 _ acc]
  have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base+2) (base+7)) = some n8
    := by
    simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+2 = base + [n1, n0].length from rfl,
      get_in_m_lp [n7, n6, n5, n4, n3] [n1, n0] acc n2, show base+7 = base + [n6, n5, n4, n3, n2,
      n1, n0].length from rfl, get_head_lp n7 _ acc]
  refine ⟨[n7, n6, n5, n4, n3, n2, n1, n0], ?_, rfl⟩
  rw [← hn8]
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
    (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 rfl))))))))

/-- Invariant after folding `lpPreludeNodes ++ (mMpBlock slot aDih).nodes`. -/
structure MMpInv (i1 i2 i3 i4 i5 i6 : Fin 6) (e1 e2 e3 : (Fin 6 → ℝ) → ℝ)
    (m : MMpLayout) (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop extends LpPreludeInv acc where
  hlenM : acc.length = m.nextBase
  ha1 : idxGetG acc m.a1 = some (fun x => x i2 * x i2 + x i3 * x i3 - x i4 * x i4)
  ha2 : idxGetG acc m.a2 = some (fun x => x i1 * x i1 + x i3 * x i3 - x i5 * x i5)
  ha3 : idxGetG acc m.a3 = some (fun x => x i1 * x i1 + x i2 * x i2 - x i6 * x i6)
  hS : idxGetG acc m.idxS = some sumX
  hd42 : idxGetG acc m.d42 = some (fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5
    * x i5) (x i6 * x i6) (x i4 * x i4))
  hd43 : idxGetG acc m.d43 = some (fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6
    * x i6) (x i4 * x i4) (x i5 * x i5))
  hu : idxGetG acc m.u = some (fun x => 4 * ((x i2 * x i2) * (x i3 * x i3)) - (x i2 * x i2 + x i3 *
    x i3 - x i4 * x i4) * (x i2 * x i2 + x i3 * x i3 - x i4 * x i4))
  hup : idxGetG acc m.up = some (fun x => 2 * (x i2 * x i2 + x i3 * x i3 - x i4 * x i4))
  hM : idxGetG acc m.idxM = some (fun x => mPolyCore (e1 x) (e2 x) (e3 x) (x i1) (x i2) (x i3) (x
    i4) (x i5) (x i6))
  hMp : idxGetG acc m.idxMp = some (fun x => mpPolyCore (e1 x) (e2 x) (e3 x) (x i1) (x i2) (x i3) (x
    i4) (x i5) (x i6))

private theorem fold_bHead_d4_u_rho_hfH (i1 i2 i3 i4 i5 i6 : Fin 6)
    :
    let x1 : ℕ := 6 + ↑i1
    let x2 : ℕ := 6 + ↑i2
    let x3 : ℕ := 6 + ↑i3
    let x4 : ℕ := 6 + ↑i4
    let x5 : ℕ := 6 + ↑i5
    let x6 : ℕ := 6 + ↑i6
    let bHead : List (OxI.NNode 6) := [mk2 2 x2 x3, mk2 3 24 x4, mk2 2 x1 x3, mk2 3 26 x5, mk2 2
      x1 x2, mk2 3 28 x6,
        mk2 2 x1 x2, mk2 2 30 x3, mk2 2 x4 x5, mk2 2 32 x6, mk2 2 31 33]
    ∀ (acc0 : List ((Fin 6 → ℝ) → ℝ)),
    ∀ (_hl0 : acc0.length = 24),
    ∀ (_hinv0 : LpPreludeInv acc0),
    let X1 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i1 * x i1
    let X2 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i2 * x i2
    let X3 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i3 * x i3
    let X4 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i4 * x i4
    let X5 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i5 * x i5
    let X6 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i6 * x i6
    let n24 : (Fin 6 → ℝ) → ℝ := fun x ↦ X2 x + X3 x
    let n25 : (Fin 6 → ℝ) → ℝ := fun x ↦ n24 x - X4 x
    let n26 : (Fin 6 → ℝ) → ℝ := fun x ↦ X1 x + X3 x
    let n27 : (Fin 6 → ℝ) → ℝ := fun x ↦ n26 x - X5 x
    let n28 : (Fin 6 → ℝ) → ℝ := fun x ↦ X1 x + X2 x
    let n29 : (Fin 6 → ℝ) → ℝ := fun x ↦ n28 x - X6 x
    let n31 : (Fin 6 → ℝ) → ℝ := fun x ↦ n28 x + X3 x
    let n32 : (Fin 6 → ℝ) → ℝ := fun x ↦ X4 x + X5 x
    let n33 : (Fin 6 → ℝ) → ℝ := fun x ↦ n32 x + X6 x
    let n34 : (Fin 6 → ℝ) → ℝ := fun x ↦ n31 x + n33 x
    ∀ (_hn34 : n34 = sumX),
    let mH : List ((Fin 6 → ℝ) → ℝ) := [sumX, n33, n32, n31, n28, n29, n28, n27, n26, n25, n24]
    FoldI evalLpFunI bHead acc0 = some (mH ++ acc0) := by
  intro x1 x2 x3 x4 x5 x6 bHead acc0 hl0 hinv0 X1 X2 X3 X4 X5 X6 n24 n25 n26 n27 n28 n29 n31 n32
    n33 n34 hn34 mH
  have gx : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6), idxGetG (m ++ acc0) (6 + j.val) = some
    (fun x => x j * x j) :=
    fun m j => by rw [idxGetG_append m acc0 (6 + j.val) (by rw [hl0]; omega)]; exact hinv0.hx j
  have r0 : evalLpFunI acc0 (mk2 2 x2 x3) = some n24 := by
    simp only [evalLpFunI, evalLpFun, mk2, x2, x3]
    rw [hinv0.hx i2, hinv0.hx i3]
  have r1 : evalLpFunI ([n24] ++ acc0) (mk2 3 24 x4) = some n25 := by
    simp only [evalLpFunI, evalLpFun, mk2, x4]
    rw [show (24:Nat) = 24 + [].length from rfl, lp_hd acc0 hl0 n24 [], gx _ i4]
  have r2 : evalLpFunI ([n25, n24] ++ acc0) (mk2 2 x1 x3) = some n26 := by
    simp only [evalLpFunI, evalLpFun, mk2, x1, x3]
    rw [gx _ i1, gx _ i3]
  have r3 : evalLpFunI ([n26, n25, n24] ++ acc0) (mk2 3 26 x5) = some n27 := by
    simp only [evalLpFunI, evalLpFun, mk2, x5]
    rw [show (26:Nat) = 24 + [n25, n24].length from rfl, lp_hd
    acc0 hl0 n26 _, gx _ i5]
  have r4 : evalLpFunI ([n27, n26, n25, n24] ++ acc0) (mk2 2 x1 x2) = some n28 := by
    simp only [evalLpFunI, evalLpFun, mk2, x1, x2]
    rw [gx _ i1, gx _ i2]
  have r5 : evalLpFunI ([n28, n27, n26, n25, n24] ++ acc0) (mk2 3 28 x6) = some n29 := by
    simp only [evalLpFunI, evalLpFun, mk2, x6]
    rw [show (28:Nat) = 24 + [n27, n26, n25, n24].length
    from rfl, lp_hd acc0 hl0 n28 _, gx _ i6]
  have r6 : evalLpFunI ([n29, n28, n27, n26, n25, n24] ++ acc0)
      (mk2 2 x1 x2) = some n28 := by
    simp only [evalLpFunI, evalLpFun, mk2, x1, x2]; rw [gx _ i1, gx _ i2]
  have r7 : evalLpFunI ([n28, n29, n28, n27, n26, n25, n24] ++ acc0)
      (mk2 2 30 x3) = some n31 := by
    simp only [evalLpFunI, evalLpFun, mk2, x3]
    rw [show (30:Nat) = 24 + [n29, n28, n27, n26,
    n25, n24].length from rfl, lp_hd acc0 hl0 n28 _, gx _ i3]
  have r8 : evalLpFunI ([n31, n28, n29, n28, n27, n26, n25, n24] ++ acc0)
      (mk2 2 x4 x5) = some n32 := by
    simp only [evalLpFunI, evalLpFun, mk2, x4, x5]
    rw [gx _ i4, gx _ i5]
  have r9 : evalLpFunI ([n32, n31, n28, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 2 32 x6) =
    some n33 := by simp only [evalLpFunI, evalLpFun, mk2, x6]; rw [show (32:Nat) = 24 + [n31, n28,
    n29, n28, n27, n26, n25, n24].length from rfl, lp_hd acc0 hl0 n32 _, gx _ i6]
  have r10 : evalLpFunI ([n33, n32, n31, n28, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 2 31 33)
    = some sumX := by
    rw [← hn34]; simp only [evalLpFunI, evalLpFun, mk2]
    rw [show (31:Nat) = 24 + [n28, n29, n28, n27, n26, n25, n24].length from rfl, lp_st acc0 hl0
      n31 [n33, n32] _,
        show (33:Nat) = 24 + [n32, n31, n28, n29, n28, n27, n26, n25, n24].length from rfl, lp_hd
          acc0 hl0 n33 _]
  exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
    (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 rfl))))))))))

private theorem fold_bHead_d4_u_rho (i1 i2 i3 i4 i5 i6 : Fin 6)
    (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 +
      x i6 * x i6 = sumX x) :
    let x1 := 6 + i1.val; let x2 := 6 + i2.val; let x3 := 6 + i3.val
    let x4 := 6 + i4.val; let x5 := 6 + i5.val; let x6 := 6 + i6.val
    let bHead : List (OxI.NNode 6) := [
      mk2 2 x2 x3, mk2 3 24 x4, mk2 2 x1 x3, mk2 3 26 x5, mk2 2 x1 x2, mk2 3 28 x6,
      mk2 2 x1 x2, mk2 2 30 x3, mk2 2 x4 x5, mk2 2 32 x6, mk2 2 31 33]
    let bd42 := d4Block x2 x3 x1 x5 x6 x4 34 35
    let bd43 := d4Block x3 x1 x2 x6 x4 x5 34 44
    let bU : List (OxI.NNode 6) := [mk2 4 x2 x3, mk2 4 16 53, mk2 4 25 25, mk2 3 54 55, mk2 4 14 25]
    let br1 := rhoBlock i1.val 58
    let br2 := rhoBlock i2.val 61
    let br3 := rhoBlock i3.val 64
    ∃ acc : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (lpPreludeNodes ++ bHead ++ bd42 ++ bd43 ++ bU ++ br1 ++ br2 ++ br3) [] =
        some acc ∧
      acc.length = 67 ∧ LpPreludeInv acc ∧
      idxGetG acc 25 = some (fun x => x i2 * x i2 + x i3 * x i3 - x i4 * x i4) ∧
      idxGetG acc 27 = some (fun x => x i1 * x i1 + x i3 * x i3 - x i5 * x i5) ∧
      idxGetG acc 29 = some (fun x => x i1 * x i1 + x i2 * x i2 - x i6 * x i6) ∧
      idxGetG acc 34 = some sumX ∧
      idxGetG acc 43 = some (fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 * x
        i5) (x i6 * x i6) (x i4 * x i4)) ∧
      idxGetG acc 52 = some (fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 * x
        i6) (x i4 * x i4) (x i5 * x i5)) ∧
      idxGetG acc 56 = some (fun x => 4 * ((x i2 * x i2) * (x i3 * x i3)) - (x i2 * x i2 + x i3 * x
        i3 - x i4 * x i4) * (x i2 * x i2 + x i3 * x i3 - x i4 * x i4)) ∧
      idxGetG acc 57 = some (fun x => 2 * (x i2 * x i2 + x i3 * x i3 - x i4 * x i4)) ∧
      idxGetG acc 60 = some (fun x => rho (x i1)) ∧
      idxGetG acc 63 = some (fun x => rho (x i2)) ∧
      idxGetG acc 66 = some (fun x => rho (x i3)) := by
  intro x1 x2 x3 x4 x5 x6 bHead bd42 bd43 bU br1 br2 br3
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x i3 * x i3
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x i6 * x i6
  set n24 : (Fin 6 → ℝ) → ℝ := fun x => X2 x + X3 x
  set n25 : (Fin 6 → ℝ) → ℝ := fun x => n24 x - X4 x
  set n26 : (Fin 6 → ℝ) → ℝ := fun x => X1 x + X3 x
  set n27 : (Fin 6 → ℝ) → ℝ := fun x => n26 x - X5 x
  set n28 : (Fin 6 → ℝ) → ℝ := fun x => X1 x + X2 x
  set n29 : (Fin 6 → ℝ) → ℝ := fun x => n28 x - X6 x
  set n31 : (Fin 6 → ℝ) → ℝ := fun x => n28 x + X3 x
  set n32 : (Fin 6 → ℝ) → ℝ := fun x => X4 x + X5 x
  set n33 : (Fin 6 → ℝ) → ℝ := fun x => n32 x + X6 x
  set n34 : (Fin 6 → ℝ) → ℝ := fun x => n31 x + n33 x
  have hn34 : n34 = sumX := by
    funext x
    rw [← hpermS x]
    simp only [n34, n33, n32, n31, n28, X1, X2, X3, X4, X5, X6]
    ring
  set mH := [sumX, n33, n32, n31, n28, n29, n28, n27, n26, n25, n24]
  have hfH : FoldI evalLpFunI bHead acc0 = some (mH ++ acc0) := by
    exact fold_bHead_d4_u_rho_hfH i1 i2 i3 i4 i5 i6 acc0 hl0 hinv0 hn34
  set accH := mH ++ acc0
  have hinvH : LpPreludeInv accH := hinv0.append mH
  have hlH : accH.length = 35 := by simp [accH, mH, hl0]
  have hg25H : idxGetG accH 25 = some n25 := by
    rw [show (25:Nat) = acc0.length + [n24].length from by simp [hl0]]
    exact get_in_m_lp [sumX, n33, n32, n31, n28, n29, n28, n27, n26] [n24] acc0 n25
  have hg27H : idxGetG accH 27 = some n27 := by
    rw [show (27:Nat) = acc0.length + [n26, n25, n24].length from by simp [hl0]]
    exact get_in_m_lp [sumX, n33, n32, n31, n28, n29, n28] _ acc0 n27
  have hg29H : idxGetG accH 29 = some n29 := by
    rw [show (29:Nat) = acc0.length + [n28, n27, n26, n25, n24].length from by simp [hl0]]
    exact get_in_m_lp [sumX, n33, n32, n31, n28] _ acc0 n29
  have hg34H : idxGetG accH 34 = some sumX := by
    rw [show (34 : Nat) = acc0.length +
      [n33, n32, n31, n28, n29, n28, n27, n26, n25, n24].length by simp [hl0]]
    exact get_head_lp sumX _ acc0 -- bd42 (35..43)
  obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block i2 i3 i1 i5 i6 i4 34 accH hinvH hg34H (by omega)
    (fun x => by rw [← hpermS x]; ring)
  rw [hlH] at hfd42
  set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 * x
    i5) (x i6 * x i6) (x i4 * x i4)
  set acc42 := (fd42 :: md42) ++ accH
  have hinv42 : LpPreludeInv acc42 := hinvH.append (fd42 :: md42)
  have hl42 : acc42.length = 44 := by simp [acc42, hld42, hlH]
  have hg34_42 : idxGetG acc42 34 = some sumX := by rw [idxGetG_append _ accH 34 (by omega), hg34H]
  -- bd43 (44..52)
  obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block i3 i1 i2 i6 i4 i5 34 acc42 hinv42 hg34_42 (by omega)
    (fun x => by rw [← hpermS x]; ring)
  rw [hl42] at hfd43
  set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 * x
    i6) (x i4 * x i4) (x i5 * x i5)
  set acc43 := (fd43 :: md43) ++ acc42
  have hinv43 : LpPreludeInv acc43 := hinv42.append (fd43 :: md43)
  have hl43 : acc43.length = 53 := by simp [acc43, hld43, hl42]
  have hg25_43 : idxGetG acc43 25 = some n25 := by
    rw [show acc43 = ((fd43 :: md43) ++ (fd42 :: md42)) ++ accH by simp [acc43, acc42,
      List.append_assoc],
        idxGetG_append _ accH 25 (by omega), hg25H]
  -- bU (53..57)
  set n53 : (Fin 6 → ℝ) → ℝ := fun x => X2 x * X3 x
  set n54 : (Fin 6 → ℝ) → ℝ := fun x => 4 * n53 x
  set n55 : (Fin 6 → ℝ) → ℝ := fun x => n25 x * n25 x
  set n56 : (Fin 6 → ℝ) → ℝ := fun x => n54 x - n55 x
  set n57 : (Fin 6 → ℝ) → ℝ := fun x => 2 * n25 x
  set mU := [n57, n56, n55, n54, n53]
  have hfU : FoldI evalLpFunI bU acc43 = some (mU ++ acc43) := by
    have go : ∀ m idx, idx < 53 → idxGetG (m ++ acc43) idx = idxGetG acc43 idx := fun m idx hi =>
      idxGetG_append m acc43 idx (by omega)
    have u0 : evalLpFunI acc43 (mk2 4 x2 x3) = some n53 := by
      simp only [evalLpFunI, evalLpFun, mk2, x2, x3]
      rw [hinv43.hx i2, hinv43.hx i3]
    have u1 : evalLpFunI ([n53] ++ acc43) (mk2 4 16 53) = some n54 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ 16 (by omega), hinv43.hc4, show (53:Nat) = 53 + [].length from rfl, lp_hd acc43 hl43
        n53 []]
    have u2 : evalLpFunI ([n54, n53] ++ acc43) (mk2 4 25 25) = some n55 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ 25 (by omega), hg25_43]
    have u3 : evalLpFunI ([n55, n54, n53] ++ acc43) (mk2 3 54 55) = some n56 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show (54:Nat) = 53 + [n53].length from rfl, lp_st acc43 hl43 n54 [n55] _, show (55:Nat) =
        53 + [n54, n53].length from rfl, lp_hd acc43 hl43 n55 _]
    have u4 : evalLpFunI ([n56, n55, n54, n53] ++ acc43) (mk2 4 14 25) = some n57 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 14 (by omega), hinv43.hc2, go _ 25 (by
        omega), hg25_43]
    exact fold_cons_eq u0 (fold_cons_eq u1 (fold_cons_eq u2 (fold_cons_eq u3 (fold_cons_eq u4
      rfl))))
  set accU := mU ++ acc43
  have hinvU : LpPreludeInv accU := hinv43.append mU
  have hlU : accU.length = 58 := by simp [accU, mU, hl43]
  -- br1, br2, br3 (58..66)
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock i1 accU hinvU; rw [hlU] at hfr1
  set accR1 := ((fun x => rho (x i1)) :: mr1) ++ accU
  have hinvR1 : LpPreludeInv accR1 := hinvU.append _
  have hlR1 : accR1.length = 61 := by simp [accR1, hlr1, hlU]
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock i2 accR1 hinvR1; rw [hlR1] at hfr2
  set accR2 := ((fun x => rho (x i2)) :: mr2) ++ accR1
  have hinvR2 : LpPreludeInv accR2 := hinvR1.append _
  have hlR2 : accR2.length = 64 := by simp [accR2, hlr2, hlR1]
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock i3 accR2 hinvR2; rw [hlR2] at hfr3
  set accR3 := ((fun x => rho (x i3)) :: mr3) ++ accR2
  have hlR3 : accR3.length = 67 := by simp [accR3, hlr3, hlR2]
  have hprefH : ∀ idx, idx < 35 → idxGetG accR3 idx = idxGetG accH idx := fun idx hi => by
    have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
        ((fun x => rho (x i1)) :: mr1) ++ mU ++ (fd43 :: md43) ++ (fd42 :: md42)) ++ accH := by
      simp [accR3, accR2, accR1, accU, acc43, acc42, List.append_assoc]
    rw [hm, idxGetG_append _ accH idx (by omega)]
  refine ⟨accR3, ?_, hlR3, hinvR2.append _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain hf0 hfH) hfd42) hfd43) hfU) hfr1)
        hfr2) hfr3
    simp only [List.append_assoc] at hall ⊢; exact hall
  · rw [hprefH 25 (by omega), hg25H]
  · rw [hprefH 27 (by omega), hg27H]
  · rw [hprefH 29 (by omega), hg29H]
  · rw [hprefH 34 (by omega), hg34H]
  · have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
        ((fun x => rho (x i1)) :: mr1) ++ mU ++ (fd43 :: md43)) ++ acc42 := by
      simp [accR3, accR2, accR1, accU, acc43, List.append_assoc]
    rw [hm, idxGetG_append _ acc42 43 (by omega), show (43:Nat) = accH.length + md42.length from by
      simp [hlH, hld42]]
    exact get_head_lp fd42 md42 accH
  · have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
        ((fun x => rho (x i1)) :: mr1) ++ mU) ++ acc43 := by
      simp [accR3, accR2, accR1, accU, List.append_assoc]
    rw [hm, idxGetG_append _ acc43 52 (by omega), show (52:Nat) = acc42.length + md43.length from by
      simp [hl42, hld43]]
    exact get_head_lp fd43 md43 acc42
  · have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
        ((fun x => rho (x i1)) :: mr1)) ++ accU := by simp [accR3, accR2, accR1, List.append_assoc]
    rw [hm, idxGetG_append _ accU 56 (by omega), show (56:Nat) = acc43.length + [n55, n54,
      n53].length from by simp [hl43]]
    exact get_in_m_lp [n57] [n55, n54, n53] acc43 n56
  · have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
        ((fun x => rho (x i1)) :: mr1)) ++ accU := by simp [accR3, accR2, accR1, List.append_assoc]
    rw [hm, idxGetG_append _ accU 57 (by omega), show (57:Nat) = acc43.length + [n56, n55, n54,
      n53].length from by simp [hl43]]
    exact get_head_lp n57 _ acc43
  · have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2)) ++ accR1 :=
    by
      simp [accR3, accR2, List.append_assoc]
    rw [hm, idxGetG_append _ accR1 60 (by omega), show (60:Nat) = accU.length + mr1.length from by
      simp [hlU, hlr1]]
    exact get_head_lp (fun x => rho (x i1)) mr1 accU
  · rw [idxGetG_append _ accR2 63 (by omega), show (63:Nat) = accR1.length + mr2.length from by simp
    [hlR1, hlr2]]
    exact get_head_lp (fun x => rho (x i2)) mr2 accR1
  · rw [show (66:Nat) = accR2.length + mr3.length from by simp [hlR2, hlr3]]
    exact get_head_lp (fun x => rho (x i3)) mr3 accR2

private structure MMpPreInv (i1 i2 i3 i4 i5 i6 : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop
  extends LpPreludeInv acc where
  h67 : 67 ≤ acc.length
  ha1 : idxGetG acc 25 = some (fun x => x i2 * x i2 + x i3 * x i3 - x i4 * x i4)
  ha2 : idxGetG acc 27 = some (fun x => x i1 * x i1 + x i3 * x i3 - x i5 * x i5)
  ha3 : idxGetG acc 29 = some (fun x => x i1 * x i1 + x i2 * x i2 - x i6 * x i6)
  hd42 : idxGetG acc 43 = some (fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 * x
    i5) (x i6 * x i6) (x i4 * x i4))
  hd43 : idxGetG acc 52 = some (fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 * x
    i6) (x i4 * x i4) (x i5 * x i5))
  hu : idxGetG acc 56 = some (fun x => 4 * ((x i2 * x i2) * (x i3 * x i3)) - (x i2 * x i2 + x i3 * x
    i3 - x i4 * x i4) * (x i2 * x i2 + x i3 * x i3 - x i4 * x i4))
  hup : idxGetG acc 57 = some (fun x => 2 * (x i2 * x i2 + x i3 * x i3 - x i4 * x i4))

private def bMMpNodes (i1 i2 i3 : Fin 6) (ie1 ie2 ie3 b : Nat) : List (OxI.NNode 6) := [
  mk2 4 i2.val i3.val, mk2 4 i1.val b, mk2 4 ie1 (b+1), mk2 4 14 (b+2),
  mk2 4 ie2 i3.val, mk2 4 ie3 i2.val, mk2 4 (b+3) 56, mk2 4 43 25,
  mk2 4 29 56, mk2 3 (b+7) (b+8), mk2 4 (b+4) (b+9), mk2 4 52 25,
  mk2 4 27 56, mk2 3 (b+11) (b+12), mk2 4 (b+5) (b+13), mk2 2 (b+10) (b+14),
  mk2 2 (b+6) (b+15), mk2 4 (b+3) 57, mk2 4 29 25, mk2 2 (b+18) 43,
  mk2 4 (b+4) (b+19), mk2 3 (b+17) (b+20), mk2 4 27 25, mk2 2 (b+22) 52,
  mk2 4 (b+5) (b+23), mk2 3 (b+21) (b+24)]

private theorem fold_bMMp_hfB (i1 i2 i3 i4 i5 i6 : Fin 6)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hpre : MMpPreInv i1 i2 i3 i4 i5 i6 acc) :
    let b : ℕ := acc.length
    ∀ (_h67 : 67 ≤ b),
    let A1 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i2 * x i2 + x i3 * x i3 - x i4 * x i4
    let A2 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i1 * x i1 + x i3 * x i3 - x i5 * x i5
    let A3 : (Fin 6 → ℝ) → ℝ := fun x ↦ x i1 * x i1 + x i2 * x i2 - x i6 * x i6
    let D42 : (Fin 6 → ℝ) → ℝ := fun x ↦
        deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 * x i5) (x i6 * x i6)
          (x i4 * x i4)
    let D43 : (Fin 6 → ℝ) → ℝ := fun x ↦
        deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 * x i6) (x i4 * x i4)
          (x i5 * x i5)
    let Up : (Fin 6 → ℝ) → ℝ := fun x ↦ 2 * A1 x
    ∀ (m0 : (Fin 6 → ℝ) → ℝ),
    ∀ (m1 : (Fin 6 → ℝ) → ℝ),
    ∀ (m2 : (Fin 6 → ℝ) → ℝ),
    ∀ (m3 : (Fin 6 → ℝ) → ℝ),
    ∀ (m4 : (Fin 6 → ℝ) → ℝ),
    ∀ (m5 : (Fin 6 → ℝ) → ℝ),
    ∀ (m6 : (Fin 6 → ℝ) → ℝ),
    ∀ (m7 : (Fin 6 → ℝ) → ℝ),
    ∀ (m8 : (Fin 6 → ℝ) → ℝ),
    ∀ (m9 : (Fin 6 → ℝ) → ℝ),
    ∀ (m10 : (Fin 6 → ℝ) → ℝ),
    ∀ (m11 : (Fin 6 → ℝ) → ℝ),
    ∀ (m12 : (Fin 6 → ℝ) → ℝ),
    ∀ (m13 : (Fin 6 → ℝ) → ℝ),
    ∀ (m14 : (Fin 6 → ℝ) → ℝ),
    ∀ (m15 : (Fin 6 → ℝ) → ℝ),
    ∀ (m16 : (Fin 6 → ℝ) → ℝ),
    ∀ (m17 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m17 : m17 = fun x ↦ m3 x * Up x),
    ∀ (m18 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m18 : m18 = fun x ↦ A3 x * A1 x),
    ∀ (m19 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m19 : m19 = fun x ↦ m18 x + D42 x),
    ∀ (m20 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m20 : m20 = fun x ↦ m4 x * m19 x),
    ∀ (m21 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m21 : m21 = fun x ↦ m17 x - m20 x),
    ∀ (m22 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m22 : m22 = fun x ↦ A2 x * A1 x),
    ∀ (m23 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m23 : m23 = fun x ↦ m22 x + D43 x),
    ∀ (m24 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m24 : m24 = fun x ↦ m5 x * m23 x),
    ∀ (m25 : (Fin 6 → ℝ) → ℝ),
    ∀ (_h_m25 : m25 = fun x ↦ m21 x - m24 x),
    ∀ (_go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)),
          ∀ idx < b, idxGetG (m ++ acc) idx = idxGetG acc idx),
    let mA : List ((Fin 6 → ℝ) → ℝ) := [m16, m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4,
      m3, m2, m1, m0]
    let mB : List ((Fin 6 → ℝ) → ℝ) := [m25, m24, m23, m22, m21, m20, m19, m18, m17]
    let accA : List ((Fin 6 → ℝ) → ℝ) := mA ++ acc
    ∀ (_hlA : accA.length = b + 17),
    ∀ (_goA : ∀ (m : List ((Fin 6 → ℝ) → ℝ)),
          ∀ idx < b, idxGetG (m ++ accA) idx = idxGetG acc idx),
    ∀ (_gm3 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ accA) (b + 3) = some m3),
    ∀ (_gm4 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ accA) (b + 4) = some m4),
    ∀ (_gm5 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)), idxGetG (m ++ accA) (b + 5) = some m5),
    FoldI evalLpFunI
        [mk2 4 (b + 3) 57, mk2 4 29 25, mk2 2 (b + 18) 43, mk2 4 (b + 4) (b + 19),
          mk2 3 (b + 17) (b + 20), mk2 4 27 25, mk2 2 (b + 22) 52, mk2 4 (b + 5) (b + 23),
          mk2 3 (b + 21) (b + 24)]
        accA =
      some (mB ++ accA) := by
  intro b h67 A1 A2 A3 D42 D43 Up m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17
    h_m17 m18 h_m18 m19 h_m19 m20 h_m20 m21 h_m21 m22 h_m22 m23 h_m23 m24 h_m24 m25 h_m25 go mA mB
      accA hlA goA gm3 gm4 gm5
  have s17 : evalLpFunI accA (mk2 4 (b+3) 57) = some m17 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show accA = [] ++ accA from rfl, gm3 [], goA [] 57 (by omega), hpre.hup, h_m17]
  have s18 : evalLpFunI ([m17] ++ accA) (mk2 4 29 25) = some m18 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [goA _ 29 (by omega), hpre.ha3, goA _ 25 (by omega), hpre.ha1, h_m18]
  have s19 : evalLpFunI ([m18, m17] ++ accA) (mk2 2 (b+18) 43) = some m19 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b+18 = b + 17 + [m17].length from by simp, lp_hd accA
    hlA m18 _, goA _ 43 (by omega), hpre.hd42, h_m19]
  have s20 : evalLpFunI ([m19, m18, m17] ++ accA) (mk2 4 (b+4) (b+19)) = some m20 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [gm4 _, show b+19 = b + 17 + [m18, m17].length from by simp,
    lp_hd accA hlA m19 _, h_m20]
  have s21 : evalLpFunI ([m20, m19, m18, m17] ++ accA) (mk2 3 (b+17) (b+20)) = some m21 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b+17 = b + 17 + [].length from by simp, lp_st accA
    hlA m17 [m20, m19, m18] [], show b+20 = b + 17 + [m19, m18, m17].length from by simp, lp_hd
    accA hlA m20 _, h_m21]
  have s22 : evalLpFunI ([m21, m20, m19, m18, m17] ++ accA) (mk2 4 27 25) = some m22 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [goA _ 27 (by omega), hpre.ha2, goA _ 25 (by omega), hpre.ha1,
    h_m22]
  have s23 : evalLpFunI ([m22, m21, m20, m19, m18, m17] ++ accA)
      (mk2 2 (b+22) 52) = some m23 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [show b+22 = b + 17 + [m21, m20, m19, m18,
    m17].length from by simp, lp_hd accA hlA m22 _, goA _ 52 (by omega), hpre.hd43, h_m23]
  have s24 : evalLpFunI ([m23, m22, m21, m20, m19, m18, m17] ++ accA) (mk2 4 (b+5) (b+23)) = some
    m24 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [gm5 _, show b+23 = b + 17 + [m22, m21,
    m20, m19, m18, m17].length from by simp, lp_hd accA hlA m23 _, h_m24]
  have s25 : evalLpFunI ([m24, m23, m22, m21, m20, m19, m18, m17] ++ accA) (mk2 3 (b+21) (b+24)) =
    some m25 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+21 = b + 17 + [m20, m19,
    m18, m17].length from by simp, lp_st accA hlA m21 [m24, m23, m22] _, show b+24 = b + 17 +
    [m23, m22, m21, m20, m19, m18, m17].length from by simp, lp_hd accA hlA m24 _, h_m25]
  exact fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19 (fold_cons_eq s20 (fold_cons_eq s21
    (fold_cons_eq s22 (fold_cons_eq s23 (fold_cons_eq s24 (fold_cons_eq s25 rfl))))))))

private theorem fold_bMMp (i1 i2 i3 i4 i5 i6 : Fin 6) (ie1 ie2 ie3 : Nat)
    (e1 e2 e3 : (Fin 6 → ℝ) → ℝ) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hpre : MMpPreInv i1 i2 i3 i4 i5 i6 acc)
    (he1 : idxGetG acc ie1 = some e1) (he1l : ie1 < acc.length)
    (he2 : idxGetG acc ie2 = some e2) (he2l : ie2 < acc.length)
    (he3 : idxGetG acc ie3 = some e3) (he3l : ie3 < acc.length) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (bMMpNodes i1 i2 i3 ie1 ie2 ie3 acc.length) acc = some (more ++ acc) ∧
      more.length = 26 ∧
      idxGetG (more ++ acc) (acc.length + 16) = some (fun x => mPolyCore (e1 x) (e2 x) (e3 x) (x i1)
        (x i2) (x i3) (x i4) (x i5) (x i6)) ∧
      idxGetG (more ++ acc) (acc.length + 25) = some (fun x => mpPolyCore (e1 x) (e2 x) (e3 x) (x
        i1) (x i2) (x i3) (x i4) (x i5) (x i6)) := by
  have hinv := hpre.toLpPreludeInv
  have h67 := hpre.h67
  set b := acc.length
  set A1 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2 + x i3 * x i3 - x i4 * x i4
  set A2 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i3 * x i3 - x i5 * x i5
  set A3 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1 + x i2 * x i2 - x i6 * x i6
  set D42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 * x
    i5) (x i6 * x i6) (x i4 * x i4)
  set D43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 * x
    i6) (x i4 * x i4) (x i5 * x i5)
  set U : (Fin 6 → ℝ) → ℝ := fun x => 4 * ((x i2 * x i2) * (x i3 * x i3)) - A1 x * A1 x
  set Up : (Fin 6 → ℝ) → ℝ := fun x => 2 * A1 x
  obtain ⟨m0, h_m0⟩ := opaque_fn (fun x => x i2 * x i3)
  obtain ⟨m1, h_m1⟩ := opaque_fn (fun x => x i1 * m0 x)
  obtain ⟨m2, h_m2⟩ := opaque_fn (fun x => e1 x * m1 x)
  obtain ⟨m3, h_m3⟩ := opaque_fn (fun x => 2 * m2 x)
  obtain ⟨m4, h_m4⟩ := opaque_fn (fun x => e2 x * x i3)
  obtain ⟨m5, h_m5⟩ := opaque_fn (fun x => e3 x * x i2)
  obtain ⟨m6, h_m6⟩ := opaque_fn (fun x => m3 x * U x)
  obtain ⟨m7, h_m7⟩ := opaque_fn (fun x => D42 x * A1 x)
  obtain ⟨m8, h_m8⟩ := opaque_fn (fun x => A3 x * U x)
  obtain ⟨m9, h_m9⟩ := opaque_fn (fun x => m7 x - m8 x)
  obtain ⟨m10, h_m10⟩ := opaque_fn (fun x => m4 x * m9 x)
  obtain ⟨m11, h_m11⟩ := opaque_fn (fun x => D43 x * A1 x)
  obtain ⟨m12, h_m12⟩ := opaque_fn (fun x => A2 x * U x)
  obtain ⟨m13, h_m13⟩ := opaque_fn (fun x => m11 x - m12 x)
  obtain ⟨m14, h_m14⟩ := opaque_fn (fun x => m5 x * m13 x)
  obtain ⟨m15, h_m15⟩ := opaque_fn (fun x => m10 x + m14 x)
  obtain ⟨m16, h_m16⟩ := opaque_fn (fun x => m6 x + m15 x)
  obtain ⟨m17, h_m17⟩ := opaque_fn (fun x => m3 x * Up x)
  obtain ⟨m18, h_m18⟩ := opaque_fn (fun x => A3 x * A1 x)
  obtain ⟨m19, h_m19⟩ := opaque_fn (fun x => m18 x + D42 x)
  obtain ⟨m20, h_m20⟩ := opaque_fn (fun x => m4 x * m19 x)
  obtain ⟨m21, h_m21⟩ := opaque_fn (fun x => m17 x - m20 x)
  obtain ⟨m22, h_m22⟩ := opaque_fn (fun x => A2 x * A1 x)
  obtain ⟨m23, h_m23⟩ := opaque_fn (fun x => m22 x + D43 x)
  obtain ⟨m24, h_m24⟩ := opaque_fn (fun x => m5 x * m23 x)
  obtain ⟨m25, h_m25⟩ := opaque_fn (fun x => m21 x - m24 x)
  have hm16 : m16 = fun x => mPolyCore (e1 x) (e2 x) (e3 x) (x i1) (x i2) (x i3) (x i4) (x i5) (x
    i6) := by
    funext x; unfold mPolyCore
    simp only [h_m16, h_m15, h_m14, h_m13, h_m12, h_m11, h_m10, h_m9, h_m8, h_m7, h_m6, h_m5, h_m4,
      h_m3, h_m2, h_m1, h_m0, A1, A2, A3, D42, D43, U]
  have hm25 : m25 = fun x => mpPolyCore (e1 x) (e2 x) (e3 x) (x i1) (x i2) (x i3) (x i4) (x i5) (x
    i6) := by
    funext x; unfold mpPolyCore
    simp only [h_m25, h_m24, h_m23, h_m22, h_m21, h_m20, h_m19, h_m18, h_m17, h_m5, h_m4, h_m3,
      h_m2, h_m1, h_m0, A1, A2, A3, D42, D43, Up]
  have go : ∀ m idx, idx < b → idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi =>
    idxGetG_append m acc idx hi
  set mA := [m16, m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]
  set mB := [m25, m24, m23, m22, m21, m20, m19, m18, m17]
  have hfA : FoldI evalLpFunI
      [mk2 4 i2.val i3.val, mk2 4 i1.val b, mk2 4 ie1 (b+1), mk2 4 14 (b+2),
       mk2 4 ie2 i3.val, mk2 4 ie3 i2.val, mk2 4 (b+3) 56, mk2 4 43 25,
       mk2 4 29 56, mk2 3 (b+7) (b+8), mk2 4 (b+4) (b+9), mk2 4 52 25,
       mk2 4 27 56, mk2 3 (b+11) (b+12), mk2 4 (b+5) (b+13), mk2 2 (b+10) (b+14),
       mk2 2 (b+6) (b+15)] acc = some (mA ++ acc) := by
    have s0 : evalLpFunI acc (mk2 4 i2.val i3.val) = some m0 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [hinv.hy i2, hinv.hy i3, h_m0]
    have s1 : evalLpFunI ([m0] ++ acc) (mk2 4 i1.val b) = some m1 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ i1.val (by omega), hinv.hy i1, show b = b + [].length from rfl, lp_hd acc rfl m0 [],
        h_m1]
    have s2 : evalLpFunI ([m1, m0] ++ acc) (mk2 4 ie1 (b+1)) = some m2 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ ie1 he1l, he1, show b+1 = b + [m0].length from rfl, lp_hd acc rfl m1 _, h_m2]
    have s3 : evalLpFunI ([m2, m1, m0] ++ acc) (mk2 4 14 (b+2)) = some m3 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ 14 (by omega), hinv.hc2, show b+2 = b + [m1, m0].length
      from rfl, lp_hd acc rfl m2 _, h_m3]
    have s4 : evalLpFunI ([m3, m2, m1, m0] ++ acc) (mk2 4 ie2 i3.val) = some m4 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ ie2 he2l, he2, go _ i3.val (by omega), hinv.hy i3,
      h_m4]
    have s5 : evalLpFunI ([m4, m3, m2, m1, m0] ++ acc) (mk2 4 ie3 i2.val) = some m5 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ ie3 he3l, he3, go _ i2.val (by omega), hinv.hy i2,
      h_m5]
    have s6 : evalLpFunI ([m5, m4, m3, m2, m1, m0] ++ acc) (mk2 4 (b+3) 56) = some m6 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+3 = b + [m2, m1, m0].length from rfl, lp_st acc
      rfl m3 [m5, m4] _, go _ 56 (by omega), hpre.hu, h_m6]
    have s7 : evalLpFunI ([m6, m5, m4, m3, m2, m1, m0] ++ acc) (mk2 4 43 25) = some m7 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ 43 (by omega), hpre.hd42, go _ 25 (by omega), hpre.ha1,
      h_m7]
    have s8 : evalLpFunI ([m7, m6, m5, m4, m3, m2, m1, m0] ++ acc) (mk2 4 29 56) = some m8 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ 29 (by omega), hpre.ha3, go _ 56 (by omega), hpre.hu, h_m8]
    have s9 : evalLpFunI ([m8, m7, m6, m5, m4, m3, m2, m1, m0] ++ acc)
        (mk2 3 (b+7) (b+8)) = some m9 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show b+7 = b + [m6, m5, m4, m3, m2, m1,
      m0].length from rfl, lp_st acc rfl m7 [m8] _, show b+8 = b + [m7, m6, m5, m4, m3, m2, m1,
      m0].length from rfl, lp_hd acc rfl m8 _, h_m9]
    have s10 : evalLpFunI ([m9, m8, m7, m6, m5, m4, m3, m2, m1, m0] ++ acc) (mk2 4 (b+4) (b+9)) =
      some m10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+4 = b + [m3, m2, m1,
      m0].length from rfl, lp_st acc rfl m4 [m9, m8, m7, m6, m5] _, show b+9 = b + [m8, m7, m6, m5,
      m4, m3, m2, m1, m0].length from rfl, lp_hd acc rfl m9 _, h_m10]
    have s11 : evalLpFunI ([m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0] ++ acc) (mk2 4 52 25) =
      some m11 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ 52 (by omega), hpre.hd43, go _ 25 (by omega), hpre.ha1, h_m11]
    have s12 : evalLpFunI ([m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0] ++ acc) (mk2 4 27 56)
      = some m12 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [go _ 27 (by omega), hpre.ha2, go _ 56 (by omega), hpre.hu, h_m12]
    have s13 : evalLpFunI ([m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0] ++ acc) (mk2 3
      (b+11) (b+12)) = some m13 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+11 = b +
      [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0].length from rfl, lp_st acc rfl m11 [m12] _, show
      b+12 = b + [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0].length from rfl, lp_hd acc rfl
      m12 _, h_m13]
    have s14 : evalLpFunI ([m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0] ++ acc) (mk2
      4 (b+5) (b+13)) = some m14 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+5 = b +
      [m4, m3, m2, m1, m0].length from rfl, lp_st acc rfl m5 [m13, m12, m11, m10, m9, m8, m7, m6] _,
      show b+13 = b + [m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0].length from rfl, lp_hd
      acc rfl m13 _, h_m14]
    have s15 : evalLpFunI ([m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0] ++ acc)
      (mk2 2 (b+10) (b+14)) = some m15 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+10 =
      b + [m9, m8, m7, m6, m5, m4, m3, m2, m1, m0].length from rfl, lp_st acc rfl m10 [m14, m13,
      m12, m11] _, show b+14 = b + [m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1,
      m0].length from rfl, lp_hd acc rfl m14 _, h_m15]
    have s16 : evalLpFunI ([m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0] ++
      acc) (mk2 2 (b+6) (b+15)) = some m16 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show
      b+6 = b + [m5, m4, m3, m2, m1, m0].length from rfl, lp_st acc rfl m6 [m15, m14, m13, m12, m11,
      m10, m9, m8, m7] _, show b+15 = b + [m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2,
      m1, m0].length from rfl, lp_hd acc rfl m15 _, h_m16]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
      (fold_cons_eq s15 (fold_cons_eq s16 rfl))))))))))))))))
  set accA := mA ++ acc
  have hlA : accA.length = b + 17 := by simp [accA, mA, b]
  have goA : ∀ m idx, idx < b → idxGetG (m ++ accA) idx = idxGetG acc idx := fun m idx hi => by
    rw [show m ++ accA = (m ++ mA) ++ acc by simp [accA, List.append_assoc]]; exact go _ idx hi
  have gm3 : ∀ m, idxGetG (m ++ accA) (b + 3) = some m3 := fun m => by
    rw [idxGetG_append m accA (b + 3) (by omega)]; exact lp_st acc rfl m3 [m16, m15, m14, m13, m12,
      m11, m10, m9, m8, m7, m6, m5, m4] _
  have gm4 : ∀ m, idxGetG (m ++ accA) (b + 4) = some m4 := fun m => by
    rw [idxGetG_append m accA (b + 4) (by omega)]; exact lp_st acc rfl m4 [m16, m15, m14, m13, m12,
      m11, m10, m9, m8, m7, m6, m5] _
  have gm5 : ∀ m, idxGetG (m ++ accA) (b + 5) = some m5 := fun m => by
    rw [idxGetG_append m accA (b + 5) (by omega)]; exact lp_st acc rfl m5 [m16, m15, m14, m13, m12,
      m11, m10, m9, m8, m7, m6] _
  have hfB : FoldI evalLpFunI
      [mk2 4 (b+3) 57, mk2 4 29 25, mk2 2 (b+18) 43, mk2 4 (b+4) (b+19), mk2 3 (b+17) (b+20),
       mk2 4 27 25, mk2 2 (b+22) 52, mk2 4 (b+5) (b+23), mk2 3 (b+21) (b+24)] accA = some (mB ++
         accA) := by
    exact fold_bMMp_hfB i1 i2 i3 i4 i5 i6 acc hpre h67 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9
      m10 m11 m12 m13 m14 m15 m16 m17 h_m17 m18 h_m18 m19 h_m19 m20 h_m20 m21 h_m21 m22 h_m22 m23
      h_m23 m24 h_m24 m25 h_m25 go hlA goA gm3 gm4 gm5
  refine ⟨mB ++ mA, ?_, rfl, ?_, ?_⟩
  · have hall := fold_append_chain hfA hfB
    rw [List.append_assoc]; unfold bMMpNodes; exact hall
  · rw [List.append_assoc, idxGetG_append mB accA (b + 16) (by omega), ← hm16,
        show b + 16 = b + [m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1,
          m0].length from rfl]
    exact lp_hd acc rfl m16 [m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]
  · rw [List.append_assoc, ← hm25, show b + 25 = b + 17 + [m24, m23, m22, m21, m20, m19, m18,
    m17].length from by simp]
    exact lp_hd accA hlA m25 [m24, m23, m22, m21, m20, m19, m18, m17]

/-- Compositional fold of `lpPreludeNodes ++ (mMpBlock slot aDih).nodes` for all 3 slots and any
`aDih`. -/
private theorem fold_mMpBlockForPermutation (aDih : OxI.QR) (i1 i2 i3 i4 i5 i6 : Fin 6)
    (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5
      + x i6 * x i6 = sumX x)
    (he1def he2def he3def : (Fin 6 → ℝ) → ℝ)
    (hspec :
      (aDih.n == 0) = true ∧ he1def = (fun x => rho (x i1)) ∧ he2def = (fun x => rho (x i2)) ∧
        he3def = (fun x => rho (x i3)) ∨
      (aDih.n == 0) = false ∧ (
        (i1.val = 0 ∧ i2.val ≠ 0 ∧ i3.val ≠ 0 ∧ he1def = (fun x => rho (x i1) + (qrToQ aDih : ℝ))
          ∧ he2def = (fun x => rho (x i2)) ∧ he3def = (fun x => rho (x i3))) ∨
        (i1.val ≠ 0 ∧ i2.val = 0 ∧ i3.val ≠ 0 ∧ he1def = (fun x => rho (x i1)) ∧ he2def = (fun x
          => rho (x i2) + (qrToQ aDih : ℝ)) ∧ he3def = (fun x => rho (x i3))) ∨
        (i1.val ≠ 0 ∧ i2.val ≠ 0 ∧ i3.val = 0 ∧ he1def = (fun x => rho (x i1)) ∧ he2def = (fun x
            => rho (x i2)) ∧ he3def = (fun x => rho (x i3) + (qrToQ aDih : ℝ))))) :
    let x1 := 6 + i1.val; let x2 := 6 + i2.val; let x3 := 6 + i3.val
    let x4 := 6 + i4.val; let x5 := 6 + i5.val; let x6 := 6 + i6.val
    let bHead : List (OxI.NNode 6) := [
      mk2 2 x2 x3, mk2 3 24 x4, mk2 2 x1 x3, mk2 3 26 x5, mk2 2 x1 x2, mk2 3 28 x6,
      mk2 2 x1 x2, mk2 2 30 x3, mk2 2 x4 x5, mk2 2 32 x6, mk2 2 31 33]
    let bd42 := d4Block x2 x3 x1 x5 x6 x4 34 35
    let bd43 := d4Block x3 x1 x2 x6 x4 x5 34 44
    let bU : List (OxI.NNode 6) := [mk2 4 x2 x3, mk2 4 16 53, mk2 4 25 25, mk2 3 54 55, mk2 4 14
      25]
    let br1 := rhoBlock i1.val 58; let br2 := rhoBlock i2.val 61; let br3 := rhoBlock i3.val 64
    let (ba, ie1, ie2, ie3, b) : List (OxI.NNode 6) × Nat × Nat × Nat × Nat :=
      if aDih.n == 0 then ([], 60, 63, 66, 67)
      else
        let r0 := if i1.val == 0 then 60 else if i2.val == 0 then 63 else 66
        ([mkc aDih, mk2 2 r0 67],
         if i1.val == 0 then 68 else 60,
         if i2.val == 0 then 68 else 63,
         if i3.val == 0 then 68 else 66, 69)
    let bMMp : List (OxI.NNode 6) := [
      mk2 4 i2.val i3.val, mk2 4 i1.val b, mk2 4 ie1 (b+1), mk2 4 14 (b+2),
      mk2 4 ie2 i3.val, mk2 4 ie3 i2.val, mk2 4 (b+3) 56, mk2 4 43 25,
      mk2 4 29 56, mk2 3 (b+7) (b+8), mk2 4 (b+4) (b+9), mk2 4 52 25,
      mk2 4 27 56, mk2 3 (b+11) (b+12), mk2 4 (b+5) (b+13), mk2 2 (b+10) (b+14),
      mk2 2 (b+6) (b+15), mk2 4 (b+3) 57, mk2 4 29 25, mk2 2 (b+18) 43,
      mk2 4 (b+4) (b+19), mk2 3 (b+17) (b+20), mk2 4 27 25, mk2 2 (b+22) 52,
      mk2 4 (b+5) (b+23), mk2 3 (b+21) (b+24)]
    let lay : MMpLayout := {
      nodes := bHead ++ bd42 ++ bd43 ++ bU ++ br1 ++ br2 ++ br3 ++ ba ++ bMMp
      a1 := 25, a2 := 27, a3 := 29, idxS := 34, d42 := 43, d43 := 52,
      u := 56, up := 57, idxM := b + 16, idxMp := b + 25, nextBase := b + 26 }
    ∃ acc, FoldI evalLpFunI (lpPreludeNodes ++ lay.nodes) [] = some acc ∧
      MMpInv i1 i2 i3 i4 i5 i6 he1def he2def he3def lay acc := by
  obtain ⟨acc67, hf67, hl67, hinv67, ha1, ha2, ha3, hS, hd42, hd43, hu, hup, hr1, hr2, hr3⟩ :=
    fold_bHead_d4_u_rho i1 i2 i3 i4 i5 i6 hpermS
  rcases hspec with ⟨hz, rfl, rfl, rfl⟩ | ⟨hnz, hcas⟩
  · simp only [hz, ↓reduceIte]
    obtain ⟨mMMp, hfMMp, hlMMp, hgM, hgMp⟩ := fold_bMMp i1 i2 i3 i4 i5 i6 60 63 66
      (fun x => rho (x i1)) (fun x => rho (x i2)) (fun x => rho (x i3)) acc67
      ⟨hinv67, by omega, ha1, ha2, ha3, hd42, hd43, hu, hup⟩
      hr1 (by omega) hr2 (by omega) hr3 (by omega)
    rw [hl67] at hfMMp hgM hgMp
    refine ⟨mMMp ++ acc67, ?_, ⟨hinv67.append mMMp, by dsimp only; simp [hlMMp, hl67],
      by dsimp only; rw [idxGetG_append mMMp acc67 25 (by omega)]; exact ha1,
      by dsimp only; rw [idxGetG_append mMMp acc67 27 (by omega)]; exact ha2,
      by dsimp only; rw [idxGetG_append mMMp acc67 29 (by omega)]; exact ha3,
      by dsimp only; rw [idxGetG_append mMMp acc67 34 (by omega)]; exact hS,
      by dsimp only; rw [idxGetG_append mMMp acc67 43 (by omega)]; exact hd42,
      by dsimp only; rw [idxGetG_append mMMp acc67 52 (by omega)]; exact hd43,
      by dsimp only; rw [idxGetG_append mMMp acc67 56 (by omega)]; exact hu,
      by dsimp only; rw [idxGetG_append mMMp acc67 57 (by omega)]; exact hup, hgM, hgMp⟩⟩
    have hall := fold_append_chain hf67 hfMMp
    unfold bMMpNodes at hall; simp only [List.append_nil, List.append_assoc] at hall ⊢; exact hall
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    set fa : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
    have mkBa : ∀ (r0 : Nat) (fr0 : (Fin 6 → ℝ) → ℝ), r0 < 67 → idxGetG acc67 r0 = some fr0 →
        let acc69 := [(fun x => fr0 x + (qrToQ aDih : ℝ)), fa] ++ acc67
        FoldI evalLpFunI [mkc aDih, mk2 2 r0 67] acc67 = some acc69 ∧
        acc69.length = 69 ∧ idxGetG acc69 68 = some (fun x => fr0 x + (qrToQ aDih : ℝ)) := by
      intro r0 fr0 hr0l hr0
      have s0 : evalLpFunI acc67 (mkc aDih) = some fa := rfl
      have s1 : evalLpFunI ([fa] ++ acc67) (mk2 2 r0 67) = some (fun x => fr0 x + (qrToQ aDih :
        ℝ)) := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [idxGetG_append [fa] acc67 r0 (by omega), hr0, show (67:Nat) = acc67.length + [].length
          from by simp [hl67],
            get_head_lp fa [] acc67]
      refine ⟨fold_cons_eq s0 (fold_cons_eq s1 rfl), by simp [hl67], ?_⟩
      rw [show (68:Nat) = acc67.length + [fa].length from by simp [hl67]]
      exact get_head_lp _ [fa] acc67
    rcases hcas with ⟨hi1, hi2, hi3, rfl, rfl, rfl⟩ | ⟨hi1, hi2, hi3, rfl, rfl, rfl⟩ | ⟨hi1, hi2,
      hi3, rfl, rfl, rfl⟩
    · have hb1 : (i1.val == 0) = true := by simp [hi1]
      have hb2 : (i2.val == 0) = false := by simp [hi2]
      have hb3 : (i3.val == 0) = false := by simp [hi3]
      simp only [hb1, hb2, hb3, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨hfBa, hl69, hg68⟩ := mkBa 60 (fun x => rho (x i1)) (by omega) hr1
      set acc69 := [(fun x => rho (x i1) + (qrToQ aDih : ℝ)), fa] ++ acc67
      have g67 : ∀ idx, idx < 67 → idxGetG acc69 idx = idxGetG acc67 idx := fun idx h =>
        idxGetG_append _ acc67 idx (by omega)
      obtain ⟨mMMp, hfMMp, hlMMp, hgM, hgMp⟩ := fold_bMMp i1 i2 i3 i4 i5 i6 68 63 66
        (fun x => rho (x i1) + (qrToQ aDih : ℝ)) (fun x => rho (x i2)) (fun x => rho (x i3))
        acc69 ⟨hinv67.append _, by omega,
          by rw [g67 25 (by omega), ha1], by rw [g67 27 (by omega), ha2], by rw [g67 29 (by
            omega), ha3],
          by rw [g67 43 (by omega), hd42], by rw [g67 52 (by omega), hd43],
          by rw [g67 56 (by omega), hu], by rw [g67 57 (by omega), hup]⟩
        hg68 (by omega) (by rw [g67 63 (by omega), hr2]) (by omega) (by rw [g67 66 (by omega),
          hr3]) (by omega)
      rw [hl69] at hfMMp hgM hgMp
      refine ⟨mMMp ++ acc69, ?_, ⟨(hinv67.append _).append mMMp, by dsimp only; simp [hlMMp,
        hl69],
        by dsimp only; rw [idxGetG_append mMMp acc69 25 (by omega), g67 25 (by omega)]; exact ha1,
        by dsimp only; rw [idxGetG_append mMMp acc69 27 (by omega), g67 27 (by omega)]; exact ha2,
        by dsimp only; rw [idxGetG_append mMMp acc69 29 (by omega), g67 29 (by omega)]; exact ha3,
        by dsimp only; rw [idxGetG_append mMMp acc69 34 (by omega), g67 34 (by omega)]; exact hS,
        by dsimp only; rw [idxGetG_append mMMp acc69 43 (by omega), g67 43 (by omega)]; exact
          hd42,
        by dsimp only; rw [idxGetG_append mMMp acc69 52 (by omega), g67 52 (by omega)]; exact
          hd43,
        by dsimp only; rw [idxGetG_append mMMp acc69 56 (by omega), g67 56 (by omega)]; exact hu,
        by dsimp only; rw [idxGetG_append mMMp acc69 57 (by omega), g67 57 (by omega)]; exact hup,
          hgM, hgMp⟩⟩
      have hall := fold_append_chain (fold_append_chain hf67 hfBa) hfMMp
      unfold bMMpNodes at hall; simp only [List.append_assoc] at hall ⊢; exact hall
    · have hb1 : (i1.val == 0) = false := by simp [hi1]
      have hb2 : (i2.val == 0) = true := by simp [hi2]
      have hb3 : (i3.val == 0) = false := by simp [hi3]
      simp only [hb1, hb2, hb3, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨hfBa, hl69, hg68⟩ := mkBa 63 (fun x => rho (x i2)) (by omega) hr2
      set acc69 := [(fun x => rho (x i2) + (qrToQ aDih : ℝ)), fa] ++ acc67
      have g67 : ∀ idx, idx < 67 → idxGetG acc69 idx = idxGetG acc67 idx := fun idx h =>
        idxGetG_append _ acc67 idx (by omega)
      obtain ⟨mMMp, hfMMp, hlMMp, hgM, hgMp⟩ := fold_bMMp i1 i2 i3 i4 i5 i6 60 68 66
        (fun x => rho (x i1)) (fun x => rho (x i2) + (qrToQ aDih : ℝ)) (fun x => rho (x i3))
        acc69 ⟨hinv67.append _, by omega,
          by rw [g67 25 (by omega), ha1], by rw [g67 27 (by omega), ha2], by rw [g67 29 (by
            omega), ha3],
          by rw [g67 43 (by omega), hd42], by rw [g67 52 (by omega), hd43],
          by rw [g67 56 (by omega), hu], by rw [g67 57 (by omega), hup]⟩
        (by rw [g67 60 (by omega), hr1]) (by omega) hg68 (by omega) (by rw [g67 66 (by omega),
          hr3]) (by omega)
      rw [hl69] at hfMMp hgM hgMp
      refine ⟨mMMp ++ acc69, ?_, ⟨(hinv67.append _).append mMMp, by dsimp only; simp [hlMMp,
        hl69],
        by dsimp only; rw [idxGetG_append mMMp acc69 25 (by omega), g67 25 (by omega)]; exact ha1,
        by dsimp only; rw [idxGetG_append mMMp acc69 27 (by omega), g67 27 (by omega)]; exact ha2,
        by dsimp only; rw [idxGetG_append mMMp acc69 29 (by omega), g67 29 (by omega)]; exact ha3,
        by dsimp only; rw [idxGetG_append mMMp acc69 34 (by omega), g67 34 (by omega)]; exact hS,
        by dsimp only; rw [idxGetG_append mMMp acc69 43 (by omega), g67 43 (by omega)]; exact
          hd42,
        by dsimp only; rw [idxGetG_append mMMp acc69 52 (by omega), g67 52 (by omega)]; exact
          hd43,
        by dsimp only; rw [idxGetG_append mMMp acc69 56 (by omega), g67 56 (by omega)]; exact hu,
        by dsimp only; rw [idxGetG_append mMMp acc69 57 (by omega), g67 57 (by omega)]; exact hup,
          hgM, hgMp⟩⟩
      have hall := fold_append_chain (fold_append_chain hf67 hfBa) hfMMp
      unfold bMMpNodes at hall; simp only [List.append_assoc] at hall ⊢; exact hall
    · have hb1 : (i1.val == 0) = false := by simp [hi1]
      have hb2 : (i2.val == 0) = false := by simp [hi2]
      have hb3 : (i3.val == 0) = true := by simp [hi3]
      simp only [hb1, hb2, hb3, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨hfBa, hl69, hg68⟩ := mkBa 66 (fun x => rho (x i3)) (by omega) hr3
      set acc69 := [(fun x => rho (x i3) + (qrToQ aDih : ℝ)), fa] ++ acc67
      have g67 : ∀ idx, idx < 67 → idxGetG acc69 idx = idxGetG acc67 idx := fun idx h =>
        idxGetG_append _ acc67 idx (by omega)
      obtain ⟨mMMp, hfMMp, hlMMp, hgM, hgMp⟩ := fold_bMMp i1 i2 i3 i4 i5 i6 60 63 68
        (fun x => rho (x i1)) (fun x => rho (x i2)) (fun x => rho (x i3) + (qrToQ aDih : ℝ))
        acc69 ⟨hinv67.append _, by omega,
          by rw [g67 25 (by omega), ha1], by rw [g67 27 (by omega), ha2], by rw [g67 29 (by
            omega), ha3],
          by rw [g67 43 (by omega), hd42], by rw [g67 52 (by omega), hd43],
          by rw [g67 56 (by omega), hu], by rw [g67 57 (by omega), hup]⟩
        (by rw [g67 60 (by omega), hr1]) (by omega) (by rw [g67 63 (by omega), hr2]) (by omega)
          hg68 (by omega)
      rw [hl69] at hfMMp hgM hgMp
      refine ⟨mMMp ++ acc69, ?_, ⟨(hinv67.append _).append mMMp, by dsimp only; simp [hlMMp,
        hl69],
        by dsimp only; rw [idxGetG_append mMMp acc69 25 (by omega), g67 25 (by omega)]; exact ha1,
        by dsimp only; rw [idxGetG_append mMMp acc69 27 (by omega), g67 27 (by omega)]; exact ha2,
        by dsimp only; rw [idxGetG_append mMMp acc69 29 (by omega), g67 29 (by omega)]; exact ha3,
        by dsimp only; rw [idxGetG_append mMMp acc69 34 (by omega), g67 34 (by omega)]; exact hS,
        by dsimp only; rw [idxGetG_append mMMp acc69 43 (by omega), g67 43 (by omega)]; exact
          hd42,
        by dsimp only; rw [idxGetG_append mMMp acc69 52 (by omega), g67 52 (by omega)]; exact
          hd43,
        by dsimp only; rw [idxGetG_append mMMp acc69 56 (by omega), g67 56 (by omega)]; exact hu,
        by dsimp only; rw [idxGetG_append mMMp acc69 57 (by omega), g67 57 (by omega)]; exact hup,
          hgM, hgMp⟩⟩
      have hall := fold_append_chain (fold_append_chain hf67 hfBa) hfMMp
      unfold bMMpNodes at hall; simp only [List.append_assoc] at hall ⊢; exact hall

theorem fold_mMpBlock (slot : Fin 3) (aDih : OxI.QR) :
    let (i1, i2, i3, i4, i5, i6) : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
      match slot.val with
      | 0 => (0, 1, 2, 3, 4, 5)
      | 1 => (1, 2, 0, 4, 5, 3)
      | _ => (2, 0, 1, 5, 3, 4)
    let e1 : (Fin 6 → ℝ) → ℝ := if slot.val = 0 then fun x => rho (x 0) + (qrToQ aDih : ℝ) else fun
      x => rho (x i1)
    let e2 : (Fin 6 → ℝ) → ℝ := if slot.val = 2 then fun x => rho (x 0) + (qrToQ aDih : ℝ) else fun
      x => rho (x i2)
    let e3 : (Fin 6 → ℝ) → ℝ := if slot.val = 1 then fun x => rho (x 0) + (qrToQ aDih : ℝ) else fun
      x => rho (x i3)
    ∃ acc : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (lpPreludeNodes ++ (mMpBlock slot aDih).nodes) [] = some acc ∧
      MMpInv i1 i2 i3 i4 i5 i6 e1 e2 e3 (mMpBlock slot aDih) acc := by
  have hstep := fold_mMpBlockForPermutation aDih
  have hzero_eq : (aDih.n == 0) = true → (qrToQ aDih : ℝ) = 0 := fun h => by
    have hn : aDih.n = 0 := by simpa using h
    rw [qrToQ_eq_real, hn]; simp
  fin_cases slot
  · by_cases hz : (aDih.n == 0) = true
    · have h0 := hzero_eq hz
      simpa [mMpBlock, cycPerm, h0] using
        hstep 0 1 2 3 4 5 (fun x => by unfold sumX; ring) _ _ _ (Or.inl ⟨hz, rfl, rfl, rfl⟩)
    · have hnz : (aDih.n == 0) = false := Bool.eq_false_iff.mpr hz
      simpa [mMpBlock, cycPerm] using
        hstep 0 1 2 3 4 5 (fun x => by unfold sumX; ring) _ _ _
          (Or.inr ⟨hnz, Or.inl ⟨rfl, by decide, by decide, rfl, rfl, rfl⟩⟩)
  · by_cases hz : (aDih.n == 0) = true
    · have h0 := hzero_eq hz
      simpa [mMpBlock, cycPerm, h0] using
        hstep 1 2 0 4 5 3 (fun x => by unfold sumX; ring) _ _ _ (Or.inl ⟨hz, rfl, rfl, rfl⟩)
    · have hnz : (aDih.n == 0) = false := Bool.eq_false_iff.mpr hz
      simpa [mMpBlock, cycPerm] using
        hstep 1 2 0 4 5 3 (fun x => by unfold sumX; ring) _ _ _
          (Or.inr ⟨hnz, Or.inr (Or.inr ⟨by decide, by decide, rfl, rfl, rfl, rfl⟩)⟩)
  · by_cases hz : (aDih.n == 0) = true
    · have h0 := hzero_eq hz
      simpa [mMpBlock, cycPerm, h0] using
        hstep 2 0 1 5 3 4 (fun x => by unfold sumX; ring) _ _ _ (Or.inl ⟨hz, rfl, rfl, rfl⟩)
    · have hnz : (aDih.n == 0) = false := Bool.eq_false_iff.mpr hz
      simpa [mMpBlock, cycPerm] using
        hstep 2 0 1 5 3 4 (fun x => by unfold sumX; ring) _ _ _
          (Or.inr ⟨hnz, Or.inr (Or.inl ⟨by decide, rfl, by decide, rfl, rfl, rfl⟩)⟩)


end Kepler.Nli.Engines.LpCompact
