/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesFold
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesEulerCos

/-!
# Lp Dih Weak

Kepler.Nli.Tier1Diet.W64b5b.LpDihWeak — Pointwise Weak Dihedral & Leaf-Local `Delta > 0` Bridges.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI (idxGetG)
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrVal qrVal_le qrVal_lt FoldI fold_append
  idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain boxValidB deltaXY sumX
  arctan_shift_lo mk2 mkc mks)
open Kepler.Nli.Engines.LpCompact


private theorem nthOptG_append_left {β : Type} : ∀ (m acc : List β) (k : Nat), k < m.length →
    OxI.nthOptG (m ++ acc) k = OxI.nthOptG m k
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => rfl
  | _ :: ms, acc, k + 1, hk => nthOptG_append_left ms acc k (by simp at hk; omega)

private theorem idxGetG_new {β : Type} (m acc : List β) {b i : Nat}
    (hb : acc.length = b) (hlo : b ≤ i) (hhi : i < b + m.length) :
    idxGetG (m ++ acc) i = OxI.nthOptG m (b + m.length - 1 - i) := by
  unfold idxGetG
  rw [show (m ++ acc).length - 1 - i = b + m.length - 1 - i by simp [hb]; omega]
  exact nthOptG_append_left m acc _ (by omega)

private theorem lp_old {m acc : List ((Fin 6 → ℝ) → ℝ)} {base k : Nat} {v : (Fin 6 → ℝ) → ℝ}
    (hb : acc.length = base) (hk : k < base) (hv : idxGetG acc k = some v) :
    idxGetG (m ++ acc) k = some v := by
  rw [idxGetG_append m acc k (hb.symm ▸ hk), hv]

private theorem lp_new {m acc : List ((Fin 6 → ℝ) → ℝ)} {base j : Nat} {v : (Fin 6 → ℝ) → ℝ}
    (hb : acc.length = base)
    (hj : j < m.length := by simp only [List.length_cons, List.length_nil]; omega)
    (hv : OxI.nthOptG m (m.length - 1 - j) = some v := by rfl) :
    idxGetG (m ++ acc) (base + j) = some v := by
  rw [idxGetG_new m acc hb (by omega) (by omega), show base + m.length - 1 - (base + j) = m.length -
    1 - j by omega, hv]

private theorem lp_new0 {m acc : List ((Fin 6 → ℝ) → ℝ)} {base : Nat} {v : (Fin 6 → ℝ) → ℝ}
    (hb : acc.length = base)
    (hj : 0 < m.length := by simp only [List.length_cons, List.length_nil]; omega)
    (hv : OxI.nthOptG m (m.length - 1) = some v := by rfl) :
    idxGetG (m ++ acc) base = some v := by
  simpa using lp_new hb hj (by simpa using hv)

private theorem lp_c {q : OxI.QR} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {v : (Fin 6 → ℝ) → ℝ}
    (hv : v = fun _ => (qrToQ q : ℝ))
    (hrest : FoldI evalLpFunI ns ((v :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mkc q :: ns) (m ++ acc) = some res := by
  have h1 : evalLpFunI (m ++ acc) (mkc q) = some v := by
    rw [hv]
    rfl
  exact fold_cons_eq h1 hrest

private theorem lp_add {a b : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa fb v : (Fin 6 → ℝ) → ℝ}
    (ha : idxGetG (m ++ acc) a = some fa) (hb : idxGetG (m ++ acc) b = some fb)
    (hv : v = fun x => fa x + fb x)
    (hrest : FoldI evalLpFunI ns ((v :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mk2 2 a b :: ns) (m ++ acc) = some res := by
  have h1 : evalLpFunI (m ++ acc) (mk2 2 a b) = some v := by
    simp only [evalLpFunI, evalLpFun, mk2, ha, hb, hv]
  exact fold_cons_eq h1 hrest

private theorem lp_sub {a b : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa fb v : (Fin 6 → ℝ) → ℝ}
    (ha : idxGetG (m ++ acc) a = some fa) (hb : idxGetG (m ++ acc) b = some fb)
    (hv : v = fun x => fa x - fb x)
    (hrest : FoldI evalLpFunI ns ((v :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mk2 3 a b :: ns) (m ++ acc) = some res := by
  have h1 : evalLpFunI (m ++ acc) (mk2 3 a b) = some v := by
    simp only [evalLpFunI, evalLpFun, mk2, ha, hb, hv]
  exact fold_cons_eq h1 hrest

private theorem lp_mul {a b : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa fb v : (Fin 6 → ℝ) → ℝ}
    (ha : idxGetG (m ++ acc) a = some fa) (hb : idxGetG (m ++ acc) b = some fb)
    (hv : v = fun x => fa x * fb x)
    (hrest : FoldI evalLpFunI ns ((v :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mk2 4 a b :: ns) (m ++ acc) = some res := by
  have h1 : evalLpFunI (m ++ acc) (mk2 4 a b) = some v := by
    simp only [evalLpFunI, evalLpFun, mk2, ha, hb, hv]
  exact fold_cons_eq h1 hrest

private theorem lp_inv {a : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa v : (Fin 6 → ℝ) → ℝ}
    (ha : idxGetG (m ++ acc) a = some fa)
    (hv : v = fun x => (fa x)⁻¹)
    (hrest : FoldI evalLpFunI ns ((v :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mk2 5 a 0 :: ns) (m ++ acc) = some res := by
  have h1 : evalLpFunI (m ++ acc) (mk2 5 a 0) = some v := by
    simp only [evalLpFunI, evalLpFun, mk2, ha, hv]
  exact fold_cons_eq h1 hrest

private theorem lp_atan {a : Nat} {ns : List (OxI.NNode 6)}
    {m acc res : List ((Fin 6 → ℝ) → ℝ)} {fa v : (Fin 6 → ℝ) → ℝ}
    (ha : idxGetG (m ++ acc) a = some fa)
    (hv : v = fun x => Real.arctan (fa x))
    (hrest : FoldI evalLpFunI ns ((v :: m) ++ acc) = some res) :
    FoldI evalLpFunI (mk2 11 a 0 :: ns) (m ++ acc) = some res := by
  have h1 : evalLpFunI (m ++ acc) (mk2 11 a 0) = some v := by
    simp only [evalLpFunI, evalLpFun, mk2, ha, hv]
  exact fold_cons_eq h1 hrest

private theorem cycPerm_lt_w (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega

private theorem cycPerm_sumX_w (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 =>
    change x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 = sumX x
    unfold sumX
    ring
  | 1 =>
    change x 1 * x 1 + x 2 * x 2 + x 0 * x 0 + x 4 * x 4 + x 5 * x 5 + x 3 * x 3 = sumX x
    unfold sumX
    ring
  | 2 =>
    change x 2 * x 2 + x 0 * x 0 + x 1 * x 1 + x 5 * x 5 + x 3 * x 3 + x 4 * x 4 = sumX x
    unfold sumX
    ring
  | _ + 3 => omega

private theorem cycPerm_deltaX_w (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) =
      deltaXY x := by
  match k with
  | 0 => rfl
  | 1 => change deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
    deltaXY x; unfold deltaXY deltaX; ring
  | 2 => change deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
    deltaXY x; unfold deltaXY deltaX; ring
  | _ + 3 => omega

private theorem cycDihY_eq_w (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x := by
  match k with | 0 | 1 | 2 => rfl | _ + 3 => omega

/-- Dihedral tangent ratio `t_k(x) = -deltaX4(perm_k(x)) / (2 * y_{i1} * sqrt(deltaXY x))`. -/
noncomputable def cycDihTan (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm k
  let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
  -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
    (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹

/-- Pointwise weak fold of `lpDihBlock`: requires ONLY the shift condition for the actual `tag`. -/
theorem fold_lpDihBlock_pt
    (k : Nat) (hk : k < 3) (tag : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x : Fin 6 → ℝ,
        (∀ i : Fin 6, 0 < x i) →
        0 < deltaXY x →
        (tag = 1 → cycDihTan k x < 1) →
        (tag ≠ 0 → tag ≠ 1 → -1 < cycDihTan k x) →
        f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt_w k hk
  unfold lpDihBlock
  generalize hperm : cycPerm k = tup at hlt ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  set base := acc.length
  have hbase : 51 ≤ base := hinv.hlen51
  have hbl : acc.length = base := rfl
  let X1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * x ⟨i1, h1⟩
  let X2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i2, h2⟩ * x ⟨i2, h2⟩
  let X3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i3, h3⟩ * x ⟨i3, h3⟩
  let X4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i4, h4⟩ * x ⟨i4, h4⟩
  let X5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i5, h5⟩ * x ⟨i5, h5⟩
  let X6 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i6, h6⟩ * x ⟨i6, h6⟩
  have hx1 : idxGetG acc (6 + i1) = some X1 := hinv.hx ⟨i1, h1⟩
  have hx2 : idxGetG acc (6 + i2) = some X2 := hinv.hx ⟨i2, h2⟩
  have hx3 : idxGetG acc (6 + i3) = some X3 := hinv.hx ⟨i3, h3⟩
  have hx4 : idxGetG acc (6 + i4) = some X4 := hinv.hx ⟨i4, h4⟩
  have hx5 : idxGetG acc (6 + i5) = some X5 := hinv.hx ⟨i5, h5⟩
  have hx6 : idxGetG acc (6 + i6) = some X6 := hinv.hx ⟨i6, h6⟩
  have hy1 : idxGetG acc i1 = some (fun x => x ⟨i1, h1⟩) := hinv.hy ⟨i1, h1⟩
  obtain ⟨n0, hn0⟩ := opaque_fn (fun x => X5 x - X3 x)
  obtain ⟨n1, hn1⟩ := opaque_fn (fun x => X2 x - X6 x)
  obtain ⟨n2, hn2⟩ := opaque_fn (fun x => n0 x * n1 x)
  obtain ⟨n3, hn3⟩ := opaque_fn (fun x => X4 x * 3)
  obtain ⟨n4, hn4⟩ := opaque_fn (fun x => X1 x * 2)
  obtain ⟨n5, hn5⟩ := opaque_fn (fun x => sumX x - n4 x)
  obtain ⟨n6, hn6⟩ := opaque_fn (fun x => n5 x - n3 x)
  obtain ⟨n7, hn7⟩ := opaque_fn (fun x => X1 x * n6 x)
  obtain ⟨n8, hn8⟩ := opaque_fn (fun x => n2 x + n7 x)
  obtain ⟨n9, hn9⟩ := opaque_fn (fun x => 0 - n8 x)
  obtain ⟨n10, hn10⟩ := opaque_fn (fun x => x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2))
  obtain ⟨n11, hn11⟩ := opaque_fn (fun x => (n10 x)⁻¹)
  obtain ⟨n12, hn12⟩ := opaque_fn (fun x => n9 x * n11 x)
  let coreOut : List ((Fin 6 → ℝ) → ℝ) := [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  have hcore : FoldI evalLpFunI
      [mk2 3 (6 + i5) (6 + i3), mk2 3 (6 + i2) (6 + i6), mk2 4 base (base + 1),
       mk2 4 (6 + i4) 15, mk2 4 (6 + i1) 14, mk2 3 49 (base + 4), mk2 3 (base + 5) (base + 3),
       mk2 4 (6 + i1) (base + 6), mk2 2 (base + 2) (base + 7), mk2 3 12 (base + 8),
       mk2 4 i1 50, mk2 5 (base + 10) 0, mk2 4 (base + 9) (base + 11)] acc = some (coreOut ++ acc)
         := by
    rw [show acc = [] ++ acc from rfl]
    refine
      lp_sub (lp_old hbl (by omega) hx5) (lp_old hbl (by omega) hx3) hn0 <|
      lp_sub (lp_old hbl (by omega) hx2) (lp_old hbl (by omega) hx6) hn1 <|
      lp_mul (lp_new0 hbl) (lp_new hbl) hn2 <|
      lp_mul (lp_old hbl (by omega) hx4) (lp_old hbl (by omega) hinv.hc3) hn3 <|
      lp_mul (lp_old hbl (by omega) hx1) (lp_old hbl (by omega) hinv.hc2) hn4 <|
      lp_sub (lp_old hbl (by omega) hinv.hS) (lp_new hbl) hn5 <|
      lp_sub (lp_new hbl) (lp_new hbl) hn6 <|
      lp_mul (lp_old hbl (by omega) hx1) (lp_new hbl) hn7 <|
      lp_add (lp_new hbl) (lp_new hbl) hn8 <|
      lp_sub (lp_old hbl (by omega) hinv.hc0) (lp_new hbl) hn9 <|
      lp_mul (lp_old hbl (by omega) hy1) (lp_old hbl (by omega) hinv.h2SqrtD) hn10 <|
      lp_inv (lp_new hbl) hn11 <|
      lp_mul (lp_new hbl) (lp_new hbl) hn12 rfl
  have hn8_eq : ∀ x, n8 x = deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x) := fun x => by
    have hS := cycPerm_sumX_w k hk x; rw [hperm] at hS; dsimp only at hS
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hS
    simp only [hn8, hn2, hn0, hn1, hn7, hn6, hn5, hn4, hn3]; rw [← hS]; unfold deltaX4; ring
  have hn12_eq : ∀ x, n12 x = cycDihTan k x := fun x => by
    unfold cycDihTan; rw [hperm]; dsimp only
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte, hn12, hn9, hn11, hn10, hn8_eq x, zero_sub, X1,
      X2, X3, X4, X5, X6]
  have hplain_eq : ∀ x, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x → Real.pi / 2 + Real.arctan (n12 x) =
    cycDihY k x := fun x hcoord hDpos => by
    have hypos := hcoord ⟨i1, h1⟩
    have hsym := cycPerm_deltaX_w k hk x; rw [hperm] at hsym; dsimp only at hsym; simp only [h1, h2,
      h3, h4, h5, h6, ↓reduceDIte] at hsym
    have hdy := cycDihY_eq_w k hk x; rw [hperm] at hdy; dsimp only at hdy; simp only [h1, h2, h3,
      h4, h5, h6, ↓reduceDIte] at hdy
    rw [← hdy, Kepler.Nli.Engines.OxCompact.dihY_eq_atn hypos (by rw [hsym]; exact hDpos), hsym]
    have hsq : x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) *
      deltaXY x) := by
      rw [show (4 : ℝ) * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) = (2 * x ⟨i1, h1⟩) * (2 * x ⟨i1, h1⟩) by ring,
          Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by linarith)]; ring
    simp only [hn12, hn9, hn11, hn10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; rw [hsq]
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte, fold_append, hcore, Option.bind_some]
    obtain ⟨n13, hn13⟩ := opaque_fn (fun x => Real.arctan (n12 x))
    obtain ⟨n14, hn14⟩ := opaque_fn (fun x => Real.pi / 2 + n13 x)
    refine ⟨n14, n13 :: coreOut, ?_, rfl, fun x hc hd _ _ => by
      simp only [hn14, hn13]
      exact hplain_eq x hc hd⟩
    dsimp only [coreOut]
    refine
      lp_atan (lp_new hbl) hn13 <|
      lp_add (lp_old hbl (by omega) hinv.hPi2) (lp_new hbl) hn14 rfl
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte, fold_append, hcore, Option.bind_some]
      obtain ⟨n13, hn13⟩ := opaque_fn (fun x => n12 x + 1)
      obtain ⟨n14, hn14⟩ := opaque_fn (fun x => 1 - n12 x)
      obtain ⟨n15, hn15⟩ := opaque_fn (fun x => (n14 x)⁻¹)
      obtain ⟨n16, hn16⟩ := opaque_fn (fun x => n13 x * n15 x)
      obtain ⟨n17, hn17⟩ := opaque_fn (fun x => Real.arctan (n16 x))
      obtain ⟨n18, hn18⟩ := opaque_fn (fun x => Real.pi / 4 + n17 x)
      refine ⟨n18, [n17, n16, n15, n14, n13] ++ coreOut, ?_, rfl, fun x hc hd hlo _ => ?_⟩
      · dsimp only [coreOut]
        refine
          lp_add (lp_new hbl) (lp_old hbl (by omega) hinv.hc1) hn13 <|
          lp_sub (lp_old hbl (by omega) hinv.hc1) (lp_new hbl) hn14 <|
          lp_inv (lp_new hbl) hn15 <|
          lp_mul (lp_new hbl) (lp_new hbl) hn16 <|
          lp_atan (lp_new hbl) hn17 <|
          lp_add (lp_old hbl (by omega) hinv.hPi4) (lp_new hbl) hn18 rfl
      · simp only [hn18, hn17, hn16, hn15, hn14, hn13]
        rw [arctan_shift_lo (by rw [hn12_eq]; exact hlo (by simpa using ht1))]; exact hplain_eq x hc
          hd
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
      obtain ⟨n13, hn13⟩ := opaque_fn (fun x => n12 x - 1)
      obtain ⟨n14, hn14⟩ := opaque_fn (fun x => n12 x + 1)
      obtain ⟨n15, hn15⟩ := opaque_fn (fun x => (n14 x)⁻¹)
      obtain ⟨n16, hn16⟩ := opaque_fn (fun x => n13 x * n15 x)
      obtain ⟨n17, hn17⟩ := opaque_fn (fun x => Real.arctan (n16 x))
      obtain ⟨n18, hn18⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (Real.pi / 4) * 3)
      obtain ⟨n19, hn19⟩ := opaque_fn (fun x => n18 x + n17 x)
      refine ⟨n19, [n18, n17, n16, n15, n14, n13] ++ coreOut, ?_, rfl, fun x hc hd _ hhi => ?_⟩
      · dsimp only [coreOut]
        refine
          lp_sub (lp_new hbl) (lp_old hbl (by omega) hinv.hc1) hn13 <|
          lp_add (lp_new hbl) (lp_old hbl (by omega) hinv.hc1) hn14 <|
          lp_inv (lp_new hbl) hn15 <|
          lp_mul (lp_new hbl) (lp_new hbl) hn16 <|
          lp_atan (lp_new hbl) hn17 <|
          lp_mul (lp_old hbl (by omega) hinv.hPi4) (lp_old hbl (by omega) hinv.hc3) hn18 <|
          lp_add (lp_new hbl) (lp_new hbl) hn19 rfl
      · simp only [hn19, hn18, hn17, hn16, hn15, hn14, hn13]
        rw [arctan_shift_hi (by rw [hn12_eq]; exact hhi (by simpa using ht0) (by simpa using ht1))];
          exact hplain_eq x hc hd

/-! ## 2. Pointwise Weak Fold of `mkEulerTaumNodes` & `mkDirtyDerivNodes 0 false` -/

theorem fold_mkEulerTaumNodes_pt
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ,
        (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
          →
        0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4)
          (x 5) →
        (sig % 4 = 1 → cycDihTan 0 x < 1) → (sig % 4 ≠ 0 → sig % 4 ≠ 1 → -1 < cycDihTan 0 x) →
        ((sig / 4) % 4 = 1 → cycDihTan 1 x < 1) → ((sig / 4) % 4 ≠ 0 → (sig / 4) % 4 ≠ 1 → -1 <
          cycDihTan 1 x) →
        ((sig / 16) % 4 = 1 → cycDihTan 2 x < 1) → ((sig / 16) % 4 ≠ 0 → (sig / 16) % 4 ≠ 1 → -1 <
          cycDihTan 2 x) →
        ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) :=
          by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  have hy0 := hinv0.hy 0; have hy1 := hinv0.hy 1; have hy2 := hinv0.hy 2
  obtain ⟨n51, h_n51⟩ := opaque_fn (fun x => x 1 * x 2); obtain ⟨n52, h_n52⟩ := opaque_fn (fun x =>
    x 0 * n51 x)
  obtain ⟨n53, h_n53⟩ := opaque_fn (fun x => n52 x * 2)
  obtain ⟨n54, h_n54⟩ := opaque_fn (fun x => x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3))
  obtain ⟨n55, h_n55⟩ := opaque_fn (fun x => x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))
  obtain ⟨n56, h_n56⟩ := opaque_fn (fun x => n54 x + n55 x)
  obtain ⟨n57, h_n57⟩ := opaque_fn (fun x => x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
  obtain ⟨n58, h_n58⟩ := opaque_fn (fun x => n56 x + n57 x); obtain ⟨n59, h_n59⟩ := opaque_fn (fun x
    => n53 x + n58 x)
  obtain ⟨n60, h_n60⟩ := opaque_fn (fun x => (n59 x)⁻¹); obtain ⟨n61, h_n61⟩ := opaque_fn (fun x =>
    Real.sqrt (deltaXY x) * n60 x)
  obtain ⟨n62, h_n62⟩ := opaque_fn (fun x => Real.arctan (n61 x)); obtain ⟨n63, h_n63⟩ := opaque_fn
    (fun x => n62 x * 2)
  let mSol : List ((Fin 6 → ℝ) → ℝ) := [n63, n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52,
    n51]
  have hfoldSol : FoldI evalLpFunI
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 = some
         (mSol ++ acc0) := by
    rw [show acc0 = [] ++ acc0 from rfl]
    refine
      lp_mul (lp_old hlen0 (by omega) hy1) (lp_old hlen0 (by omega) hy2) h_n51 <|
      lp_mul (lp_old hlen0 (by omega) hy0) (lp_new0 hlen0) h_n52 <|
      lp_mul (lp_new hlen0 (j := 1)) (lp_old hlen0 (by omega) hinv0.hc2) h_n53 <|
      lp_mul (lp_old hlen0 (by omega) hy0) (lp_old hlen0 (by omega) hinv0.ha1) h_n54 <|
      lp_mul (lp_old hlen0 (by omega) hy1) (lp_old hlen0 (by omega) hinv0.ha2) h_n55 <|
      lp_add (lp_new hlen0 (j := 3)) (lp_new hlen0 (j := 4)) h_n56 <|
      lp_mul (lp_old hlen0 (by omega) hy2) (lp_old hlen0 (by omega) hinv0.ha3) h_n57 <|
      lp_add (lp_new hlen0 (j := 5)) (lp_new hlen0 (j := 6)) h_n58 <|
      lp_add (lp_new hlen0 (j := 2)) (lp_new hlen0 (j := 7)) h_n59 <|
      lp_inv (lp_new hlen0 (j := 8)) h_n60 <|
      lp_mul (lp_old hlen0 (by omega) hinv0.hsqrtD) (lp_new hlen0 (j := 9)) h_n61 <|
      lp_atan (lp_new hlen0 (j := 10)) h_n62 <|
      lp_mul (lp_new hlen0 (j := 11)) (lp_old hlen0 (by omega) hinv0.hc2) h_n63 rfl
  set accS := mSol ++ acc0; have hinvS : LpDeltaInv accS := hinv0.append mSol; have hlenS :
    accS.length = 64 := by simp [accS, mSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [idxGetG_new mSol acc0 hlen0 (by omega) (by simp [mSol])]
    rfl
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64; set b1 := b0 + (lpDihBlock 0 t0 b0).length; set b2 := b1 + (lpDihBlock 1 t1
    b1).length; set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_pt 0 (by omega) t0 accS hinvS; rw
    [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS; have hinvD0 : LpDeltaInv accD0 := hinvS.append _; have hlenD0 :
    accD0.length = b1 := by simp only [accD0, List.length_append, hld0, hlenS, b1, b0]; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_pt 1 (by omega) t1 accD0 hinvD0; rw
    [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0; have hinvD1 : LpDeltaInv accD1 := hinvD0.append _; have hlenD1
    : accD1.length = b2 := by simp only [accD1, List.length_append, hld1, hlenD0, b2]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_pt 2 (by omega) t2 accD1 hinvD1; rw
    [hlenD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1; have hinvD2 : LpDeltaInv accD2 := hinvD1.append _; have hlenD2
    : accD2.length = b := by simp only [accD2, List.length_append, hld2, hlenD1, b]; omega
  have hget_63 : idxGetG accD2 63 = some n63 := by
    rw [show accD2 = ((fd2 :: md2) ++ (fd1 :: md1) ++ (fd0 :: md0)) ++ accS by simp [accD2, accD1,
      accD0, List.append_assoc],
        idxGetG_append _ accS 63 (by omega), hget63]
  have hget_d0 : idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 := by
    rw [show accD2 = ((fd2 :: md2) ++ (fd1 :: md1)) ++ accD0 by simp [accD2, accD1,
      List.append_assoc],
        idxGetG_append _ accD0 _ (by simp only [List.length_cons] at hld0; omega),
        show b0 + (lpDihBlock 0 t0 b0).length - 1 = accS.length + md0.length by
          simp only [List.length_cons] at hld0
          omega]
    exact get_head_lp fd0 md0 accS
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [show accD2 = (fd2 :: md2) ++ accD1 from rfl, idxGetG_append _ accD1 _ (by
      simp only [List.length_cons] at hld1
      omega),
        show b1 + (lpDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length by
          simp only [List.length_cons] at hld1
          omega]
    exact get_head_lp fd1 md1 accD0
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 := by
    rw [show b2 + (lpDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length by
          simp only [List.length_cons] at hld2
          omega]
    exact get_head_lp fd2 md2 accD1
  obtain ⟨u0, hu0⟩ := opaque_fn (fun x => x 0 - 2)
  obtain ⟨u1, hu1f⟩ := opaque_fn (fun x => u0 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u2, hu2f⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ aDih : ℝ))
  obtain ⟨u3, hu3f⟩ := opaque_fn (fun x => u1 x + u2 x)
  obtain ⟨u4, hu4f⟩ := opaque_fn (fun x => x 1 - 2)
  obtain ⟨u5, hu5f⟩ := opaque_fn (fun x => u4 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u6, hu6f⟩ := opaque_fn (fun x => x 2 - 2)
  obtain ⟨u7, hu7f⟩ := opaque_fn (fun x => u6 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u8, hu8f⟩ := opaque_fn (fun x => fd0 x * u3 x)
  obtain ⟨u9, hu9f⟩ := opaque_fn (fun x => fd1 x * u5 x)
  obtain ⟨u10, hu10f⟩ := opaque_fn (fun x => u8 x + u9 x)
  obtain ⟨u11, hu11f⟩ := opaque_fn (fun x => fd2 x * u7 x)
  obtain ⟨u12, hu12f⟩ := opaque_fn (fun x => u10 x + u11 x)
  obtain ⟨u13, hu13f⟩ := opaque_fn (fun x => n63 x + u12 x)
  obtain ⟨u14, hu14f⟩ := opaque_fn (fun x => u13 x - sol0)
  obtain ⟨u15, hu15f⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c0 : ℝ))
  obtain ⟨u16, hu16f⟩ := opaque_fn (fun x => u14 x + u15 x)
  let mTail : List ((Fin 6 → ℝ) → ℝ) := [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4,
    u3, u2, u1, u0]
  have hfTail : FoldI evalLpFunI
      [mk2 3 0 14, mk2 4 b 22, mkc aDih, mk2 2 (b+1) (b+2), mk2 3 1 14, mk2 4 (b+4) 22,
       mk2 3 2 14, mk2 4 (b+6) 22, mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3),
       mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5), mk2 2 (b+8) (b+9),
       mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7), mk2 2 (b+10) (b+11),
       mk2 2 63 (b+12), mk2 3 (b+13) 20, mkc c0, mk2 2 (b+14) (b+15)] accD2 = some (mTail ++ accD2)
         := by
    have h64b : 64 ≤ b := by simp [b, b2, b1, b0]; omega
    have hd0_lt : b0 + (lpDihBlock 0 t0 b0).length - 1 < b := by
      simp only [List.length_cons] at hld0
      simp [b, b2, b1, b0]; omega
    have hd1_lt : b1 + (lpDihBlock 1 t1 b1).length - 1 < b := by
      simp only [List.length_cons] at hld1
      simp [b, b2, b1, b0]; omega
    have hd2_lt : b2 + (lpDihBlock 2 t2 b2).length - 1 < b := by
      simp only [List.length_cons] at hld2
      omega
    have hdy0 := hinvD2.hy 0; have hdy1 := hinvD2.hy 1; have hdy2 := hinvD2.hy 2
    rw [show accD2 = [] ++ accD2 from rfl]
    refine
      lp_sub (lp_old hlenD2 (by omega) hdy0) (lp_old hlenD2 (by omega) hinvD2.hc2) hu0 <|
      lp_mul (lp_new0 hlenD2) (lp_old hlenD2 (by omega) hinvD2.hRhoSlope) hu1f <|
      lp_c hu2f <|
      lp_add (lp_new hlenD2) (lp_new hlenD2) hu3f <|
      lp_sub (lp_old hlenD2 (by omega) hdy1) (lp_old hlenD2 (by omega) hinvD2.hc2) hu4f <|
      lp_mul (lp_new hlenD2) (lp_old hlenD2 (by omega) hinvD2.hRhoSlope) hu5f <|
      lp_sub (lp_old hlenD2 (by omega) hdy2) (lp_old hlenD2 (by omega) hinvD2.hc2) hu6f <|
      lp_mul (lp_new hlenD2) (lp_old hlenD2 (by omega) hinvD2.hRhoSlope) hu7f <|
      lp_mul (lp_old hlenD2 hd0_lt hget_d0) (lp_new hlenD2) hu8f <|
      lp_mul (lp_old hlenD2 hd1_lt hget_d1) (lp_new hlenD2) hu9f <|
      lp_add (lp_new hlenD2) (lp_new hlenD2) hu10f <|
      lp_mul (lp_old hlenD2 hd2_lt hget_d2) (lp_new hlenD2) hu11f <|
      lp_add (lp_new hlenD2) (lp_new hlenD2) hu12f <|
      lp_add (lp_old hlenD2 (by omega) hget_63) (lp_new hlenD2) hu13f <|
      lp_sub (lp_new hlenD2) (lp_old hlenD2 (by omega) hinvD2.hSol0) hu14f <|
      lp_c hu15f <|
      lp_add (lp_new hlenD2) (lp_new hlenD2) hu16f rfl
  set accT := mTail ++ accD2; have hinvT : LpPreludeInv accT := (hinvD2.append mTail).toLpPreludeInv
  have hlenT : accT.length = b + 17 := by simp [accT, mTail, hlenD2]
  have htopT : idxGetG accT (accT.length - 1) = some u16 := by
    simp only [accT, mTail, List.cons_append, List.length_cons, Nat.add_sub_cancel]
    exact idxGetG_cons_top u16 _
  obtain ⟨fOut, mOut, hfAff, _, hfOut_eq⟩ := fold_appendAffineTerms cy 0 accT u16 hinvT htopT
  rw [hlenT, show b + 17 - 1 = b + 16 by omega] at hfAff
  refine ⟨fOut, mOut, ?_, fun x hc hd hu1 hu2 hu3 hea hlo0 hhi0 hlo1 hhi1 hlo2 hhi2 => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
    (fold_append_chain (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2) hfTail) hfAff
    unfold mkEulerTaumNodes; dsimp only; simp only [List.append_assoc] at hall ⊢; exact hall
  · rw [hfOut_eq x]
    have hsum : (∑ i : Fin 6, if 0 ≤ (i : Nat) then x i * (qrToQ (cy i) : ℝ) else 0) = ∑ i : Fin 6,
      x i * (qrToQ (cy i) : ℝ) :=
      Finset.sum_congr rfl fun _ _ => by simp
    have ht_eq := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (hc 0)
      (hc 1) (hc 2) hu1 hu2 hu3 hea hd
    have hn59 : n59 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by unfold twoEulerAY; simp
      only [h_n59, h_n58, h_n57, h_n56, h_n55, h_n54, h_n53, h_n52, h_n51]
    simp only [eulerTaumTarget, hu16f, hu15f, hu14f, hu13f, hu12f, hu11f, hu10f, hu9f, hu8f, hu7f,
      hu6f, hu5f, hu4f, hu3f, hu2f, hu1f, hu0,
      h_n63, h_n62, h_n61, h_n60, hn59, show deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
        from rfl,
      hfd0_eq x hc hd hlo0 hhi0, hfd1_eq x hc hd hlo1 hhi1, hfd2_eq x hc hd hlo2 hhi2, cycDihY,
        div_eq_mul_inv] at ht_eq ⊢
    linarith [ht_eq, hsum]

private theorem fold_dirty0_G (b : Nat) (accD43 : List ((Fin 6 → ℝ) → ℝ))
    (hinvD43 : LpDeltaInv accD43) (hb4_eq : accD43.length = b + 1 + 12 + 2 + 27)
    (finv1 finv2 fd41 fd42 fd43 : (Fin 6 → ℝ) → ℝ)
    (hget_inv1 : idxGetG accD43 (b + 1 + 12) = some finv1)
    (hget_inv2 : idxGetG accD43 (b + 1 + 12 + 1) = some finv2)
    (hget_d41 : idxGetG accD43 (b + 1 + 12 + 2 + 8) = some fd41)
    (hget_d42 : idxGetG accD43 (b + 1 + 12 + 2 + 17) = some fd42)
    (hget_d43 : idxGetG accD43 (b + 1 + 12 + 2 + 26) = some fd43) :
    let b4 := b + 1 + 12 + 2 + 27
    ∃ (g13 g21 g29 : (Fin 6 → ℝ) → ℝ) (mG : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        [mk2 4 6 15, mk2 4 9 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1), mk2 3 12 (b4+3), mk2 2 7 11, mk2
            3 (b4+5) 6,
         mk2 4 (b4+6) (b + 1 + 12), mk2 2 8 10, mk2 3 (b4+8) 6, mk2 4 (b4+9) (b + 1 + 12 + 1), mk2 2
           (b4+7) (b4+10),
         mk2 4 (b + 1 + 12 + 2 + 8) (b4+11), mk2 2 (b4+4) (b4+12), mk2 5 1 0, mk2 4 0 (b4+14), mk2 3
           7 8,
         mk2 2 (b4+16) 9, mk2 3 12 (b4+17), mk2 4 (b + 1 + 12 + 2 + 17) (b4+7), mk2 2 (b4+18)
           (b4+19), mk2 4 (b4+15) (b4+20),
         mk2 5 2 0, mk2 4 0 (b4+22), mk2 3 8 7, mk2 2 (b4+24) 9, mk2 3 12 (b4+25), mk2 4 (b + 1 + 12
           + 2 + 26) (b4+10),
         mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)] accD43 = some (mG ++ accD43) ∧
      mG.length = 30 ∧
      idxGetG (mG ++ accD43) (b4 + 13) = some g13 ∧
      idxGetG (mG ++ accD43) (b4 + 21) = some g21 ∧
      idxGetG (mG ++ accD43) (b4 + 29) = some g29 ∧
      (∀ x : Fin 6 → ℝ,
        let X1 := x 0 * x 0; let X2 := x 1 * x 1; let X3 := x 2 * x 2
        let X4 := x 3 * x 3; let X5 := x 4 * x 4; let X6 := x 5 * x 5
        g13 x = -(-2 * X1 + X2 + X3 - 2 * X4 + X5 + X6) +
          fd41 x * ((X2 + X6 - X1) * finv1 x + (X3 + X5 - X1) * finv2 x) ∧
        g21 x = (x 0 * (x 1)⁻¹) * (-(X2 - X3 + X4) + fd42 x * ((X2 + X6 - X1) * finv1 x)) ∧
        g29 x = (x 0 * (x 2)⁻¹) * (-(X3 - X2 + X4) + fd43 x * ((X3 + X5 - X1) * finv2 x))) := by
  set b4 := b + 1 + 12 + 2 + 27
  have hb51 : 51 ≤ b4 := by have := hinvD43.hlen51; omega
  have hx := fun j : Fin 6 => hinvD43.hx j; have hy := fun j : Fin 6 => hinvD43.hy j
  let X1 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0; let X2 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1
  let X3 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2; let X4 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3
  let X5 : (Fin 6 → ℝ) → ℝ := fun x => x 4 * x 4; let X6 : (Fin 6 → ℝ) → ℝ := fun x => x 5 * x 5
  obtain ⟨g0, h_g0⟩ := opaque_fn (fun x => X1 x * 3); obtain ⟨g1, h_g1⟩ := opaque_fn (fun x => X4 x
    * 3)
  obtain ⟨g2, h_g2⟩ := opaque_fn (fun x => sumX x - g0 x); obtain ⟨g3, h_g3⟩ := opaque_fn (fun x =>
    g2 x - g1 x)
  obtain ⟨g4, h_g4⟩ := opaque_fn (fun x => 0 - g3 x); obtain ⟨g5, h_g5⟩ := opaque_fn (fun x => X2 x
    + X6 x)
  obtain ⟨g6, h_g6⟩ := opaque_fn (fun x => g5 x - X1 x); obtain ⟨g7, h_g7⟩ := opaque_fn (fun x => g6
    x * finv1 x)
  obtain ⟨g8, h_g8⟩ := opaque_fn (fun x => X3 x + X5 x); obtain ⟨g9, h_g9⟩ := opaque_fn (fun x => g8
    x - X1 x)
  obtain ⟨g10, h_g10⟩ := opaque_fn (fun x => g9 x * finv2 x); obtain ⟨g11, h_g11⟩ := opaque_fn (fun
    x => g7 x + g10 x)
  obtain ⟨g12, h_g12⟩ := opaque_fn (fun x => fd41 x * g11 x); obtain ⟨g13, h_g13⟩ := opaque_fn (fun
    x => g4 x + g12 x)
  obtain ⟨g14, h_g14⟩ := opaque_fn (fun x => (x 1)⁻¹); obtain ⟨g15, h_g15⟩ := opaque_fn (fun x => x
    0 * g14 x)
  obtain ⟨g16, h_g16⟩ := opaque_fn (fun x => X2 x - X3 x); obtain ⟨g17, h_g17⟩ := opaque_fn (fun x
    => g16 x + X4 x)
  obtain ⟨g18, h_g18⟩ := opaque_fn (fun x => 0 - g17 x); obtain ⟨g19, h_g19⟩ := opaque_fn (fun x =>
    fd42 x * g7 x)
  obtain ⟨g20, h_g20⟩ := opaque_fn (fun x => g18 x + g19 x); obtain ⟨g21, h_g21⟩ := opaque_fn (fun x
    => g15 x * g20 x)
  obtain ⟨g22, h_g22⟩ := opaque_fn (fun x => (x 2)⁻¹); obtain ⟨g23, h_g23⟩ := opaque_fn (fun x => x
    0 * g22 x)
  obtain ⟨g24, h_g24⟩ := opaque_fn (fun x => X3 x - X2 x); obtain ⟨g25, h_g25⟩ := opaque_fn (fun x
    => g24 x + X4 x)
  obtain ⟨g26, h_g26⟩ := opaque_fn (fun x => 0 - g25 x); obtain ⟨g27, h_g27⟩ := opaque_fn (fun x =>
    fd43 x * g10 x)
  obtain ⟨g28, h_g28⟩ := opaque_fn (fun x => g26 x + g27 x); obtain ⟨g29, h_g29⟩ := opaque_fn (fun x
    => g23 x * g28 x)
  let mG : List ((Fin 6 → ℝ) → ℝ) :=
    [g29, g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14,
     g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0]
  have hfG : FoldI evalLpFunI
      [mk2 4 6 15, mk2 4 9 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1), mk2 3 12 (b4+3), mk2 2 7 11, mk2 3
          (b4+5) 6,
       mk2 4 (b4+6) (b + 1 + 12), mk2 2 8 10, mk2 3 (b4+8) 6, mk2 4 (b4+9) (b + 1 + 12 + 1), mk2 2
         (b4+7) (b4+10),
       mk2 4 (b + 1 + 12 + 2 + 8) (b4+11), mk2 2 (b4+4) (b4+12), mk2 5 1 0, mk2 4 0 (b4+14), mk2 3 7
         8,
       mk2 2 (b4+16) 9, mk2 3 12 (b4+17), mk2 4 (b + 1 + 12 + 2 + 17) (b4+7), mk2 2 (b4+18) (b4+19),
         mk2 4 (b4+15) (b4+20),
       mk2 5 2 0, mk2 4 0 (b4+22), mk2 3 8 7, mk2 2 (b4+24) 9, mk2 3 12 (b4+25), mk2 4 (b + 1 + 12 +
         2 + 26) (b4+10),
       mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)] accD43 = some (mG ++ accD43) := by
    rw [show accD43 = [] ++ accD43 from rfl]
    refine
      lp_mul (lp_old hb4_eq (by omega) (hx 0)) (lp_old hb4_eq (by omega) hinvD43.hc3) h_g0 <|
      lp_mul (lp_old hb4_eq (by omega) (hx 3)) (lp_old hb4_eq (by omega) hinvD43.hc3) h_g1 <|
      lp_sub (lp_old hb4_eq (by omega) hinvD43.hS) (lp_new0 hb4_eq) h_g2 <|
      lp_sub (lp_new hb4_eq) (lp_new hb4_eq) h_g3 <|
      lp_sub (lp_old hb4_eq (by omega) hinvD43.hc0) (lp_new hb4_eq) h_g4 <|
      lp_add (lp_old hb4_eq (by omega) (hx 1)) (lp_old hb4_eq (by omega) (hx 5)) h_g5 <|
      lp_sub (lp_new hb4_eq) (lp_old hb4_eq (by omega) (hx 0)) h_g6 <|
      lp_mul (lp_new hb4_eq) (lp_old hb4_eq (by omega) hget_inv1) h_g7 <|
      lp_add (lp_old hb4_eq (by omega) (hx 2)) (lp_old hb4_eq (by omega) (hx 4)) h_g8 <|
      lp_sub (lp_new hb4_eq) (lp_old hb4_eq (by omega) (hx 0)) h_g9 <|
      lp_mul (lp_new hb4_eq) (lp_old hb4_eq (by omega) hget_inv2) h_g10 <|
      lp_add (lp_new hb4_eq) (lp_new hb4_eq) h_g11 <|
      lp_mul (lp_old hb4_eq (by omega) hget_d41) (lp_new hb4_eq) h_g12 <|
      lp_add (lp_new hb4_eq) (lp_new hb4_eq) h_g13 <|
      lp_inv (lp_old hb4_eq (by omega) (hy 1)) h_g14 <|
      lp_mul (lp_old hb4_eq (by omega) (hy 0)) (lp_new hb4_eq) h_g15 <|
      lp_sub (lp_old hb4_eq (by omega) (hx 1)) (lp_old hb4_eq (by omega) (hx 2)) h_g16 <|
      lp_add (lp_new hb4_eq) (lp_old hb4_eq (by omega) (hx 3)) h_g17 <|
      lp_sub (lp_old hb4_eq (by omega) hinvD43.hc0) (lp_new hb4_eq) h_g18 <|
      lp_mul (lp_old hb4_eq (by omega) hget_d42) (lp_new hb4_eq) h_g19 <|
      lp_add (lp_new hb4_eq) (lp_new hb4_eq) h_g20 <|
      lp_mul (lp_new hb4_eq) (lp_new hb4_eq) h_g21 <|
      lp_inv (lp_old hb4_eq (by omega) (hy 2)) h_g22 <|
      lp_mul (lp_old hb4_eq (by omega) (hy 0)) (lp_new hb4_eq) h_g23 <|
      lp_sub (lp_old hb4_eq (by omega) (hx 2)) (lp_old hb4_eq (by omega) (hx 1)) h_g24 <|
      lp_add (lp_new hb4_eq) (lp_old hb4_eq (by omega) (hx 3)) h_g25 <|
      lp_sub (lp_old hb4_eq (by omega) hinvD43.hc0) (lp_new hb4_eq) h_g26 <|
      lp_mul (lp_old hb4_eq (by omega) hget_d43) (lp_new hb4_eq) h_g27 <|
      lp_add (lp_new hb4_eq) (lp_new hb4_eq) h_g28 <|
      lp_mul (lp_new hb4_eq) (lp_new hb4_eq) h_g29 rfl
  have hg13 : idxGetG (mG ++ accD43) (b4 + 13) = some g13 := by
    dsimp only [mG]
    exact lp_new hb4_eq (j := 13)
  have hg21 : idxGetG (mG ++ accD43) (b4 + 21) = some g21 := by
    dsimp only [mG]
    exact lp_new hb4_eq (j := 21)
  have hg29 : idxGetG (mG ++ accD43) (b4 + 29) = some g29 := by
    dsimp only [mG]
    exact lp_new hb4_eq (j := 29)
  have hS : ∀ x : Fin 6 → ℝ, X1 x + X2 x + X3 x + X4 x + X5 x + X6 x = sumX x := fun _ => by
    unfold sumX
    ring
  refine ⟨g13, g21, g29, mG, hfG, rfl, hg13, hg21, hg29, fun x => ⟨?_, ?_, ?_⟩⟩
  · simp only [h_g13, h_g12, h_g11, h_g10, h_g9, h_g8, h_g7, h_g6, h_g5, h_g4, h_g3, h_g2, h_g1,
    h_g0, ← hS x]
    ring
  · simp only [h_g21, h_g20, h_g19, h_g18, h_g17, h_g16, h_g15, h_g14, h_g7, h_g6, h_g5]; ring
  · simp only [h_g29, h_g28, h_g27, h_g26, h_g25, h_g24, h_g23, h_g22, h_g10, h_g9, h_g8]; ring

private theorem fold_dirty0_mid (b : Nat) (fAtan : (Fin 6 → ℝ) → ℝ) (acc1 : List ((Fin 6 → ℝ) → ℝ))
    (hinv1 : LpDeltaInv acc1) (hb1 : acc1.length = b + 1)
    (hAtan1 : idxGetG acc1 b = some fAtan) :
    let b2 := b + 1 + 12
    let b3 := b2 + 2
    ∃ (finv1 finv2 fd41 fd42 fd43 : (Fin 6 → ℝ) → ℝ) (mMid : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        (upsBlock 6 7 11 (b + 1) ++ upsBlock 6 8 10 (b + 7) ++
         [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] ++
         d4Block 6 7 8 9 10 11 49 b3 ++
         d4Block 7 8 6 10 11 9 49 (b3 + 9) ++
         d4Block 8 6 7 11 9 10 49 (b3 + 18)) acc1 = some (mMid ++ acc1) ∧
      mMid.length = 41 ∧
      idxGetG (mMid ++ acc1) b = some fAtan ∧
      idxGetG (mMid ++ acc1) b2 = some finv1 ∧
      idxGetG (mMid ++ acc1) (b2 + 1) = some finv2 ∧
      idxGetG (mMid ++ acc1) (b3 + 8) = some fd41 ∧
      idxGetG (mMid ++ acc1) (b3 + 17) = some fd42 ∧
      idxGetG (mMid ++ acc1) (b3 + 26) = some fd43 ∧
      (∀ x : Fin 6 → ℝ,
        let X1 := x 0 * x 0; let X2 := x 1 * x 1; let X3 := x 2 * x 2
        let X4 := x 3 * x 3; let X5 := x 4 * x 4; let X6 := x 5 * x 5
        finv1 x = (upsX X1 X2 X6)⁻¹ ∧ finv2 x = (upsX X1 X3 X5)⁻¹ ∧
        fd41 x = deltaX4 X1 X2 X3 X4 X5 X6 ∧
        fd42 x = deltaX4 X2 X3 X1 X5 X6 X4 ∧
        fd43 x = deltaX4 X3 X1 X2 X6 X4 X5) := by
  obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock 0 1 5 acc1 hinv1.toLpPreludeInv; rw [hb1] at hfu1
  set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  set accU1 := (fu1 :: mu1) ++ acc1; have hinvU1 : LpDeltaInv accU1 := hinv1.append _
  have hlenU1 : accU1.length = b + 1 + 6 := by
    simp only [accU1, List.length_append, List.length_cons, hlu1, hb1]
    omega
  obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock 0 2 4 accU1 hinvU1.toLpPreludeInv; rw [hlenU1] at hfu2
  set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
  set accU2 := (fu2 :: mu2) ++ accU1; have hinvU2 : LpDeltaInv accU2 := hinvU1.append _
  have hlenU2 : accU2.length = b + 1 + 12 := by
    simp only [accU2, List.length_append, List.length_cons, hlu2, hlenU1]
    omega
  obtain ⟨finv1, h_inv1⟩ := opaque_fn (fun x => (fu1 x)⁻¹)
  obtain ⟨finv2, h_inv2⟩ := opaque_fn (fun x => (fu2 x)⁻¹)
  have hgu1 : idxGetG accU2 (b + 1 + 5) = some fu1 := by
    rw [show accU2 = (fu2 :: mu2) ++ accU1 from rfl, idxGetG_append _ accU1 _ (by omega),
        show b + 1 + 5 = acc1.length + mu1.length by omega]
    exact get_head_lp fu1 mu1 acc1
  have hgu2 : idxGetG accU2 (b + 1 + 11) = some fu2 := by
    rw [show b + 1 + 11 = accU1.length + mu2.length by omega]; exact get_head_lp fu2 mu2 accU1
  have hfinv : FoldI evalLpFunI [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] accU2 =
      some ([finv2, finv1] ++ accU2) := by
    rw [show accU2 = [] ++ accU2 from rfl]
    exact lp_inv (lp_old hlenU2 (by omega) hgu1) h_inv1 (lp_inv (lp_old hlenU2 (by omega) hgu2)
      h_inv2 rfl)
  set accInv := [finv2, finv1] ++ accU2; have hinvInv : LpDeltaInv accInv := hinvU2.append _
  have hlenInv : accInv.length = b + 1 + 12 + 2 := by
    simp only [accInv, List.length_append, List.length_cons, List.length_nil, hlenU2]
    omega
  have hpermS1 : ∀ x : Fin 6 → ℝ, x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 *
    x 5 = sumX x :=
    fun _ => by unfold sumX; ring
  obtain ⟨md41, hfd41, hld41⟩ := fold_d4Block 0 1 2 3 4 5 49 accInv hinvInv.toLpPreludeInv
    hinvInv.hS
    (by have := hinvInv.hlen51; omega) hpermS1
  rw [hlenInv] at hfd41; set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2
    * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  set accD41 := (fd41 :: md41) ++ accInv; have hinvD41 : LpDeltaInv accD41 := hinvInv.append _
  have hlenD41 : accD41.length = b + 1 + 12 + 2 + 9 := by
    simp only [accD41, List.length_append, List.length_cons, hld41, hlenInv]
    omega
  obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block 1 2 0 4 5 3 49 accD41 hinvD41.toLpPreludeInv
    hinvD41.hS
    (by have := hinvD41.hlen51; omega) (fun _ => by unfold sumX; ring)
  rw [hlenD41] at hfd42; set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0
    * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)
  set accD42 := (fd42 :: md42) ++ accD41; have hinvD42 : LpDeltaInv accD42 := hinvD41.append _
  have hlenD42 : accD42.length = b + 1 + 12 + 2 + 18 := by
    simp only [accD42, List.length_append, List.length_cons, hld42, hlenD41]
    omega
  obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block 2 0 1 5 3 4 49 accD42 hinvD42.toLpPreludeInv
    hinvD42.hS
    (by have := hinvD42.hlen51; omega) (fun _ => by unfold sumX; ring)
  rw [hlenD42] at hfd43; set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1
    * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)
  set mMid := (fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41) ++ [finv2, finv1] ++ (fu2 :: mu2)
    ++ (fu1 :: mu1)
  have hlenMid : mMid.length = 41 := by
    simp only [mMid, List.length_append, List.length_cons, List.length_nil, hlu1, hlu2, hld41,
      hld42, hld43]
  have hacc_eq : mMid ++ acc1 = (fd43 :: md43) ++ accD42 := by
    simp only [mMid, accD42, accD41, accInv, accU2, accU1, List.append_assoc]
  have hD43_to_D42 : ∀ i < b + 1 + 12 + 2 + 18, idxGetG ((fd43 :: md43) ++ accD42) i = idxGetG
    accD42 i :=
    fun i hi => idxGetG_append (fd43 :: md43) accD42 i (hlenD42 ▸ hi)
  have hD42_to_D41 : ∀ i < b + 1 + 12 + 2 + 9, idxGetG accD42 i = idxGetG accD41 i :=
    fun i hi => idxGetG_append (fd42 :: md42) accD41 i (hlenD41 ▸ hi)
  have hD41_to_Inv : ∀ i < b + 1 + 12 + 2, idxGetG accD41 i = idxGetG accInv i :=
    fun i hi => idxGetG_append (fd41 :: md41) accInv i (hlenInv ▸ hi)
  have hInv_to_U2 : ∀ i < b + 1 + 12, idxGetG accInv i = idxGetG accU2 i :=
    fun i hi => idxGetG_append [finv2, finv1] accU2 i (hlenU2 ▸ hi)
  have hU2_to_U1 : ∀ i < b + 1 + 6, idxGetG accU2 i = idxGetG accU1 i :=
    fun i hi => idxGetG_append (fu2 :: mu2) accU1 i (hlenU1 ▸ hi)
  have hget_atan : idxGetG (mMid ++ acc1) b = some fAtan := by
    rw [hacc_eq, hD43_to_D42 _ (by omega), hD42_to_D41 _ (by omega), hD41_to_Inv _ (by omega),
        hInv_to_U2 _ (by omega), hU2_to_U1 _ (by omega), idxGetG_append (fu1 :: mu1) acc1 _ (hb1 ▸
          by omega), hAtan1]
  have hget_inv1 : idxGetG (mMid ++ acc1) (b + 1 + 12) = some finv1 := by
    rw [hacc_eq, hD43_to_D42 _ (by omega), hD42_to_D41 _ (by omega), hD41_to_Inv _ (by omega)]
    exact lp_new0 hlenU2
  have hget_inv2 : idxGetG (mMid ++ acc1) (b + 1 + 12 + 1) = some finv2 := by
    rw [hacc_eq, hD43_to_D42 _ (by omega), hD42_to_D41 _ (by omega), hD41_to_Inv _ (by omega)]
    exact lp_new hlenU2 (j := 1)
  have hget_d41 : idxGetG (mMid ++ acc1) (b + 1 + 12 + 2 + 8) = some fd41 := by
    rw [hacc_eq, hD43_to_D42 _ (by omega), hD42_to_D41 _ (by omega),
        show b + 1 + 12 + 2 + 8 = accInv.length + md41.length by rw [hlenInv, hld41]]
    exact get_head_lp fd41 md41 accInv
  have hget_d42 : idxGetG (mMid ++ acc1) (b + 1 + 12 + 2 + 17) = some fd42 := by
    rw [hacc_eq, hD43_to_D42 _ (by omega),
        show b + 1 + 12 + 2 + 17 = accD41.length + md42.length by rw [hlenD41, hld42]]
    exact get_head_lp fd42 md42 accD41
  have hget_d43 : idxGetG (mMid ++ acc1) (b + 1 + 12 + 2 + 26) = some fd43 := by
    rw [hacc_eq, show b + 1 + 12 + 2 + 26 = accD42.length + md43.length by rw [hlenD42, hld43]]
    exact get_head_lp fd43 md43 accD42
  refine ⟨finv1, finv2, fd41, fd42, fd43, mMid, ?_, hlenMid, hget_atan, hget_inv1, hget_inv2,
    hget_d41, hget_d42, hget_d43, ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
    (fold_append_chain hfu1 hfu2) hfinv) hfd41) hfd42) hfd43
    rw [← hacc_eq] at hall; simp only [List.append_assoc] at hall ⊢; exact hall
  · intro x; simp only [h_inv1, h_inv2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem fold_dirty0_tail (b : Nat) (aDih : OxI.QR)
    (fAtan g13 g21 g29 : (Fin 6 → ℝ) → ℝ) (accG : List ((Fin 6 → ℝ) → ℝ))
    (hinvG : LpDeltaInv accG) (hb5 : accG.length = b + 1 + 12 + 2 + 27 + 30)
    (hget_atan : idxGetG accG b = some fAtan)
    (hg13_G : idxGetG accG (b + 1 + 12 + 2 + 27 + 13) = some g13)
    (hg21_G : idxGetG accG (b + 1 + 12 + 2 + 27 + 21) = some g21)
    (hg29_G : idxGetG accG (b + 1 + 12 + 2 + 27 + 29) = some g29) :
    let b4 := b + 1 + 12 + 2 + 27
    let b5 := b4 + 30
    let b6 := b5 + 9
    let b7 := b6 + 2
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (mTail : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        (rhoBlock 0 b5 ++ rhoBlock 1 (b5 + 3) ++ rhoBlock 2 (b5 + 6) ++
         [mkc aDih, mk2 2 (b5 + 2) b6] ++
         [mk2 4 (b6 + 1) (b4 + 13), mk2 4 (b5 + 5) (b4 + 21), mk2 2 b7 (b7 + 1),
          mk2 4 (b5 + 8) (b4 + 29), mk2 2 (b7 + 2) (b7 + 3), mk2 5 45 0, mk2 4 (b7 + 4) (b7 + 5),
          mk2 2 b (b7 + 6)]) accG = some (ff :: mTail ++ accG) ∧
      (∀ x : Fin 6 → ℝ, ff x = fAtan x +
        ((rho (x 0) + (qrToQ aDih : ℝ)) * g13 x + rho (x 1) * g21 x + rho (x 2) * g29 x) *
        (Real.sqrt (deltaXY x))⁻¹) := by
  set b4 := b + 1 + 12 + 2 + 27; set b5 := b4 + 30; set b6 := b5 + 9; set b7 := b6 + 2
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock 0 accG hinvG.toLpPreludeInv; rw [hb5] at hfr1
  set accR1 := ((fun x => rho (x 0)) :: mr1) ++ accG
  have hinvR1 : LpDeltaInv accR1 := hinvG.append _
  have hlenR1 : accR1.length = b5 + 3 := by
    simp only [accR1, List.length_append, List.length_cons, hlr1, hb5, b5, b4]
    omega
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock 1 accR1 hinvR1.toLpPreludeInv; rw [hlenR1] at hfr2
  set accR2 := ((fun x => rho (x 1)) :: mr2) ++ accR1; have hinvR2 : LpDeltaInv accR2 :=
    hinvR1.append _
  have hlenR2 : accR2.length = b5 + 6 := by
    simp only [accR2, List.length_append, List.length_cons, hlr2, hlenR1]
    omega
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock 2 accR2 hinvR2.toLpPreludeInv; rw [hlenR2] at hfr3
  set accR3 := ((fun x => rho (x 2)) :: mr3) ++ accR2; have hinvR3 : LpDeltaInv accR3 :=
    hinvR2.append _
  have hlenR3 : accR3.length = b6 := by
    simp only [accR3, List.length_append, List.length_cons, hlr3, hlenR2, b6]
    omega
  have hR3_to_G : ∀ idx < b5, idxGetG accR3 idx = idxGetG accG idx := fun idx hi =>
    (idxGetG_append ((fun x => rho (x 2)) :: mr3) accR2 idx (hlenR2 ▸ by omega)).trans
      ((idxGetG_append ((fun x => rho (x 1)) :: mr2) accR1 idx (hlenR1 ▸ by omega)).trans
        (idxGetG_append ((fun x => rho (x 0)) :: mr1) accG idx (hb5 ▸ by omega)))
  have hget_r1 : idxGetG accR3 (b5 + 2) = some (fun x => rho (x 0)) := by
    rw [idxGetG_append ((fun x => rho (x 2)) :: mr3) accR2 _ (hlenR2 ▸ by omega),
        idxGetG_append ((fun x => rho (x 1)) :: mr2) accR1 _ (hlenR1 ▸ by omega),
        show b5 + 2 = accG.length + mr1.length by rw [hb5, hlr1]]
    exact get_head_lp _ mr1 accG
  have hget_r2 : idxGetG accR3 (b5 + 5) = some (fun x => rho (x 1)) := by
    rw [idxGetG_append ((fun x => rho (x 2)) :: mr3) accR2 _ (hlenR2 ▸ by omega),
        show b5 + 5 = accR1.length + mr2.length by rw [hlenR1, hlr2]]
    exact get_head_lp _ mr2 accR1
  have hget_r3 : idxGetG accR3 (b5 + 8) = some (fun x => rho (x 2)) := by
    rw [show b5 + 8 = accR2.length + mr3.length by rw [hlenR2, hlr3]]
    exact get_head_lp _ mr3 accR2
  obtain ⟨faC, h_faC⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ aDih : ℝ))
  obtain ⟨fRho0, h_fRho0⟩ := opaque_fn (fun x => rho (x 0) + faC x)
  have hba : FoldI evalLpFunI [mkc aDih, mk2 2 (b5 + 2) b6] accR3 = some ([fRho0, faC] ++ accR3) :=
    by
    rw [show accR3 = [] ++ accR3 from rfl]
    exact lp_c h_faC (lp_add (lp_old hlenR3 (by omega) hget_r1) (lp_new0 hlenR3) h_fRho0 rfl)
  set accA := [fRho0, faC] ++ accR3; have hinvA : LpDeltaInv accA := hinvR3.append _
  have hlenA : accA.length = b7 := by
    simp only [accA, List.length_append, List.length_cons, List.length_nil, hlenR3, b7]
    omega
  obtain ⟨t0, h_t0⟩ := opaque_fn (fun x => fRho0 x * g13 x); obtain ⟨t1, h_t1⟩ := opaque_fn (fun x
    => rho (x 1) * g21 x)
  obtain ⟨t2, h_t2⟩ := opaque_fn (fun x => t0 x + t1 x); obtain ⟨t3, h_t3⟩ := opaque_fn (fun x =>
    rho (x 2) * g29 x)
  obtain ⟨t4, h_t4⟩ := opaque_fn (fun x => t2 x + t3 x); obtain ⟨t5, h_t5⟩ := opaque_fn (fun x =>
    (Real.sqrt (deltaXY x))⁻¹)
  obtain ⟨t6, h_t6⟩ := opaque_fn (fun x => t4 x * t5 x); obtain ⟨t7, h_t7⟩ := opaque_fn (fun x =>
    fAtan x + t6 x)
  have hfFin : FoldI evalLpFunI
      [mk2 4 (b6 + 1) (b4 + 13), mk2 4 (b5 + 5) (b4 + 21), mk2 2 b7 (b7 + 1),
       mk2 4 (b5 + 8) (b4 + 29), mk2 2 (b7 + 2) (b7 + 3), mk2 5 45 0, mk2 4 (b7 + 4) (b7 + 5),
       mk2 2 b (b7 + 6)] accA = some ([t7, t6, t5, t4, t3, t2, t1, t0] ++ accA) := by
    have hb51 : 51 ≤ b7 := by have := hinvA.hlen51; omega
    have ha_r3 : ∀ i < b6, idxGetG accA i = idxGetG accR3 i := fun i hi => idxGetG_append [fRho0,
      faC] accR3 i (hlenR3 ▸ hi)
    have hge1 : idxGetG accA (b6 + 1) = some fRho0 := lp_new hlenR3 (j := 1)
    have hg13 : idxGetG accA (b4 + 13) = some g13 := (ha_r3 _ (by omega)).trans ((hR3_to_G _ (by
      omega)).trans hg13_G)
    have hg21 : idxGetG accA (b4 + 21) = some g21 := (ha_r3 _ (by omega)).trans ((hR3_to_G _ (by
      omega)).trans hg21_G)
    have hg29 : idxGetG accA (b4 + 29) = some g29 := (ha_r3 _ (by omega)).trans ((hR3_to_G _ (by
      omega)).trans hg29_G)
    have hr2A : idxGetG accA (b5 + 5) = some (fun x => rho (x 1)) := (ha_r3 _ (by omega)).trans
      hget_r2
    have hr3A : idxGetG accA (b5 + 8) = some (fun x => rho (x 2)) := (ha_r3 _ (by omega)).trans
      hget_r3
    have hatA : idxGetG accA b = some fAtan := (ha_r3 _ (by omega)).trans ((hR3_to_G _ (by
      omega)).trans hget_atan)
    rw [show accA = [] ++ accA from rfl]
    refine
      lp_mul (lp_old hlenA (by omega) hge1) (lp_old hlenA (by omega) hg13) h_t0 <|
      lp_mul (lp_old hlenA (by omega) hr2A) (lp_old hlenA (by omega) hg21) h_t1 <|
      lp_add (lp_new0 hlenA) (lp_new hlenA) h_t2 <|
      lp_mul (lp_old hlenA (by omega) hr3A) (lp_old hlenA (by omega) hg29) h_t3 <|
      lp_add (lp_new hlenA) (lp_new hlenA) h_t4 <|
      lp_inv (lp_old hlenA (by omega) hinvA.hsqrtD) h_t5 <|
      lp_mul (lp_new hlenA) (lp_new hlenA) h_t6 <|
      lp_add (lp_old hlenA (by omega) hatA) (lp_new hlenA) h_t7 rfl
  set mTail := [t6, t5, t4, t3, t2, t1, t0, fRho0, faC] ++ ((fun x => rho (x 2)) :: mr3) ++ ((fun x
    => rho (x 1)) :: mr2) ++ ((fun x => rho (x 0)) :: mr1)
  refine ⟨t7, mTail, ?_, fun x => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hfr1
    hfr2) hfr3) hba) hfFin
    simp only [mTail, accA, accR3, accR2, accR1, List.cons_append, List.append_assoc] at hall ⊢;
      exact hall
  · simp only [h_t7, h_t6, h_t5, h_t4, h_t3, h_t2, h_t1, h_t0, h_fRho0, h_faC]

/-- Pointwise weak fold of `mkDirtyDerivNodes 0 false aDih tag s0 s1 s2 s3` (for `W5b_3508342905`
`d1Pin`). -/
theorem fold_mkDirtyDeriv0_pt (aDih : OxI.QR) (tag : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkDirtyDerivNodes 0 false aDih tag s0 s1 s2 s3) [] = some (ff :: fs)
      ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        (tag = 1 → cycDihTan 0 x < 1) → (tag ≠ 0 → tag ≠ 1 → -1 < cycDihTan 0 x) →
        ff x = dirtyDerivTarget 0 false (qrToQ aDih : ℝ) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨fdih, mdih, hfoldDih, hlenDih, hfdih⟩ := fold_lpDihBlock_pt 0 (by omega) tag acc0 hinv0
  rw [hlen0] at hfoldDih hlenDih
  set accDih := (fdih :: mdih) ++ acc0; have hinvDih : LpDeltaInv accDih := hinv0.append _
  set b := 51 + (lpDihBlock 0 tag 51).length
  have hlenDihTot : accDih.length = b := by
    simp only [accDih, List.length_append, hlenDih, hlen0, b]
    omega
  have hdih_get : idxGetG accDih (b - 1) = some fdih := by
    rw [show b - 1 = (mdih ++ acc0).length by
      simp only [List.length_append, hlen0, b]
      simp only [List.length_cons] at hlenDih
      omega]
    exact idxGetG_cons_top fdih (mdih ++ acc0)
  obtain ⟨fAtan, h_fAtan⟩ := opaque_fn (fun x => fdih x * ((25 / 13 : ℝ) * const1))
  have hfoldAtan : FoldI evalLpFunI [mk2 4 (b - 1) 22] accDih = some (fAtan :: accDih) :=
    fold_cons_eq (by simp only [evalLpFunI, evalLpFun, mk2]; rw [hdih_get, hinvDih.hRhoSlope,
      h_fAtan]) rfl
  set acc1 := fAtan :: accDih; have hinv1 : LpDeltaInv acc1 := hinvDih.append [fAtan]
  have hb1 : acc1.length = b + 1 := by simp only [acc1, List.length_cons, hlenDihTot]
  have hAtan1 : idxGetG acc1 b = some fAtan := by
    rw [← hlenDihTot]
    exact idxGetG_cons_top fAtan accDih
  obtain ⟨finv1, finv2, fd41, fd42, fd43, mMid, hfMid, hlenMid, hget_atan, hget_inv1, hget_inv2,
    hget_d41, hget_d42, hget_d43, hmid_eqs⟩ :=
    fold_dirty0_mid b fAtan acc1 hinv1 hb1 hAtan1
  set accD43 := mMid ++ acc1; have hinvD43 : LpDeltaInv accD43 := hinv1.append mMid
  have hb4_eq : accD43.length = b + 1 + 12 + 2 + 27 := by
    simp only [accD43, List.length_append, hlenMid, hb1]
    omega
  obtain ⟨g13, g21, g29, mG, hfG, hlenG_m, hg13_G, hg21_G, hg29_G, hg_eqs⟩ :=
    fold_dirty0_G b accD43 hinvD43 hb4_eq finv1 finv2 fd41 fd42 fd43 hget_inv1 hget_inv2 hget_d41
      hget_d42 hget_d43
  set accG := mG ++ accD43; have hinvG : LpDeltaInv accG := hinvD43.append mG
  have hlenG : accG.length = b + 1 + 12 + 2 + 27 + 30 := by
    simp only [accG, List.length_append, hlenG_m, hb4_eq]
    omega
  have hget_atanG : idxGetG accG b = some fAtan := by
    rw [idxGetG_append mG accD43 b (hb4_eq ▸ by omega), hget_atan]
  have hg13_G' : idxGetG accG (b + 1 + 12 + 2 + 27 + 13) = some g13 := hg13_G
  have hg21_G' : idxGetG accG (b + 1 + 12 + 2 + 27 + 21) = some g21 := hg21_G
  have hg29_G' : idxGetG accG (b + 1 + 12 + 2 + 27 + 29) = some g29 := hg29_G
  obtain ⟨ff, mTail, hfTail, hff_eq⟩ :=
    fold_dirty0_tail b aDih fAtan g13 g21 g29 accG hinvG hlenG hget_atanG hg13_G' hg21_G' hg29_G'
  refine ⟨ff, mTail ++ accG, ?_, fun x hc hd hlo hhi => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
    (fold_append_chain hfold0 hfoldDih) hfoldAtan) hfMid) hfG) hfTail
    unfold mkDirtyDerivNodes; dsimp only [cycPerm]; simp only [List.append_assoc] at hall ⊢; exact
      hall
  · unfold dirtyDerivTarget dirtyDerivSlot; dsimp only [Fin.val_zero]; simp only
    [Bool.false_eq_true, ↓reduceIte]
    unfold dirtyDerivCore deltaY
    have hfd := hfdih x hc hd hlo hhi; simp only [cycDihY] at hfd
    obtain ⟨hfi1, hfi2, hfd41, hfd42, hfd43⟩ := hmid_eqs x
    obtain ⟨hg13_eq, hg21_eq, hg29_eq⟩ := hg_eqs x
    rw [hff_eq x, h_fAtan]; dsimp only
    rw [hfd, hg13_eq, hg21_eq, hg29_eq, hfi1, hfi2, hfd41, hfd42, hfd43]
    rfl

end Kepler.Nli.Tier1Diet.W64b5b
