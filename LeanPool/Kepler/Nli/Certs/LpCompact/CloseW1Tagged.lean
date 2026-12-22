/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import LeanPool.Kepler.Nli.Engines.OxCompact.ShapeBank
public import LeanPool.Kepler.Nli.Certs.LpCompact.Flat56Bridge

/-!
# Close W1Tagged

Kepler.Nli.LpCompact.CloseW1Tagged — Tag-aware L2+ soundness wrappers for `mkDirtyDerivAdapter`
and `mkEulerTaumAdapter` on wide boxes where `|t_k|` exceeds `1` on one side.

Trust: no `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI hiding idxGetG nthOptG
open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY euler_deltaX_eq
  mk2 mkc mks mk7)
open Kepler.Nli.Engines.OxCompact (arctan_shift_lo dX4_S_eq)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open scoped BigOperators


/-! ## 0. O(1)-Lookup `FoldI` Prefix Stepping Helpers -/

private theorem nthOptG_zero {α : Type} (x : α) (xs : List α) : nthOptG (x :: xs) 0 = some x := rfl
private theorem nthOptG_ofNat {α : Type} (x : α) (xs : List α) (n : Nat) (h : n ≠ 0) :
    nthOptG (x :: xs) n = nthOptG xs (n - 1) := by cases n <;> simp_all [nthOptG]

private theorem nthOptG_app_lt {α : Type} : ∀ (m acc : List α) {k : Nat}, k < m.length →
    nthOptG (m ++ acc) k = nthOptG m k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: ms, acc, _ + 1, hk => nthOptG_app_lt ms acc (Nat.lt_of_succ_lt_succ hk)

private theorem idxG_app_lt' {α : Type} {m acc : List α} {base k : Nat} (hb : acc.length = base)
    (hk : k < base) : idxGetG (m ++ acc) k = idxGetG acc k :=
  idxGetG_append m acc k (hb.symm ▸ hk)

private theorem idxG_app_off {α : Type} {m acc : List α} {base j : Nat} (hb : acc.length = base)
    (hj : j < m.length) : idxGetG (m ++ acc) (base + j) = nthOptG m (m.length - 1 - j) := by
  unfold idxGetG
  rw [show (m ++ acc).length = m.length + base by rw [List.length_append, hb],
      show m.length + base - 1 - (base + j) = m.length - 1 - j by omega]
  exact nthOptG_app_lt m acc (by omega)

private theorem idxG_app_base {α : Type} {m acc : List α} {base : Nat} (hb : acc.length = base)
    (hm : 0 < m.length) : idxGetG (m ++ acc) base = nthOptG m (m.length - 1) := by
  simpa using idxG_app_off (j := 0) hb hm

private theorem idxG_head_app {α : Type} (f : α) (m acc : List α) {k : Nat}
    (hk : k = acc.length + m.length) : idxGetG ((f :: m) ++ acc) k = some f := by
  rw [List.cons_append, show k = (m ++ acc).length by simp [hk]; omega]
  exact idxGetG_cons_top f (m ++ acc)

private theorem foldI_cons_app {α : Type} {n : Nat} {step : List α → NNode n → Option α}
    {nd : NNode n} {ns : List (NNode n)} {m acc : List α} :
    FoldI step (nd :: ns) (m ++ acc) =
      match step (m ++ acc) nd with | some v => FoldI step ns ((v :: m) ++ acc) | none => none :=
        rfl

private theorem foldI_nil_app {α : Type} {n : Nat} {step : List α → NNode n → Option α}
    {m acc : List α} : FoldI step [] (m ++ acc) = some (m ++ acc) := rfl

/-! ## 1. Tag-Gating Adapter & `checkLpTreeFlat56_gate_eq` -/

/-- Restrict a certificate-expression adapter to accepted tags. -/
noncomputable def gatedAdapter (ok : Nat → Bool) (mk : Nat → List QR → List (NNode 6)) :
    Nat → List QR → List (NNode 6) :=
  fun tags sqrts => if ok tags then mk tags sqrts else []

/-- Check that the tags attached to all analytic leaves are accepted. -/
def treeTagsOk (ok : Nat → Bool) : LpTreeL2Plus → Bool
  | .k2t t _ | .quad t _ | .dualChol t _ _ => ok t
  | .disj _ c => treeTagsOk ok c
  | .symPrune _ _ | .guardPrune => true
  | .monoPin _ _ t _ ch => ok t && treeTagsOk ok ch
  | .concaveSplit _ t _ lo hi => ok t && treeTagsOk ok lo && treeTagsOk ok hi
  | .bisect _ _ l r => treeTagsOk ok l && treeTagsOk ok r

private theorem checkLpLeafFlat56_gate_eq (ok : Nat → Bool)
    (mk : Nat → List QR → List (NNode 6)) (cur : CBox6) (leaf : LpTreeL2Plus)
    (ht : treeTagsOk ok leaf = true) :
    checkLpLeafFlat56 (gatedAdapter ok mk) cur leaf = checkLpLeafFlat56 mk cur leaf := by
  cases leaf <;> simp_all [treeTagsOk, checkLpLeafFlat56, gatedAdapter]

theorem checkLpTreeFlat56_gate_eq (ok : Nat → Bool)
    (mk : Nat → List QR → List (NNode 6)) (guard : Option LpGuard) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      treeTagsOk ok tree = true →
      checkLpTreeFlat56 [gatedAdapter ok mk] guard symPairs cur tree =
        checkLpTreeFlat56 [mk] guard symPairs cur tree := by
  intro tree; induction tree with
  | k2t _ _ | quad _ _ | dualChol _ _ _ =>
    intro _ cur ht; simpa [checkLpTreeFlat56] using checkLpLeafFlat56_gate_eq ok mk cur _ ht
  | disj d c _ =>
    intro _ cur ht; cases d with
    | zero => simpa [checkLpTreeFlat56] using checkLpLeafFlat56_gate_eq ok mk cur c ht
    | succ _ => simp [checkLpTreeFlat56]
  | symPrune _ _ | guardPrune => intro _ _ _; rfl
  | bisect _ _ _ _ ihl ihr =>
    intro _ _ ht; simp only [treeTagsOk, Bool.and_eq_true] at ht
    simp only [checkLpTreeFlat56, ihl _ _ ht.1, ihr _ _ ht.2]
  | monoPin _ _ _ _ _ ih =>
    intro _ _ ht; simp only [treeTagsOk, Bool.and_eq_true] at ht
    simp only [checkLpTreeFlat56, checkMonoStepFlat56, gatedAdapter, ht.1, ↓reduceIte, ih _ _ ht.2]
  | concaveSplit _ _ _ _ _ ihlo ihhi =>
    intro _ _ ht; simp only [treeTagsOk, Bool.and_eq_true] at ht
    simp only [checkLpTreeFlat56, checkConcaveStepFlat56, gatedAdapter, ht.1.1, ↓reduceIte,
      ihlo _ _ ht.1.2, ihhi _ _ ht.2]

theorem checkLpTreeOK_gate_of (ok : Nat → Bool)
    (mk : Nat → List QR → List (NNode 6)) (guard : Option LpGuard)
    (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6)
    (ht : treeTagsOk ok tree = true)
    (hchk : CheckLpTreeOK [mk] guard symPairs cur tree) :
    CheckLpTreeOK [gatedAdapter ok mk] guard symPairs cur tree := by
  unfold CheckLpTreeOK at hchk ⊢; rwa [checkLpTreeFlat56_gate_eq ok mk guard tree symPairs cur ht]

/-! ## 2. Tag-Aware `LpDeltaTagCond` and `fold_lpDihBlock_tagged` -/

/-- Domain positivity and shifted determinant conditions for accepted Taylor tags. -/
structure LpDeltaTagCond (root : CBox6) (allowLo allowHi : Fin 3 → Prop) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_lo_ok : ∀ (k : Fin 3), allowLo k → ∀ x, (tBox root).mem x →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6))
       *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
  shift_hi_ok : ∀ (k : Fin 3), allowHi k → ∀ x, (tBox root).mem x →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p
       i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)

private theorem cycPerm_lt_w1 (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega

private theorem cycPerm_props (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    (p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x) ∧
    (deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) =
      deltaXY x) ∧
    (dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x) := by
  match k with
  | 0 => refine ⟨by simp [sumX, fin6_2, fin6_3, fin6_4, fin6_5],
      by simp [deltaXY, fin6_2, fin6_3, fin6_4, fin6_5], rfl⟩
  | 1 | 2 => refine ⟨by simp [sumX, fin6_2, fin6_3, fin6_4, fin6_5]; ring,
       by norm_num [deltaXY, fin6_2, fin6_3, fin6_4, fin6_5]; unfold deltaX; ring, rfl⟩
  | _ + 3 => omega

theorem fold_lpDihBlock_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (k : Nat) (hk : k < 3) (tag : Nat)
    (htagLo : tag = 1 → allowLo ⟨k, hk⟩)
    (htagHi : tag ≠ 0 ∧ tag ≠ 1 → allowHi ⟨k, hk⟩)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt_w1 k hk
  unfold lpDihBlock; generalize hperm : cycPerm k = tup at hlt ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩; rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  set base := acc.length; have hbase : 51 ≤ base := hinv.hlen51; have hbase_eq : acc.length = base
    := rfl
  have hy1 := hinv.hy ⟨i1, h1⟩; have hx1 := hinv.hx ⟨i1, h1⟩; have hx2 := hinv.hx ⟨i2, h2⟩
  have hx3 := hinv.hx ⟨i3, h3⟩; have hx4 := hinv.hx ⟨i4, h4⟩; have hx5 := hinv.hx ⟨i5, h5⟩; have hx6
    := hinv.hx ⟨i6, h6⟩
  have hcore_raw : ∃ f12 m12,
      FoldI evalLpFunI
        [mk2 3 (6 + i5) (6 + i3), mk2 3 (6 + i2) (6 + i6), mk2 4 base (base + 1),
         mk2 4 (6 + i4) 15, mk2 4 (6 + i1) 14, mk2 3 49 (base + 4), mk2 3 (base + 5) (base + 3),
         mk2 4 (6 + i1) (base + 6), mk2 2 (base + 2) (base + 7), mk2 3 12 (base + 8),
         mk2 4 i1 50, mk2 5 (base + 10) 0, mk2 4 (base + 9) (base + 11)] ([] ++ acc) =
        some ((f12 :: m12) ++ acc) ∧ m12.length = 12 ∧
      (∀ x, f12 x = -(deltaX4 (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) (x ⟨i2, h2⟩ * x ⟨i2, h2⟩)
        (x ⟨i3, h3⟩ * x ⟨i3, h3⟩) (x ⟨i4, h4⟩ * x ⟨i4, h4⟩)
        (x ⟨i5, h5⟩ * x ⟨i5, h5⟩) (x ⟨i6, h6⟩ * x ⟨i6, h6⟩)) *
        (x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2))⁻¹) := by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2,
       idxG_app_lt' hbase_eq, idxG_app_off hbase_eq, idxG_app_base hbase_eq,
       nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil,
       Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
       hy1, hx1, hx2, hx3, hx4, hx5, hx6, hinv.hc0, hinv.hc2, hinv.hc3, hinv.hS, hinv.h2SqrtD]
    refine ⟨_, _, rfl, rfl, fun x => ?_⟩
    have hperm' := hperm; unfold cycPerm at hperm'
    have hS := (cycPerm_props k hk x).1; rw [hperm'] at hS; dsimp only at hS
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hS; rw [zero_sub, ← hS, dX4_S_eq]
  obtain ⟨f12, m12, hcore, hm12, hf12⟩ := hcore_raw; simp only [List.nil_append] at hcore
  set coreAcc := (f12 :: m12) ++ acc
  have hlenC : coreAcc.length = base + 13 := by
    simp [coreAcc, hm12, base]
    omega
  have hget12 : idxGetG coreAcc (base + 12) = some f12 := idxG_head_app f12 m12 acc (by omega)
  have hinvC : LpDeltaInv coreAcc := hinv.append (f12 :: m12)
  have hplain_eq : ∀ x, (tBox root).mem x → Real.pi / 2 + Real.arctan (f12 x) = cycDihY k x := fun x
    hx => by
    have hperm' := hperm; unfold cycPerm at hperm'
    have ⟨_, hsym, hdy⟩ := cycPerm_props k hk x; rw [hperm'] at hsym hdy; dsimp only at hsym hdy
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsym hdy
    have hypos := hcond.coord_pos x hx ⟨i1, h1⟩
    rw [← hdy, Kepler.Nli.Engines.OxCompact.dihY_eq_atn hypos (by
          rw [hsym]
          exact hcond.delta_pos x hx),
        hsym, hf12 x, show Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) * deltaXY x) =
          x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) by
            rw [show 4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) * deltaXY x = (2 * x ⟨i1, h1⟩) ^ 2 * deltaXY x by
              ring,
                Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring]
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte, fold_append, hcore, Option.bind_some]; rw [show coreAcc = [] ++
    coreAcc from rfl]
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hlenC, idxG_app_base
          hlenC,
       nthOptG_zero, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, hget12,
         hinvC.hPi2]
    exact ⟨_, _ :: f12 :: m12, rfl, by simp [hm12], hplain_eq⟩
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte, fold_append, hcore, Option.bind_some]; rw [show coreAcc = [] ++
      coreAcc from rfl]
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2,
         idxG_app_lt' hlenC, idxG_app_off hlenC, idxG_app_base hlenC, nthOptG_zero, nthOptG_ofNat,
         List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd,
           Nat.reduceSub,
         hget12, hinvC.hc1, hinvC.hPi4, show base + 14 = base + 13 + 1 by omega, show base + 15 =
           base + 13 + 2 by omega,
         show base + 16 = base + 13 + 3 by omega, show base + 17 = base + 13 + 4 by omega]
      refine ⟨_, [_, _, _, _, _] ++ (f12 :: m12), rfl, by simp [hm12], fun x hx => ?_⟩
      have hsh := hcond.shift_lo_ok ⟨k, hk⟩ (htagLo (beq_iff_eq.mp ht1)) x hx
      rw [hperm] at hsh; dsimp only at hsh; simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsh
      rw [arctan_shift_lo (by rw [hf12 x]; exact hsh)]; exact hplain_eq x hx
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]; rw
      [show coreAcc = [] ++ coreAcc from rfl]
      simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega))
        only
        [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2,
         idxG_app_lt' hlenC, idxG_app_off hlenC, idxG_app_base hlenC, nthOptG_zero, nthOptG_ofNat,
         List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd,
           Nat.reduceSub,
         hget12, hinvC.hc1, hinvC.hc3, hinvC.hPi4, show base + 14 = base + 13 + 1 by omega,
         show base + 15 = base + 13 + 2 by omega, show base + 16 = base + 13 + 3 by omega,
         show base + 17 = base + 13 + 4 by omega, show base + 18 = base + 13 + 5 by omega]
      refine ⟨_, [_, _, _, _, _, _] ++ (f12 :: m12), rfl, by simp [hm12], fun x hx => ?_⟩
      have hsh := hcond.shift_hi_ok ⟨k, hk⟩ (htagHi ⟨fun h => ht0 (beq_iff_eq.mpr h), fun h => ht1
        (beq_iff_eq.mpr h)⟩) x hx
      rw [hperm] at hsh; dsimp only at hsh; simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte] at hsh
      rw [arctan_shift_hi (by rw [hf12 x]; exact hsh)]; exact hplain_eq x hx

/-! ## 3. Tag-Aware `eulerTaum_pos_of_treeL2Plus_tagged` -/

theorem fold_mkEulerTaumNodes_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (s0 s1 s2 s3 : QR)
    (h0Lo : sig % 4 = 1 → allowLo 0) (h0Hi : sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0)
    (h1Lo : (sig / 4) % 4 = 1 → allowLo 1) (h1Hi : (sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi
      1)
    (h2Lo : (sig / 16) % 4 = 1 → allowLo 2) (h2Hi : (sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 →
      allowHi 2) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i =>
        (qrToQ (cy i) : ℝ)) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  have hy0 : idxGetG acc0 0 = some fun x => x 0 := hinv0.hy 0
  have hy1 : idxGetG acc0 1 = some fun x => x 1 := hinv0.hy 1
  have hy2 : idxGetG acc0 2 = some fun x => x 2 := hinv0.hy 2
  have hsol_raw : ∃ f63 mSol,
      FoldI evalLpFunI [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2
        4 2 33,
        mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] ([] ++ acc0) =
        some ((f63 :: mSol) ++ acc0) ∧ mSol.length = 12 ∧
      (∀ x, f63 x = Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4)
        (x 5))⁻¹) * 2) := by
    have hge : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat), 51 ≤ k → k < 51 + m.length →
        idxGetG (m ++ acc0) k = nthOptG m (m.length - 1 - (k - 51)) := fun m k h1 h2 => by
      simpa [show 51 + (k - 51) = k by omega] using idxG_app_off (m := m) hlen0 (j := k - 51) (by
        omega)
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hlen0, hge,
          nthOptG_zero, nthOptG_ofNat,
       List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
       hy0, hy1, hy2, hinv0.hc2, hinv0.ha1, hinv0.ha2, hinv0.ha3, hinv0.hsqrtD]
    exact ⟨_, _, rfl, rfl, fun _ => by unfold twoEulerAY; ring_nf⟩
  obtain ⟨f63, mSol, hfoldSol, hmSol, hf63⟩ := hsol_raw; simp only [List.nil_append] at hfoldSol
  set accS := (f63 :: mSol) ++ acc0; have hinvS : LpDeltaInv accS := hinv0.append (f63 :: mSol)
  have hlenS : accS.length = 64 := by simp [accS, hmSol, hlen0]
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64; set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length; set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_tagged hcond 0 (by omega) t0 h0Lo h0Hi
    accS hinvS; rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hlenD0 : accD0.length = b1 := by
    simp only [accD0, List.length_append, hld0, hlenS, b1, b0]
    omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_tagged hcond 1 (by omega) t1 h1Lo h1Hi
    accD0 (hinvS.append _); rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hlenD1 : accD1.length = b2 := by
    simp only [accD1, List.length_append, hld1, hlenD0, b2]
    omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_tagged hcond 2 (by omega) t2 h2Lo h2Hi
    accD1 ((hinvS.append _).append _); rw [hlenD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1; have hinvD2 : LpDeltaInv accD2 := ((hinvS.append _).append
    _).append _
  have hlenD2 : accD2.length = b := by simp only [accD2, List.length_append, hld2, hlenD1, b]; omega
  have hld0' : 1 ≤ (lpDihBlock 0 t0 b0).length := by simp only [List.length_cons] at hld0; omega
  have hld1' : 1 ≤ (lpDihBlock 1 t1 b1).length := by simp only [List.length_cons] at hld1; omega
  have hld2' : 1 ≤ (lpDihBlock 2 t2 b2).length := by simp only [List.length_cons] at hld2; omega
  have hget_63 : idxGetG accD2 63 = some f63 := by
    rw [idxGetG_append _ accD1 63 (by omega), idxGetG_append _ accD0 63 (by omega), idxGetG_append _
      accS 63 (by omega)]
    exact idxG_head_app f63 mSol acc0 (by omega)
  have hget_d0 : idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 := by
    rw [idxGetG_append _ accD1 _ (by omega), idxGetG_append _ accD0 _ (by omega)]
    exact idxG_head_app fd0 md0 accS (by simp only [List.length_cons] at hld0; omega)
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [idxGetG_append _ accD1 _ (by omega)]
    exact idxG_head_app fd1 md1 accD0 (by
      simp only [List.length_cons] at hld1
      omega)
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 :=
    idxG_head_app fd2 md2 accD1 (by simp only [List.length_cons] at hld2; omega)
  have hyD0 : idxGetG accD2 0 = some fun x => x 0 := hinvD2.hy 0
  have hyD1 : idxGetG accD2 1 = some fun x => x 1 := hinvD2.hy 1
  have hyD2 : idxGetG accD2 2 = some fun x => x 2 := hinvD2.hy 2
  have hb_ge : b0 + (lpDihBlock 0 t0 b0).length - 1 < b ∧ b1 + (lpDihBlock 1 t1 b1).length - 1 < b ∧
      b2 + (lpDihBlock 2 t2 b2).length - 1 < b ∧ 64 ≤ b := by dsimp only [b, b2, b1, b0]; omega
  have htail_raw : ∃ u16 mTail,
      FoldI evalLpFunI [mk2 3 0 14, mk2 4 b 22, mkc aDih, mk2 2 (b+1) (b+2), mk2 3 1 14, mk2 4 (b+4)
        22,
        mk2 3 2 14, mk2 4 (b+6) 22, mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3),
        mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5), mk2 2 (b+8) (b+9),
        mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7), mk2 2 (b+10) (b+11),
        mk2 2 63 (b+12), mk2 3 (b+13) 20, mkc c0, mk2 2 (b+14) (b+15)] ([] ++ accD2) =
        some ((u16 :: mTail) ++ accD2) ∧ mTail.length = 16 ∧
      (∀ x, u16 x = f63 x + (fd0 x * ((x 0 - 2) * ((25 / 13 : ℝ) * const1) + (qrToQ aDih : ℝ)) +
        fd1 x * ((x 1 - 2) * ((25 / 13 : ℝ) * const1)) + fd2 x * ((x 2 - 2) * ((25 / 13 : ℝ) *
          const1))) - sol0 + (qrToQ c0 : ℝ)) := by
    simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, mkc,
       idxG_app_lt' hlenD2, idxG_app_off hlenD2, idxG_app_base hlenD2, nthOptG_zero, nthOptG_ofNat,
       List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
       hyD0, hyD1, hyD2, hinvD2.hc2, hinvD2.hRhoSlope, hinvD2.hSol0, hget_d0, hget_d1, hget_d2,
         hget_63]
    exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
  obtain ⟨u16, mTail, hfTail, hmTail, hu16⟩ := htail_raw; simp only [List.nil_append] at hfTail
  set accT := (u16 :: mTail) ++ accD2
  have hlenT : accT.length = b + 17 := by
    simp [accT, hmTail, hlenD2]
    omega
  obtain ⟨fOut, mOut, hfAff, _, hfOut_eq⟩ := fold_appendAffineTerms cy 0 accT u16 (hinvD2.append
    (u16 :: mTail)).toLpPreludeInv
    (by simp only [accT, List.cons_append, List.length_cons, Nat.add_sub_cancel]; exact
      idxGetG_cons_top u16 _)
  rw [hlenT, show b + 17 - 1 = b + 16 by omega] at hfAff
  refine ⟨fOut, mOut, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2) hfTail) hfAff
    unfold mkEulerTaumNodes; dsimp only; simpa only [List.append_assoc] using hall
  · rw [hfOut_eq x]; simp only [Nat.zero_le, ↓reduceIte]
    have ht_eq := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hcond.coord_pos x hx 0) (hcond.coord_pos x hx 1) (hcond.coord_pos x hx 2)
      (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hcond.delta_pos x hx)
    have hdxy : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
    simp only [eulerTaumTarget, hu16 x, hf63 x, hdxy, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx,
      cycDihY]; linarith

theorem eulerTaum_pos_of_treeL2Plus_tagged (aDih c0 : QR) (cy : Fin 6 → QR)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ sig, ok sig = true →
      (sig % 4 = 1 → allowLo 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0) ∧
      ((sig / 4) % 4 = 1 → allowLo 1) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1) ∧
      ((sig / 16) % 4 = 1 → allowLo 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (htags : treeTagsOk ok tree = true)
    (hchk : CheckLpTreeOK [mkEulerTaumAdapter aDih c0 cy] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  refine checkLpTreeOK_single_sound (gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy)) _ guard root
    ?_ ?_ symPairs tree
    (checkLpTreeOK_gate_of ok _ guard tree symPairs root htags hchk)
  · intro sig sqrts nd h; unfold gatedAdapter at h; split_ifs at h with hs
    · unfold mkEulerTaumAdapter at h; split at h
      · unfold mkEulerTaumNodes at h
        refine vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list
          vocab_lpPrelude (vocab_lpDelta _ _ _ _ _)) ?_) (vocab_lpDih _ _ _)) (vocab_lpDih _ _ _))
          (vocab_lpDih _ _ _)) ?_) (vocab_appendAffine cy 6 0 _ _ rfl) nd h <;> simp [mk2, mkc]
      · simp at h
    · simp at h
  · intro sig sqrts hne; unfold gatedAdapter at hne ⊢; split_ifs at hne ⊢ with hs
    · obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h⟩ := hok sig hs; unfold mkEulerTaumAdapter at hne ⊢
      split at hne
      · exact fold_mkEulerTaumNodes_tagged hcond hu1 hu2 hu3 hea aDih c0 cy sig _ _ _ _
          h0l h0h h1l h1h h2l h2h
      · exact absurd rfl hne
    · exact absurd rfl hne

/-! ## 4. Tag-Aware `dirtyDeriv_pos_of_treeL2Plus_tagged` -/

private noncomputable def dirtyGNodes (i1 i2 i3 i4 i5 i6 : Fin 6) (b b4 : Nat) : List (NNode 6) :=
  [mk2 4 (6 + i1.val) 15, mk2 4 (6 + i4.val) 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1),
   mk2 3 12 (b4+3), mk2 2 (6 + i2.val) (6 + i6.val), mk2 3 (b4+5) (6 + i1.val),
   mk2 4 (b4+6) (b + 1 + 12), mk2 2 (6 + i3.val) (6 + i5.val), mk2 3 (b4+8) (6 + i1.val),
   mk2 4 (b4+9) (b + 1 + 12 + 1), mk2 2 (b4+7) (b4+10), mk2 4 (b + 1 + 12 + 2 + 8) (b4+11), mk2 2
     (b4+4) (b4+12),
   mk2 5 i2.val 0, mk2 4 i1.val (b4+14), mk2 3 (6 + i2.val) (6 + i3.val),
   mk2 2 (b4+16) (6 + i4.val), mk2 3 12 (b4+17), mk2 4 (b + 1 + 12 + 2 + 17) (b4+7), mk2 2 (b4+18)
     (b4+19),
   mk2 4 (b4+15) (b4+20), mk2 5 i3.val 0, mk2 4 i1.val (b4+22),
   mk2 3 (6 + i3.val) (6 + i2.val), mk2 2 (b4+24) (6 + i4.val), mk2 3 12 (b4+25),
   mk2 4 (b + 1 + 12 + 2 + 26) (b4+10), mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)]

private theorem fold_dirtyGNodes {i1 i2 i3 i4 i5 i6 : Fin 6} {b b4 : Nat}
    {acc : List ((Fin 6 → ℝ) → ℝ)} {finv1 finv2 fd41 fd42 fd43 : (Fin 6 → ℝ) → ℝ}
    (hinv : LpDeltaInv acc) (hb4 : acc.length = b4) (hb4_def : b4 = b + 1 + 12 + 2 + 27) (h51 : 51 ≤
      b4)
    (hget_inv1 : idxGetG acc (b + 1 + 12) = some finv1) (hget_inv2 : idxGetG acc (b + 1 + 12 + 1) =
      some finv2)
    (hget_d41 : idxGetG acc (b + 1 + 12 + 2 + 8) = some fd41) (hget_d42 : idxGetG acc (b + 1 + 12 +
      2 + 17) = some fd42)
    (hget_d43 : idxGetG acc (b + 1 + 12 + 2 + 26) = some fd43)
    (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 +
      x i6 * x i6 = sumX x) :
    ∃ mG, FoldI evalLpFunI (dirtyGNodes i1 i2 i3 i4 i5 i6 b b4) acc = some (mG ++ acc) ∧ mG.length =
      30 ∧
      (∃ g13, idxGetG (mG ++ acc) (b4 + 13) = some g13 ∧
        ∀ x, g13 x = -(-2*(x i1*x i1) + x i2*x i2 + x i3*x i3 - 2*(x i4*x i4) + x i5*x i5 + x i6*x
          i6) +
          fd41 x * ((x i2*x i2 + x i6*x i6 - x i1*x i1) * finv1 x + (x i3*x i3 + x i5*x i5 - x i1*x
            i1) * finv2 x)) ∧
      (∃ g21, idxGetG (mG ++ acc) (b4 + 21) = some g21 ∧
        ∀ x, g21 x = (x i1 * (x i2)⁻¹) * (-(x i2*x i2 - x i3*x i3 + x i4*x i4) + fd42 x * ((x i2*x
          i2 + x i6*x i6 - x i1*x i1) * finv1 x))) ∧
      (∃ g29, idxGetG (mG ++ acc) (b4 + 29) = some g29 ∧
        ∀ x, g29 x = (x i1 * (x i3)⁻¹) * (-(x i3*x i3 - x i2*x i2 + x i4*x i4) + fd43 x * ((x i3*x
          i3 + x i5*x i5 - x i1*x i1) * finv2 x))) := by
  have hyi1 := hinv.hy i1; have hyi2 := hinv.hy i2; have hyi3 := hinv.hy i3
  have hxi1 := hinv.hx i1; have hxi2 := hinv.hx i2; have hxi3 := hinv.hx i3
  have hxi4 := hinv.hx i4; have hxi5 := hinv.hx i5; have hxi6 := hinv.hx i6
  unfold dirtyGNodes; rw [show acc = [] ++ acc from rfl]
  simp (discharger := first | omega | (simp only [List.length_cons, List.length_nil]; omega)) only
    [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2,
     idxG_app_lt' hb4, idxG_app_off hb4, idxG_app_base hb4, nthOptG_zero, nthOptG_ofNat,
     List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self, Nat.reduceAdd, Nat.reduceSub,
     hyi1, hyi2, hyi3, hxi1, hxi2, hxi3, hxi4, hxi5, hxi6,
     hinv.hc0, hinv.hc3, hinv.hS, hget_inv1, hget_inv2, hget_d41, hget_d42, hget_d43]
  refine ⟨_, rfl, rfl,
    ⟨_, (idxG_app_off hb4 (by simp)).trans rfl, fun x => by rw [← hpermS x]; ring⟩,
    ⟨_, (idxG_app_off hb4 (by simp)).trans rfl, fun x => by ring⟩,
    ⟨_, (idxG_app_off hb4 (by simp)).trans rfl, fun x => by ring⟩⟩

private theorem fold_dirtyFin {i1 i2 i3 : Fin 6} {b b4 b5 b6 b7 : Nat} {negate : Bool}
    {accA : List ((Fin 6 → ℝ) → ℝ)} {fAtan fe1 fe2 fe3 g13 g21 g29 : (Fin 6 → ℝ) → ℝ}
    (hinvA : LpDeltaInv accA) (hlenA : accA.length = b7)
    (hb : b6 + 1 < b7 ∧ b5 + 2 < b7 ∧ b5 + 5 < b7 ∧ b5 + 8 < b7 ∧ b4 + 13 < b7 ∧ b4 + 21 < b7 ∧ b4 +
      29 < b7 ∧ b < b7 ∧ 51 ≤ b7)
    (hge1 : idxGetG accA (if i1.val == 0 then b6 + 1 else b5 + 2) = some fe1)
    (hge2 : idxGetG accA (if i2.val == 0 then b6 + 1 else b5 + 5) = some fe2)
    (hge3 : idxGetG accA (if i3.val == 0 then b6 + 1 else b5 + 8) = some fe3)
    (hg13A : idxGetG accA (b4 + 13) = some g13) (hg21A : idxGetG accA (b4 + 21) = some g21)
    (hg29A : idxGetG accA (b4 + 29) = some g29) (hatanA : idxGetG accA b = some fAtan) :
    ∃ ff fs, FoldI evalLpFunI
        ([mk2 4 (if i1.val == 0 then b6 + 1 else b5 + 2) (b4 + 13), mk2 4 (if i2.val == 0 then b6 +
            1 else b5 + 5) (b4 + 21),
          mk2 2 b7 (b7+1), mk2 4 (if i3.val == 0 then b6 + 1 else b5 + 8) (b4 + 29),
          mk2 2 (b7+2) (b7+3), mk2 5 45 0, mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)] ++
         (if negate then [mk2 3 12 (b7+7)] else [])) accA = some (ff :: fs) ∧
      (∀ x, ff x = let raw := fAtan x + (fe1 x * g13 x + fe2 x * g21 x + fe3 x * g29 x) * (Real.sqrt
        (deltaXY x))⁻¹
        if negate then -raw else raw) := by
  have hi1 : (if i1.val == 0 then b6 + 1 else b5 + 2) < b7 := by split_ifs <;> omega
  have hi2 : (if i2.val == 0 then b6 + 1 else b5 + 5) < b7 := by split_ifs <;> omega
  have hi3 : (if i3.val == 0 then b6 + 1 else b5 + 8) < b7 := by split_ifs <;> omega
  have hfin8 : ∃ t7 mFin, FoldI evalLpFunI
      [mk2 4 (if i1.val == 0 then b6 + 1 else b5 + 2) (b4 + 13), mk2 4 (if i2.val == 0 then b6 + 1
          else b5 + 5) (b4 + 21),
       mk2 2 b7 (b7+1), mk2 4 (if i3.val == 0 then b6 + 1 else b5 + 8) (b4 + 29),
       mk2 2 (b7+2) (b7+3), mk2 5 45 0, mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)] ([] ++ accA) =
      some ((t7 :: mFin) ++ accA) ∧ mFin.length = 7 ∧
      (∀ x, t7 x = fAtan x + (fe1 x * g13 x + fe2 x * g21 x + fe3 x * g29 x) * (Real.sqrt (deltaXY
        x))⁻¹) := by
    simp (discharger := first | exact hi1 | exact hi2 | exact hi3 | omega |
      (simp only [List.length_cons, List.length_nil]; omega)) only
      [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2, idxG_app_lt' hlenA, idxG_app_off
          hlenA, idxG_app_base hlenA,
       nthOptG_zero, nthOptG_ofNat, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
         Nat.reduceAdd, Nat.reduceSub,
       hge1, hge2, hge3, hg13A, hg21A, hg29A, hatanA, hinvA.hsqrtD]
    exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
  obtain ⟨t7, mFin, hfFin8, hmFin, ht7⟩ := hfin8; simp only [List.nil_append] at hfFin8
  cases negate
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact ⟨t7, mFin ++ accA, hfFin8,
    ht7⟩
  · simp only [↓reduceIte, fold_append, hfFin8, Option.bind_some]
    exact ⟨fun x => 0 - t7 x, (t7 :: mFin) ++ accA, fold_cons_eq
      (by simp only [evalLpFunI, evalLpFun, mk2, idxG_app_lt' hlenA (by omega : 12 < b7), hinvA.hc0,
            idxG_head_app t7 mFin accA (by rw [hlenA, hmFin])]) rfl, fun x => by simp [ht7 x]⟩

private theorem fold_3rho (i1 i2 i3 : Fin 6) (b5 : Nat) (accG : List ((Fin 6 → ℝ) → ℝ))
    (hinvG : LpDeltaInv accG) (hlenG : accG.length = b5) :
    ∃ mR, FoldI evalLpFunI (rhoBlock i1.val b5 ++ rhoBlock i2.val (b5 + 3) ++ rhoBlock i3.val (b5 +
      6)) accG =
        some (mR ++ accG) ∧ mR.length = 9 ∧
      idxGetG (mR ++ accG) (b5 + 2) = some (fun x => rho (x i1)) ∧
      idxGetG (mR ++ accG) (b5 + 5) = some (fun x => rho (x i2)) ∧
      idxGetG (mR ++ accG) (b5 + 8) = some (fun x => rho (x i3)) := by
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock i1 accG hinvG.toLpPreludeInv; rw [hlenG] at hfr1
  set accR1 := ((fun x => rho (x i1)) :: mr1) ++ accG; have hlenR1 : accR1.length = b5 + 3 := by
    simp [accR1, hlr1, hlenG]; omega
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock i2 accR1 (hinvG.append _).toLpPreludeInv
  rw [hlenR1] at hfr2
  set accR2 := ((fun x => rho (x i2)) :: mr2) ++ accR1; have hlenR2 : accR2.length = b5 + 6 := by
    simp [accR2, hlr2, hlenR1]; omega
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock i3 accR2 ((hinvG.append _).append _).toLpPreludeInv; rw
    [hlenR2] at hfr3
  refine ⟨((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++ ((fun x => rho (x i1))
    :: mr1),
    by simpa only [accR2, accR1, List.append_assoc] using fold_append_chain (fold_append_chain hfr1
      hfr2) hfr3,
    by simp [hlr1, hlr2, hlr3], ?_, ?_, ?_⟩
  · rw [show (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++ ((fun x => rho (x
    i1)) :: mr1)) ++ accG =
        (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2)) ++ accR1 by simp [accR1,
            List.append_assoc],
        idxGetG_append _ accR1 _ (by omega)]; exact idxG_head_app _ mr1 accG (by omega)
  · rw [show (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++ ((fun x => rho (x
    i1)) :: mr1)) ++ accG =
        ((fun x => rho (x i3)) :: mr3) ++ accR2 by simp [accR2, accR1, List.append_assoc],
        idxGetG_append _ accR2 _ (by omega)]; exact idxG_head_app _ mr2 accR1 (by omega)
  · rw [show (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++ ((fun x => rho (x
    i1)) :: mr1)) ++ accG =
        ((fun x => rho (x i3)) :: mr3) ++ accR2 by simp [accR2, accR1, List.append_assoc]]
    exact idxG_head_app _ mr3 accR2 (by omega)

private theorem fold_dirtyStepK (i1 i2 i3 i4 i5 i6 : Fin 6) (negate : Bool) (aDih : QR) (b : Nat)
    (fdih : (Fin 6 → ℝ) → ℝ) (acc1 : List ((Fin 6 → ℝ) → ℝ))
    (hinv1 : LpDeltaInv acc1) (hb1 : acc1.length = b + 1)
    (hAtan1 : idxGetG acc1 b = some (fun x => fdih x * ((25 / 13 : ℝ) * const1)))
    (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 +
      x i6 * x i6 = sumX x) :
    let b4 := b + 1 + 12 + 2 + 27; let b5 := b4 + 30; let b6 := b5 + 9; let b7 := b6 + 2
    let r1 := b5 + 2; let r2 := b5 + 5; let r3 := b5 + 8
    ∃ ff fs, FoldI evalLpFunI
        (upsBlock (6 + i1.val) (6 + i2.val) (6 + i6.val) (b + 1) ++
         upsBlock (6 + i1.val) (6 + i3.val) (6 + i5.val) (b + 1 + 6) ++
         [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] ++
         d4Block (6 + i1.val) (6 + i2.val) (6 + i3.val) (6 + i4.val) (6 + i5.val) (6 + i6.val) 49 (b
           + 1 + 12 + 2) ++
         d4Block (6 + i2.val) (6 + i3.val) (6 + i1.val) (6 + i5.val) (6 + i6.val) (6 + i4.val) 49 (b
           + 1 + 12 + 2 + 9) ++
         d4Block (6 + i3.val) (6 + i1.val) (6 + i2.val) (6 + i6.val) (6 + i4.val) (6 + i5.val) 49 (b
           + 1 + 12 + 2 + 18) ++
         dirtyGNodes i1 i2 i3 i4 i5 i6 b b4 ++
         rhoBlock i1.val b5 ++ rhoBlock i2.val (b5 + 3) ++ rhoBlock i3.val (b5 + 6) ++
         [mkc aDih, mk2 2 (if i1.val == 0 then r1 else if i2.val == 0 then r2 else r3) b6] ++
         [mk2 4 (if i1.val == 0 then b6 + 1 else r1) (b4 + 13), mk2 4 (if i2.val == 0 then b6 + 1
             else r2) (b4 + 21),
          mk2 2 b7 (b7+1), mk2 4 (if i3.val == 0 then b6 + 1 else r3) (b4 + 29),
          mk2 2 (b7+2) (b7+3), mk2 5 45 0, mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)] ++
         (if negate then [mk2 3 12 (b7+7)] else [])) acc1 = some (ff :: fs) ∧
      (∀ x,
        let e1v := if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
        let e2v := if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
        let e3v := if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
        let x1 := x i1 * x i1; let x2 := x i2 * x i2; let x3 := x i3 * x i3
        let x4 := x i4 * x i4; let x5 := x i5 * x i5; let x6 := x i6 * x i6
        let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
        let d41 := deltaX4 x1 x2 x3 x4 x5 x6
        let d42 := deltaX4 x2 x3 x1 x5 x6 x4
        let d43 := deltaX4 x3 x1 x2 x6 x4 x5
        let g1 := -(-2*x1 + x2 + x3 - 2*x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 -
          x1) * u135⁻¹)
        let g2 := (x i1 * (x i2)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
        let g3 := (x i1 * (x i3)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
        let raw := fdih x * ((25 / 13 : ℝ) * const1) + (e1v * g1 + e2v * g2 + e3v * g3) * (Real.sqrt
          (deltaXY x))⁻¹
        ff x = if negate then -raw else raw) := by
  have hbase51 : 51 ≤ acc1.length := hinv1.hlen51
  obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock i1 i2 i6 acc1 hinv1.toLpPreludeInv; rw [hb1] at hfu1
  set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i2 * x i2) (x i6 * x i6)
  set accU1 := (fu1 :: mu1) ++ acc1
  have hlenU1 : accU1.length = b + 1 + 6 := by
    simp [accU1, hlu1, hb1]
    omega
  obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock i1 i3 i5 accU1 (hinv1.append _).toLpPreludeInv
  rw [hlenU1] at hfu2
  set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i3 * x i3) (x i5 * x i5)
  set accU2 := (fu2 :: mu2) ++ accU1
  have hlenU2 : accU2.length = b + 1 + 12 := by
    simp [accU2, hlu2, hlenU1]
    omega
  set finv1 : (Fin 6 → ℝ) → ℝ := fun x => (fu1 x)⁻¹; set finv2 : (Fin 6 → ℝ) → ℝ := fun x => (fu2
    x)⁻¹
  have hgu1 : idxGetG accU2 (b + 1 + 5) = some fu1 := by
    rw [idxGetG_append _ accU1 _ (by omega)]
    exact idxG_head_app fu1 mu1 acc1 (by omega)
  have hgu2 : idxGetG accU2 (b + 1 + 11) = some fu2 := idxG_head_app fu2 mu2 accU1 (by omega)
  have hfinv : FoldI evalLpFunI [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] accU2 = some (finv2 ::
    finv1 :: accU2) := by
    rw [show accU2 = [] ++ accU2 from rfl]
    simp (discharger := omega) only [foldI_cons_app, foldI_nil_app, evalLpFunI, evalLpFun, mk2,
      idxG_app_lt' hlenU2, hgu1, hgu2]; rfl
  set accInv := finv2 :: finv1 :: accU2; have hinvInv : LpDeltaInv accInv := ((hinv1.append (fu1 ::
    mu1)).append (fu2 :: mu2)).append [finv2, finv1]
  have hlenInv : accInv.length = b + 1 + 12 + 2 := by simp [accInv, hlenU2]
  obtain ⟨md41, hfd41, hld41⟩ := fold_d4Block i1 i2 i3 i4 i5 i6 49 accInv hinvInv.toLpPreludeInv
    hinvInv.hS (by omega) hpermS; rw [hlenInv] at hfd41
  set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x
    i4) (x i5 * x i5) (x i6 * x i6)
  set accD41 := (fd41 :: md41) ++ accInv; have hinvD41 : LpDeltaInv accD41 := hinvInv.append _
  have hlenD41 : accD41.length = b + 1 + 12 + 2 + 9 := by simp [accD41, hld41, hlenInv]; omega
  obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block i2 i3 i1 i5 i6 i4 49 accD41 hinvD41.toLpPreludeInv
    hinvD41.hS (by omega) (fun x => by linarith [hpermS x]); rw [hlenD41] at hfd42
  set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 * x
    i5) (x i6 * x i6) (x i4 * x i4)
  set accD42 := (fd42 :: md42) ++ accD41; have hinvD42 : LpDeltaInv accD42 := hinvD41.append _
  have hlenD42 : accD42.length = b + 1 + 12 + 2 + 18 := by simp [accD42, hld42, hlenD41]; omega
  obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block i3 i1 i2 i6 i4 i5 49 accD42 hinvD42.toLpPreludeInv
    hinvD42.hS (by omega) (fun x => by linarith [hpermS x]); rw [hlenD42] at hfd43
  set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 * x
    i6) (x i4 * x i4) (x i5 * x i5)
  set accD43 := (fd43 :: md43) ++ accD42; have hinvD43 : LpDeltaInv accD43 := hinvD42.append _
  set b4 := b + 1 + 12 + 2 + 27
  have hb4_eq : accD43.length = b4 := by
    simp [accD43, hld43, hlenD42, b4]
    omega
  have hget_inv1 : idxGetG accD43 (b + 1 + 12) = some finv1 := by
    rw [idxGetG_append _ accD42 _ (by omega), idxGetG_append _ accD41 _ (by omega), idxGetG_append _
      accInv _ (by omega),
        show accInv = [finv2, finv1] ++ accU2 from rfl, idxG_app_base hlenU2 (by simp)]; rfl
  have hget_inv2 : idxGetG accD43 (b + 1 + 12 + 1) = some finv2 := by
    rw [idxGetG_append _ accD42 _ (by omega), idxGetG_append _ accD41 _ (by omega), idxGetG_append _
      accInv _ (by omega)]
    exact idxG_head_app finv2 [finv1] accU2 (by simp [hlenU2])
  have hget_d41 : idxGetG accD43 (b + 1 + 12 + 2 + 8) = some fd41 := by
    rw [idxGetG_append _ accD42 _ (by omega), idxGetG_append _ accD41 _ (by omega)]; exact
      idxG_head_app fd41 md41 accInv (by omega)
  have hget_d42 : idxGetG accD43 (b + 1 + 12 + 2 + 17) = some fd42 := by
    rw [idxGetG_append _ accD42 _ (by omega)]; exact idxG_head_app fd42 md42 accD41 (by omega)
  have hget_d43 : idxGetG accD43 (b + 1 + 12 + 2 + 26) = some fd43 := idxG_head_app fd43 md43 accD42
    (by omega)
  obtain ⟨mG, hfG, hmG, ⟨g13, hg13_0, hg13_eq⟩, ⟨g21, hg21_0, hg21_eq⟩, ⟨g29, hg29_0, hg29_eq⟩⟩ :=
    fold_dirtyGNodes hinvD43 hb4_eq rfl (by omega) hget_inv1 hget_inv2 hget_d41 hget_d42 hget_d43
      hpermS
  set accG := mG ++ accD43; have hinvG : LpDeltaInv accG := hinvD43.append mG
  set b5 := b4 + 30
  set b6 := b5 + 9
  set b7 := b6 + 2
  have hlenG : accG.length = b5 := by
    simp only [accG, List.length_append, hmG, hb4_eq, b5]
    omega
  obtain ⟨mR, hfR, hmR, hget_r1, hget_r2, hget_r3⟩ := fold_3rho i1 i2 i3 b5 accG hinvG hlenG
  set accR3 := mR ++ accG; have hinvR3 : LpDeltaInv accR3 := hinvG.append mR; have hlenR3 :
    accR3.length = b6 := by simp [accR3, hmR, hlenG, b6]; omega
  have hget_atan : idxGetG accR3 b = some (fun x => fdih x * ((25 / 13 : ℝ) * const1)) := by
    rw [idxGetG_append _ accG b (by omega), idxGetG_append _ accD43 b (by omega), idxGetG_append _
      accD42 b (by omega),
        idxGetG_append _ accD41 b (by omega), idxGetG_append _ accInv b (by omega),
        show idxGetG accInv b = idxGetG accU2 b from idxGetG_append [finv2, finv1] accU2 b (by
          omega),
        idxGetG_append _ accU1 b (by omega), idxGetG_append _ acc1 b (by omega), hAtan1]
  set faC : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
  set fRho0 : (Fin 6 → ℝ) → ℝ := fun x => (if i1.val == 0 then rho (x i1) else if i2.val == 0 then
    rho (x i2) else rho (x i3)) + faC x
  have hfBa : FoldI evalLpFunI [mkc aDih, mk2 2 (if i1.val == 0 then b5 + 2 else if i2.val == 0 then
    b5 + 5 else b5 + 8) b6] accR3 =
      some (fRho0 :: faC :: accR3) := by
    refine fold_cons_eq (x := faC) rfl (fold_cons_eq ?_ rfl)
    simp only [evalLpFunI, evalLpFun, mk2, show idxGetG (faC :: accR3) b6 = some faC from hlenR3 ▸
      idxGetG_cons_top faC accR3]
    split_ifs with h1 h2
    · rw [idxGetG_cons_old _ _ _ (by omega), hget_r1]; exact some_eq_some_of_fun_lp fun x => by simp
      [fRho0, h1]
    · rw [idxGetG_cons_old _ _ _ (by omega), hget_r2]; exact some_eq_some_of_fun_lp fun x => by simp
      [fRho0, h1, h2]
    · rw [idxGetG_cons_old _ _ _ (by omega), hget_r3]; exact some_eq_some_of_fun_lp fun x => by simp
      [fRho0, h1, h2]
  set accA := fRho0 :: faC :: accR3; have hlenA : accA.length = b7 := by simp [accA, hlenR3, b7, b6,
    b5]
  have htopA : idxGetG accA (b6 + 1) = some fRho0 :=
    idxG_head_app fRho0 [faC] accR3 (by
      rw [hlenR3]
      rfl)
  have hA_r3 : ∀ idx < b6, idxGetG accA idx = idxGetG accR3 idx := fun idx hi => idxGetG_append
    [fRho0, faC] accR3 idx (by omega)
  have hge1 : idxGetG accA (if i1.val == 0 then b6 + 1 else b5 + 2) =
      some (fun x => if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)) := by
    split_ifs with h1
    · rw [htopA]; exact some_eq_some_of_fun_lp fun x => by simp [fRho0, faC, h1]
    · rw [hA_r3 _ (by omega), hget_r1]
  have hge2 : idxGetG accA (if i2.val == 0 then b6 + 1 else b5 + 5) =
      some (fun x => if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)) := by
    split_ifs with h2
    · rw [htopA]; exact some_eq_some_of_fun_lp fun x => by
        by_cases h1 : (i1.val == 0) = true
        · have : i1 = i2 := Fin.ext ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm); subst this;
          simp [fRho0, faC, h2]
        · simp [fRho0, faC, h1, h2]
    · rw [hA_r3 _ (by omega), hget_r2]
  have hge3 : idxGetG accA (if i3.val == 0 then b6 + 1 else b5 + 8) =
      some (fun x => if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)) := by
    split_ifs with h3
    · rw [htopA]; exact some_eq_some_of_fun_lp fun x => by
        by_cases h1 : (i1.val == 0) = true
        · have : i1 = i3 := Fin.ext ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h3).symm); subst this;
          simp [fRho0, faC, h1]
        · by_cases h2 : (i2.val == 0) = true
          · have : i2 = i3 := Fin.ext ((beq_iff_eq.mp h2).trans (beq_iff_eq.mp h3).symm)
            subst this
            simp [fRho0, faC, h1, h2]
          · simp [fRho0, faC, h1, h2]
    · rw [hA_r3 _ (by omega), hget_r3]
  obtain ⟨ff, fs, hfFin, hff⟩ := fold_dirtyFin (b := b) (b4 := b4) (b5 := b5) (b6 := b6) (negate :=
    negate) (hinvR3.append [fRho0, faC]) hlenA
    (by dsimp only [b7, b6, b5, b4]; omega) hge1 hge2 hge3
    (by rw [idxGetG_append [fRho0, faC] accR3 _ (by omega), idxGetG_append _ accG _ (by omega),
      hg13_0])
    (by rw [idxGetG_append [fRho0, faC] accR3 _ (by omega), idxGetG_append _ accG _ (by omega),
      hg21_0])
    (by rw [idxGetG_append [fRho0, faC] accR3 _ (by omega), idxGetG_append _ accG _ (by omega),
      hg29_0])
    (by rw [idxGetG_append [fRho0, faC] accR3 _ (by omega), hget_atan])
  refine ⟨ff, fs, ?_, fun x => by rw [hff x]; simp only [hg13_eq, hg21_eq, hg29_eq, finv1, finv2,
    fu1, fu2, fd41, fd42, fd43]⟩
  simpa only [List.append_assoc] using fold_append_chain (fold_append_chain (fold_append_chain
    (fold_append_chain
    (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      hfu1 hfu2) hfinv)
      hfd41) hfd42) hfd43) hfG) hfR) hfBa) hfFin

theorem fold_mkDirtyDerivNodes_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (kDirty : Fin 3) (negate : Bool) (aDih : QR) (tag : Nat) (s0 s1 s2 s3 : QR)
    (hLo : tag = 1 → allowLo kDirty) (hHi : tag ≠ 0 ∧ tag ≠ 1 → allowHi kDirty) :
    ∃ ff fs, FoldI evalLpFunI (mkDirtyDerivNodes kDirty negate aDih tag s0 s1 s2 s3) [] = some (ff
      :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨fdih, mdih, hfoldDih, hlenDih, hfdih⟩ := fold_lpDihBlock_tagged hcond kDirty.val
    kDirty.isLt tag hLo hHi acc0 hinv0
  rw [hlen0] at hfoldDih hlenDih
  set accDih := (fdih :: mdih) ++ acc0; have hinvDih : LpDeltaInv accDih := hinv0.append (fdih ::
    mdih)
  set b := 51 + (lpDihBlock kDirty.val tag 51).length
  have hlenDihTot : accDih.length = b := by
    simp only [accDih, List.length_append, hlenDih, hlen0, b]
    omega
  have hdih_get : idxGetG accDih (b - 1) = some fdih := idxG_head_app fdih mdih acc0 (by
    simp only [List.length_cons] at hlenDih
    omega)
  set fAtan : (Fin 6 → ℝ) → ℝ := fun x => fdih x * ((25 / 13 : ℝ) * const1)
  have hpre : FoldI evalLpFunI (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++ lpDihBlock
    kDirty.val tag 51 ++ [mk2 4 (b - 1) 22]) [] =
      some (fAtan :: accDih) := by
    simpa only [List.append_assoc] using fold_append_chain (fold_append_chain hfold0 hfoldDih)
      (show FoldI evalLpFunI [mk2 4 (b - 1) 22] accDih = some (fAtan :: accDih) by simp [FoldI,
        evalLpFunI, evalLpFun, mk2, hdih_get, hinvDih.hRhoSlope, fAtan])
  have hinv1 : LpDeltaInv (fAtan :: accDih) := hinvDih.append [fAtan]
  have hb1 : (fAtan :: accDih).length = b + 1 := by simp [hlenDihTot]
  have hAtan1 : idxGetG (fAtan :: accDih) b = some fAtan := hlenDihTot ▸ idxGetG_cons_top fAtan
    accDih
  fin_cases kDirty
  · obtain ⟨ff, fs, htail, hff⟩ :=
      fold_dirtyStepK 0 1 2 3 4 5 negate aDih b fdih (fAtan :: accDih)
        hinv1 hb1 hAtan1 (fun _ => rfl)
    exact ⟨ff, fs, by
        unfold mkDirtyDerivNodes cycPerm; dsimp only; unfold dirtyGNodes at htail
        simpa only [List.append_assoc, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val
            = 5 from rfl,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte] using fold_append_chain hpre htail,
      fun x hx => by rw [hff x]; simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih
        x hx, cycDihY]; rfl⟩
  · obtain ⟨ff, fs, htail, hff⟩ :=
      fold_dirtyStepK 1 2 0 4 5 3 negate aDih b fdih (fAtan :: accDih)
        hinv1 hb1 hAtan1 (fun x => by unfold sumX; ring)
    exact ⟨ff, fs, by
        unfold mkDirtyDerivNodes cycPerm; dsimp only; unfold dirtyGNodes at htail
        simpa only [List.append_assoc, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val
            = 5 from rfl,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte] using fold_append_chain hpre htail,
      fun x hx => by
        have hdelta : deltaXY x = deltaY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by
          unfold deltaXY deltaY deltaX
          ring
        rw [hff x]
        simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih x hx, cycDihY, hdelta]
        rfl⟩
  · obtain ⟨ff, fs, htail, hff⟩ :=
      fold_dirtyStepK 2 0 1 5 3 4 negate aDih b fdih (fAtan :: accDih)
        hinv1 hb1 hAtan1 (fun x => by unfold sumX; ring)
    exact ⟨ff, fs, by
        unfold mkDirtyDerivNodes cycPerm; dsimp only; unfold dirtyGNodes at htail
        simpa only [List.append_assoc, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val
            = 5 from rfl,
          show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte] using fold_append_chain hpre htail,
      fun x hx => by
        have hdelta : deltaXY x = deltaY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by
          unfold deltaXY deltaY deltaX
          ring
        rw [hff x]
        simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih x hx, cycDihY, hdelta]
        rfl⟩

theorem dirtyDeriv_pos_of_treeL2Plus_tagged (kDirty : Fin 3) (negate : Bool) (aDih : QR)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ tag, ok tag = true → (tag = 1 → allowLo kDirty) ∧ (tag ≠ 0 ∧ tag ≠ 1 → allowHi kDirty))
    (htags : treeTagsOk ok tree = true)
    (hchk : CheckLpTreeOK [mkDirtyDerivAdapter kDirty negate aDih] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ) x := by
  refine checkLpTreeOK_single_sound (gatedAdapter ok (mkDirtyDerivAdapter kDirty negate aDih)) _
    guard root ?_ ?_ symPairs tree
    (checkLpTreeOK_gate_of ok _ guard tree symPairs root htags hchk)
  · intro tag sqrts nd h; unfold gatedAdapter at h; split_ifs at h with hs
    · unfold mkDirtyDerivAdapter at h; split at h
      · unfold mkDirtyDerivNodes at h
        refine vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list
          (vocab_list
          (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list
            (vocab_list
            vocab_lpPrelude (vocab_lpDelta _ _ _ _ _)) (vocab_lpDih _ _ _)) ?_)
            (vocab_ups _ _ _ _)) (vocab_ups _ _ _ _)) ?_)
            (vocab_d4 _ _ _ _ _ _ _ _)) (vocab_d4 _ _ _ _ _ _ _ _)) (vocab_d4 _ _ _ _ _ _ _ _)) ?_)
            (vocab_rho _ _)) (vocab_rho _ _)) (vocab_rho _ _)) ?_) ?_) ?_ nd h <;>
          cases negate <;> simp [mk2, mkc]
      · simp at h
    · simp at h
  · intro tag sqrts hne; unfold gatedAdapter at hne ⊢; split_ifs at hne ⊢ with hs
    · obtain ⟨hl, hh⟩ := hok tag hs; unfold mkDirtyDerivAdapter at hne ⊢
      split at hne
      · exact fold_mkDirtyDerivNodes_tagged hcond kDirty negate aDih tag _ _ _ _ hl hh
      · exact absurd rfl hne
    · exact absurd rfl hne

end Kepler.Nli.LpCompact.CloseW1
