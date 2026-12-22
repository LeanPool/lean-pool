/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Wave 3A LP DenseCore kernel-twin soundness bridge (cache half)
-- NOTE: Pure-Init exact equivalence proof `buildDenseCache_eq_spec` (zero Mathlib)
module

public import LeanPool.Kepler.LP.DenseCore.Checker

@[expose] public section


namespace Kepler.Text.LP.DenseCore.Core

-- Shared kernel-twin bridge lemmas (namespaced to avoid downstream name clashes).
namespace KSound

/-! ## §1 Pure-Init Bit & Arithmetic Bridges -/

theorem ble_31_eq_blt_32 (a : Nat) : Nat.ble a 31 = Nat.blt a 32 := by
  apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq, Nat.blt_eq]; omega

theorem ble_eq_not_blt (a b : Nat) : Nat.ble a b = !Nat.blt b a := by
  by_cases h : a ≤ b
  · have h1 : Nat.ble a b = true := Nat.ble_eq.mpr h
    have h2 : Nat.blt b a = false := by
      cases hh : Nat.blt b a
      · rfl
      · have := Nat.blt_eq.mp hh; omega
    rw [h1, h2]; rfl
  · have h1 : Nat.ble a b = false := by
      cases hh : Nat.ble a b
      · rfl
      · have := Nat.ble_eq.mp hh; omega
    have h2 : Nat.blt b a = true := Nat.blt_eq.mpr (by omega)
    rw [h1, h2]; rfl

theorem pairKey_eq_shl5 (u v : Nat) :
    Nat.add u (Nat.shiftLeft v 5) = pairKey u v := by
  show u + v <<< 5 = u + 32 * v
  rw [Nat.shiftLeft_eq]; omega

theorem bitTest_eq_casesOn (m i : Nat) :
    Bool.casesOn (Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0) true false = bitTest m i := by
  unfold bitTest; cases Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0 <;> rfl

/-! ## §2 `L8` Kernel Twin Equivalence -/

theorem l8_take8K_eq {α : Type} (xs : List α) : L8.take8K xs = L8.take8 xs := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, r7⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

theorem l8_take64K_eq {α : Type} (xs : List α) : L8.take64K xs = L8.take64 xs := by
  iterate 64 (rcases xs with _ | ⟨_, xs⟩; · rfl)
  rfl

theorem l8_ofList2K_eq {α : Type} (l : List α) : L8.ofList2K l = L8.ofList 2 l := by
  show (L8.take64K l).1 = (L8.take64 l).1
  rw [l8_take64K_eq]

theorem l8_ofList3K_eq {α : Type} (l : List α) : L8.ofList3K l = L8.ofList 3 l := by
  cases l with
  | nil => rfl
  | cons a r =>
    simp only [L8.ofList3K, L8.ofList, l8_take64K_eq]
    generalize L8.take64 (a :: r) = q
    obtain ⟨c0, _ | ⟨b0, r0⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b0 :: r0) = q
    obtain ⟨c1, _ | ⟨b1, r1⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b1 :: r1) = q
    obtain ⟨c2, _ | ⟨b2, r2⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b2 :: r2) = q
    obtain ⟨c3, _ | ⟨b3, r3⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b3 :: r3) = q
    obtain ⟨c4, _ | ⟨b4, r4⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b4 :: r4) = q
    obtain ⟨c5, _ | ⟨b5, r5⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b5 :: r5) = q
    obtain ⟨c6, _ | ⟨b6, r6⟩⟩ := q; · rfl
    rfl

theorem l8_pickClamp {α : Type} (i : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : α) :
    Bool.casesOn (Nat.ble i 7) c7 (L8.pick8 i c0 c1 c2 c3 c4 c5 c6 c7) =
    (match i with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | m + 8 =>
    have h : Nat.ble (m + 8) 7 = false := by
      cases hb : Nat.ble (m + 8) 7
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    rw [h]; rfl

theorem land7_lt8 (k : Nat) : Nat.land k 7 < 8 := by
  have h : Nat.land k 7 = k % 8 := Nat.and_two_pow_sub_one_eq_mod k 3
  rw [h]; exact Nat.mod_lt k (by decide)

theorem l8_pick_land7 {α : Type} (j : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : α) :
    L8.pick8 (Nat.land j 7) c0 c1 c2 c3 c4 c5 c6 c7 =
    (match Nat.land j 7 with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7) := by
  have hi := land7_lt8 j
  generalize Nat.land j 7 = i at hi ⊢
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | m + 8, h => exact absurd h (by omega)

theorem l8_get1K_eq {α : Type} (i : Nat) (hi : i < 8) (defv : α) (t : L8 α) :
    L8.get1K i defv t = L8.get1D i defv t := by
  cases t with
  | e => rfl
  | l _ => rfl
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    match i, hi with
    | 0, _ => cases c0 <;> rfl
    | 1, _ => cases c1 <;> rfl
    | 2, _ => cases c2 <;> rfl
    | 3, _ => cases c3 <;> rfl
    | 4, _ => cases c4 <;> rfl
    | 5, _ => cases c5 <;> rfl
    | 6, _ => cases c6 <;> rfl
    | 7, _ => cases c7 <;> rfl
    | m + 8, h => exact absurd h (by omega)

theorem l8_get2K_eq {α : Type} (k : Nat) (defv : α) (t : L8 α) :
    L8.get2K k defv t = L8.getD 2 k defv t := by
  cases t with
  | e => rfl
  | l _ => rfl
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    show L8.get1K (Nat.land k 7) defv
        (Bool.casesOn (Nat.ble (Nat.shiftRight k 3) 7) c7
          (L8.pick8 (Nat.shiftRight k 3) c0 c1 c2 c3 c4 c5 c6 c7)) =
      L8.get1D (Nat.land k 7) defv
        (match Nat.shiftRight k 3 with
          | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7)
    rw [l8_pickClamp, l8_get1K_eq _ (land7_lt8 k)]

theorem l8_get3K_eq {α : Type} (k : Nat) (defv : α) (t : L8 α) :
    L8.get3K k defv t = L8.getD 3 k defv t := by
  cases t with
  | e => rfl
  | l _ => rfl
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    show L8.casesOn (Bool.casesOn (Nat.ble (Nat.shiftRight k 6) 7) c7
          (L8.pick8 (Nat.shiftRight k 6) c0 c1 c2 c3 c4 c5 c6 c7)) defv (fun _ => defv)
          (fun d0 d1 d2 d3 d4 d5 d6 d7 =>
            L8.get1K (Nat.land k 7) defv
              (L8.pick8 (Nat.land (Nat.shiftRight k 3) 7) d0 d1 d2 d3 d4 d5 d6 d7)) =
      L8.get2D (Nat.land (Nat.shiftRight k 3) 7) (Nat.land k 7) defv
        (match Nat.shiftRight k 6 with
          | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7)
    rw [l8_pickClamp]
    generalize (match Nat.shiftRight k 6 with
          | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7) = s
    cases s with
    | e => rfl
    | l _ => rfl
    | n d0 d1 d2 d3 d4 d5 d6 d7 =>
      show L8.get1K (Nat.land k 7) defv
          (L8.pick8 (Nat.land (Nat.shiftRight k 3) 7) d0 d1 d2 d3 d4 d5 d6 d7) =
        L8.get1D (Nat.land k 7) defv
          (match Nat.land (Nat.shiftRight k 3) 7 with
            | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => d6 | _ => d7)
      rw [l8_pick_land7, l8_get1K_eq _ (land7_lt8 k)]

end KSound

open KSound

/-! ## §3 `buildDenseCache` helper equivalences -/

private theorem listLenK_eq {α : Type} (xs : List α) : listLenK xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => show Nat.succ (listLenK _) = _; rw [ih]; rfl

private theorem faceVertsOkK_eq (f : List Nat) : faceVertsOkK f = f.all (fun x => Nat.blt x 32) := by
  induction f with
  | nil => rfl
  | cons x xs ih =>
    show Bool.casesOn (Nat.ble x 31) false (faceVertsOkK xs) = (Nat.blt x 32 && xs.all (fun x => Nat.blt x 32))
    rw [ble_31_eq_blt_32, ih]; cases Nat.blt x 32 <;> rfl

private noncomputable def fbAux (faces : List (List Nat)) : Nat → Bool :=
  List.rec (fun n => Nat.ble n 31)
    (fun f _ ih n => List.casesOn f false fun _ _ => Bool.casesOn (faceVertsOkK f) false (ih (Nat.succ n)))
    faces

private theorem fbAux_eq (faces : List (List Nat)) (n : Nat) :
    fbAux faces n =
    (Nat.blt (n + faces.length) 32 && faces.all (fun f => Nat.blt 0 f.length && f.all (fun x => Nat.blt x 32))) := by
  induction faces generalizing n with
  | nil =>
    show Nat.ble n 31 = _
    simp only [List.length_nil, Nat.add_zero, List.all_nil, Bool.and_true]
    exact ble_31_eq_blt_32 n
  | cons f fs ih =>
    cases f with
    | nil =>
      show false = _
      simp only [List.all_cons, List.length_nil]
      have h0 : Nat.blt 0 0 = false := rfl
      rw [h0]; simp
    | cons a as =>
      show (Bool.casesOn (motive := fun _ => Bool) (faceVertsOkK (a :: as)) false (fbAux fs (Nat.succ n))) = _
      rw [faceVertsOkK_eq, ih (Nat.succ n)]
      have hl : n + ((a :: as) :: fs).length = Nat.succ n + fs.length := by
        simp only [List.length_cons]; omega
      have hp : Nat.blt 0 (a :: as).length = true := rfl
      simp only [hl, List.all_cons, hp, Bool.true_and]
      generalize (Nat.blt a 32 && as.all fun x => Nat.blt x 32) = c
      cases c <;> simp

private theorem facesBoundOkK_eq (faces : List (List Nat)) : facesBoundOkK faces = facesBoundOk faces := by
  show fbAux faces 0 = _
  rw [fbAux_eq faces 0, Nat.zero_add]; rfl

private theorem checkNodupDartsNatK_eq (rds : List RawDart) (seen : Nat) :
    checkNodupDartsNatK rds seen = checkNodupDartsNat rds seen := by
  induction rds generalizing seen with
  | nil => rfl
  | cons rd rds ih =>
    unfold checkNodupDartsNatK at ih ⊢
    dsimp only
    rw [pairKey_eq_shl5]
    simp only [checkNodupDartsNat]
    cases Nat.beq (Nat.land seen (Nat.shiftLeft 1 (pairKey rd.d.1 rd.d.2))) 0
    · rfl
    · exact ih _

private theorem buildRawDartsAllK_eq (fs : List (List Nat)) (fi di : Nat) :
    buildRawDartsAllK fs fi di = buildRawDartsAll fi di fs := by
  induction fs generalizing fi di with
  | nil => rfl
  | cons f fs ih =>
    unfold buildRawDartsAllK at ih ⊢
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, r6⟩⟩⟩⟩⟩⟩
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih, listLenK_eq, listLenK_eq]; rfl

private theorem revAuxK_eq {α : Type} (xs acc : List α) : revAuxK xs acc = xs.reverseAux acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)

private theorem flattenRevK_eq (fs : List (List Nat)) (acc : List Nat) :
    flattenRevK fs acc = flattenRev fs acc := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    show flattenRevK fs (revAuxK f acc) = flattenRev fs (f.reverseAux acc)
    rw [revAuxK_eq]; exact ih _

private theorem elementsGoFastK_eq (xs : List Nat) (seen : Nat) (acc : List Nat) :
    elementsGoFastK xs seen acc = elementsGoFast xs seen acc := by
  induction xs generalizing seen acc with
  | nil => rfl
  | cons x xs ih =>
    unfold elementsGoFastK at ih ⊢
    dsimp only
    simp only [elementsGoFast]
    cases Nat.beq (Nat.land seen (Nat.shiftLeft 1 x)) 0
    · exact ih _ _
    · exact ih _ _

private theorem dedupEdgesAndIdxK_eq (rds : List RawDart) (seen ei idxNat : Nat) :
    dedupEdgesAndIdxK rds seen ei idxNat = dedupEdgesAndIdx rds seen ei idxNat := by
  induction rds generalizing seen ei idxNat with
  | nil => rfl
  | cons rd rds ih =>
    rcases rd with ⟨⟨u, v⟩, di, fi, fl, nd, pd, ndi, pdi⟩
    unfold dedupEdgesAndIdxK at ih ⊢
    dsimp only at ih ⊢
    simp only [dedupEdgesAndIdx, canonPair, pairKey_eq_shl5] at ih ⊢
    cases hb : Nat.ble u v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.land seen (Nat.shiftLeft 1 (pairKey v u))) 0
      · simp only [Bool.not_false, ↓reduceIte]; exact ih _ _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [ih]
    · simp only [↓reduceIte]
      cases Nat.beq (Nat.land seen (Nat.shiftLeft 1 (pairKey u v))) 0
      · simp only [Bool.not_false, ↓reduceIte]; exact ih _ _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [ih]

private theorem buildNodeIdxAndMaskK_eq (vs : List Nat) (ni idxNat m : Nat) :
    buildNodeIdxAndMaskK vs ni idxNat m = buildNodeIdxAndMask ni vs idxNat m := by
  induction vs generalizing ni idxNat m with
  | nil => rfl
  | cons v vs ih => exact ih (Nat.succ ni) _ _

private theorem buildPairListMaskK_eq (ps : List (Nat × Nat)) (m : Nat) :
    buildPairListMaskK ps m = buildPairListMask ps m := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    unfold buildPairListMaskK at ih ⊢
    dsimp only
    simp only [buildPairListMask, setBit]
    rw [ble_31_eq_blt_32 p.1, ble_31_eq_blt_32 p.2, pairKey_eq_shl5 p.1 p.2, pairKey_eq_shl5 p.2 p.1]
    cases Nat.blt p.1 32 <;> cases Nat.blt p.2 32 <;> exact ih _

private theorem buildBoolMaskK_eq (bs : List Bool) (i m : Nat) :
    buildBoolMaskK bs i m = buildBoolMask i bs m := by
  induction bs generalizing i m with
  | nil => rfl
  | cons b bs ih =>
    unfold buildBoolMaskK at ih ⊢
    dsimp only
    simp only [buildBoolMask, setBit]
    cases b <;> exact ih _ _

private theorem buildRawPairNatK_eq (rds : List RawDart) (acc : Nat) :
    buildRawPairNatK rds acc = buildRawPairNat rds acc := by
  induction rds generalizing acc with
  | nil => rfl
  | cons rd rds ih =>
    unfold buildRawPairNatK at ih ⊢
    dsimp only
    rw [pairKey_eq_shl5]; exact ih _

private theorem collectNodeDartsK_eq (v baseAz baseRh : Nat) (rds : List RawDart) :
    collectNodeDartsK v baseAz baseRh rds = collectNodeDarts v baseAz baseRh rds := by
  induction rds with
  | nil => rfl
  | cons rd rds ih =>
    unfold collectNodeDartsK at ih ⊢
    dsimp only
    rw [ih]
    simp only [collectNodeDarts]
    cases Nat.beq rd.d.1 v <;> rfl

private theorem buildNodeInfosAuxK_eq (rawDarts : List RawDart) (baseLn baseRho baseAz baseRh : Nat)
    (vs : List Nat) (ni : Nat) :
    buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh vs ni =
    buildNodeInfosAux rawDarts baseLn baseRho baseAz baseRh ni vs := by
  induction vs generalizing ni with
  | nil => rfl
  | cons v vs ih =>
    unfold buildNodeInfosAuxK at ih ⊢
    dsimp only
    rw [collectNodeDartsK_eq, ih]; rfl

private theorem flenSel_eq (fl x0 : Nat) :
    Bool.casesOn (Nat.beq fl 3)
      (Bool.casesOn (Nat.beq fl 4)
        (Bool.casesOn (Nat.beq fl 5) (rangeAdd x0 fl)
          [x0, Nat.add x0 1, Nat.add x0 2, Nat.add x0 3, Nat.add x0 4])
        [x0, Nat.add x0 1, Nat.add x0 2, Nat.add x0 3])
      [x0, Nat.add x0 1, Nat.add x0 2] =
    (match fl with
     | 3 => [x0, Nat.add x0 1, Nat.add x0 2]
     | 4 => [x0, Nat.add x0 1, Nat.add x0 2, Nat.add x0 3]
     | 5 => [x0, Nat.add x0 1, Nat.add x0 2, Nat.add x0 3, Nat.add x0 4]
     | _ => rangeAdd x0 fl) := by
  match fl with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | m + 6 =>
    have h3 : Nat.beq (m + 6) 3 = false := by
      cases h : Nat.beq (m + 6) 3
      · rfl
      · have := Nat.beq_eq.mp h; omega
    have h4 : Nat.beq (m + 6) 4 = false := by
      cases h : Nat.beq (m + 6) 4
      · rfl
      · have := Nat.beq_eq.mp h; omega
    have h5 : Nat.beq (m + 6) 5 = false := by
      cases h : Nat.beq (m + 6) 5
      · rfl
      · have := Nat.beq_eq.mp h; omega
    rw [h3, h4, h5]; rfl

private theorem buildFaceInfosAuxK_eq (oldMask baseSol baseTau baseAz baseRh : Nat)
    (fs : List (List Nat)) (fi di : Nat) :
    buildFaceInfosAuxK oldMask baseSol baseTau baseAz baseRh fs fi di =
    buildFaceInfosAux oldMask baseSol baseTau baseAz baseRh fi di fs := by
  induction fs generalizing fi di with
  | nil => rfl
  | cons f fs ih =>
    unfold buildFaceInfosAuxK at ih ⊢
    dsimp only
    rw [ih, listLenK_eq]
    simp only [buildFaceInfosAux]
    congr 1
    congr 1
    all_goals first | rfl | exact bitTest_eq_casesOn _ _ | exact flenSel_eq _ _

private theorem mapK_eq {α β : Type} (f : α → β) (xs : List α) : mapK f xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => show f x :: mapK f xs = _; rw [ih]; rfl

private theorem filterMapK_eq {α β : Type} (p : α → Bool) (f : α → β) (xs : List α) :
    filterMapK p f xs = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (Bool.casesOn (motive := fun _ => List β) (p x) (filterMapK p f xs) (f x :: filterMapK p f xs)) = _
    rw [ih]; cases hp : p x <;> simp [hp]

/-! ## §4 `Bool.rec` normal-form rewriting & `buildDenseCache_eq_spec` -/

private theorem nf_rec_tf (c : Bool) : Bool.rec (motive := fun _ => Bool) true false c = !c := by
  cases c <;> rfl

private theorem nf_ite {α : Type} (c : Bool) [inst : Decidable (c = true)] (a b : α) :
    @ite α (c = true) inst a b = Bool.rec (motive := fun _ => α) b a c := by
  cases c
  · exact ite_eq_right Bool.false_ne_true
  · exact ite_eq_left rfl

private theorem nf_rec_not {α : Type} (c : Bool) (f t : α) :
    Bool.rec (motive := fun _ => α) f t (!c) = Bool.rec (motive := fun _ => α) t f c := by
  cases c <;> rfl

private theorem nf_or (a b : Bool) : (a || b) = Bool.rec (motive := fun _ => Bool) b true a := by
  cases a <;> rfl

private theorem nf_rec_rec {α : Type} (c x y : Bool) (f t : α) :
    Bool.rec (motive := fun _ => α) f t (Bool.rec (motive := fun _ => Bool) x y c) =
    Bool.rec (motive := fun _ => α) (Bool.rec (motive := fun _ => α) f t x)
      (Bool.rec (motive := fun _ => α) f t y) c := by
  cases c <;> rfl

private theorem nf_isEmpty {β : Type} (q : List β) :
    (!q.isEmpty) = List.rec (motive := fun _ => Bool) false (fun _ _ _ => true) q := by
  cases q <;> rfl

public theorem buildDenseCache_eq_spec (fs : DenseFaceState) :
    buildDenseCache fs = buildDenseCacheSpec fs := by
  show buildDenseCacheK fs = _
  unfold buildDenseCacheK buildDenseCacheSpec assembleDenseCache elementsOfFacesFast
  simp only [nf_ite]
  simp only [facesBoundOkK_eq, buildRawDartsAllK_eq, checkNodupDartsNatK_eq, flattenRevK_eq,
    elementsGoFastK_eq, dedupEdgesAndIdxK_eq, listLenK_eq, buildNodeIdxAndMaskK_eq,
    buildRawPairNatK_eq, buildBoolMaskK_eq, buildPairListMaskK_eq, buildNodeInfosAuxK_eq,
    buildFaceInfosAuxK_eq, mapK_eq, filterMapK_eq, l8_ofList2K_eq, l8_ofList3K_eq, l8_get2K_eq,
    pairKey_eq_shl5, bitTest, getRawPairWord, ble_eq_not_blt,
    nf_rec_tf, nf_rec_not, nf_or, nf_rec_rec, nf_isEmpty]

-- V7B_PACKED_START

/-! ## §5 Packed Cache Equivalence & Soundness (`buildPackedCacheK_sound`) -/

private theorem nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_lor_def (a b : Nat) : Nat.lor a b = a ||| b := rfl
private theorem nat_land_def (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem nat_shl_def (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private theorem nat_shr_def (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

private theorem ble_some_peel {α : Type} {a b : Nat} {r : Option α} {f : α}
    (h : Bool.casesOn (Nat.ble a b) none r = some f) : Nat.ble a b = true ∧ r = some f := by
  cases hb : Nat.ble a b
  · rw [hb] at h; cases h
  · rw [hb] at h; exact ⟨rfl, h⟩

private theorem opt_some_peel {α β : Type} {o : Option α} {k : α → Option β} {res : β}
    (h : Option.casesOn o none k = some res) : ∃ x, o = some x ∧ k x = some res := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩

private theorem tb_lt_pow {a w k : Nat} (ha : a < 2 ^ w) (hk : w ≤ k) : a.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk))

private theorem lor_lt_left {a b w : Nat} (h : Nat.lor a b < 2 ^ w) : a < 2 ^ w := by
  rcases Nat.lt_or_ge a (2 ^ w) with hlt | hge
  · exact hlt
  · exfalso
    have hq : 0 < a / 2 ^ w := Nat.div_pos hge (Nat.two_pow_pos w)
    have ⟨r, hr⟩ : ∃ r, (a / 2 ^ w).testBit r = true := by
      exact Classical.byContradiction fun hall => by
        have hz : a / 2 ^ w = 0 := Nat.eq_of_testBit_eq fun r => by
          cases ht : (a / 2 ^ w).testBit r
          · simp
          · exact absurd ⟨r, ht⟩ hall
        omega
    have ht : a.testBit (w + r) = true := by rwa [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
    have hf := tb_lt_pow h (show w ≤ w + r by omega)
    rw [nat_lor_def, Nat.testBit_or, ht, Bool.true_or] at hf; cases hf

private theorem lor_lt_right {a b w : Nat} (h : Nat.lor a b < 2 ^ w) : b < 2 ^ w := by
  rw [nat_lor_def, Nat.or_comm, ← nat_lor_def] at h; exact lor_lt_left h

private theorem lt_two_pow_of_tb_false {a W : Nat} (h : ∀ k, W ≤ k → a.testBit k = false) : a < 2 ^ W := by
  have heq : a = a % 2 ^ W := by
    rw [← Nat.and_two_pow_sub_one_eq_mod]; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
    by_cases hk : k < W
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true]
    · rw [h k (by omega), Bool.false_and]
  rw [heq]; exact Nat.mod_lt a (Nat.two_pow_pos W)

private theorem match_bool_of_tb_at {w o : Nat} {x : Bool} (ht : w.testBit o = x) :
    Nat.beq (Nat.land (Nat.shiftRight w o) 1) 0 = !x := by
  have hmod : Nat.land (Nat.shiftRight w o) 1 = (w >>> o) % 2 := by
    rw [nat_land_def, nat_shr_def]; exact Nat.and_two_pow_sub_one_eq_mod (w >>> o) 1
  have h0 : w.testBit o = decide ((w >>> o) % 2 = 1) := by
    have hsr : (w >>> o).testBit 0 = w.testBit (o + 0) := Nat.testBit_shiftRight w
    rw [Nat.add_zero] at hsr
    rw [← hsr, Nat.testBit_zero]
  rw [h0] at ht; rw [hmod, ← ht]
  by_cases h1 : (w >>> o) % 2 = 1
  · rw [h1]; decide
  · have hz : (w >>> o) % 2 = 0 := by omega
    rw [hz]; decide

private theorem match_bool_of_tb_zero {w : Nat} {x : Bool} (ht : w.testBit 0 = x) :
    Nat.beq (Nat.land w 1) 0 = !x := match_bool_of_tb_at (o := 0) ht

private theorem match_nat_of_tb_at {w o width m val : Nat}
    (hm : m = 2 ^ width - 1) (hval : val < 2 ^ width) (ht : ∀ k, k < width → w.testBit (o + k) = val.testBit k) :
    Nat.land (Nat.shiftRight w o) m = val := by
  subst hm; apply Nat.eq_of_testBit_eq; intro k
  rw [nat_land_def, nat_shr_def, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < width
  · simp [hk, ht k hk]
  · have hfa : decide (k < width) = false := by simp [hk]
    rw [hfa, Bool.and_false, tb_lt_pow hval (by omega)]

private theorem match_nat_of_tb_zero {w width m val : Nat}
    (hm : m = 2 ^ width - 1) (hval : val < 2 ^ width) (ht : ∀ k, k < width → w.testBit k = val.testBit k) :
    Nat.land w m = val := match_nat_of_tb_at (o := 0) hm hval (fun k hk => by simpa using ht k hk)

private def packSegs : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | [(o, _, v)] => Nat.shiftLeft v o
  | (o, _, v) :: rest => Nat.lor (Nat.shiftLeft v o) (packSegs rest)

private inductive SegsOk : Nat → Nat → List (Nat × Nat × Nat) → Prop where
  | nil {lo hi} : lo ≤ hi → SegsOk lo hi []
  | cons {lo hi o w v rest} : lo ≤ o → o + w ≤ hi → v < 2 ^ w → SegsOk (o + w) hi rest → SegsOk lo hi ((o, w, v) :: rest)

private theorem packSegs_tb_out {lo hi segs} (hok : SegsOk lo hi segs) :
    ∀ b, (b < lo ∨ hi ≤ b) → (packSegs segs).testBit b = false := by
  induction hok with
  | nil _ => intro b _; simp [packSegs]
  | @cons lo hi o w v rest hlo hhi hv hrest ih =>
    intro b hb
    have hb_self : (Nat.shiftLeft v o).testBit b = false := by
      rw [nat_shl_def, Nat.testBit_shiftLeft]
      cases hb with
      | inl h =>
        have hf : decide (o ≤ b) = false := by simp; omega
        rw [hf, Bool.false_and]
      | inr h =>
        rw [tb_lt_pow hv (by omega), Bool.and_false]
    cases rest with
    | nil => exact hb_self
    | cons hd tl =>
      have hb_r := ih b (by cases hb with | inl h => exact Or.inl (by omega) | inr h => exact Or.inr h)
      show (Nat.lor (Nat.shiftLeft v o) (packSegs (hd :: tl))).testBit b = false
      rw [nat_lor_def, Nat.testBit_or, hb_self, hb_r, Bool.or_false]

private theorem packSegs_lt {lo hi segs} (hok : SegsOk lo hi segs) : packSegs segs < 2 ^ hi :=
  lt_two_pow_of_tb_false (fun b hb => packSegs_tb_out hok b (Or.inr hb))

private theorem segsOk_ge {lo hi segs} (hok : SegsOk lo hi segs) :
    ∀ a b c, (a, b, c) ∈ segs → lo ≤ a := by
  induction hok with
  | nil _ => intro _ _ _ hm; cases hm
  | @cons _ _ o1 _ _ _ h1 _ _ _ ih1 =>
    intro a b c hm; cases hm with | head => exact h1 | tail _ hm1 => have := ih1 a b c hm1; omega

private theorem segsOk_hi {lo hi segs} (hok : SegsOk lo hi segs) :
    ∀ a b c, (a, b, c) ∈ segs → a + b ≤ hi := by
  induction hok with
  | nil _ => intro _ _ _ hm; cases hm
  | @cons _ _ _ _ _ _ _ h2 _ _ ih1 =>
    intro a b c hm; cases hm with | head => exact h2 | tail _ hm1 => exact ih1 a b c hm1

private theorem packSegs_tb_mem {lo hi segs} (hok : SegsOk lo hi segs) :
    ∀ o w v, (o, w, v) ∈ segs → ∀ k, k < w → (packSegs segs).testBit (o + k) = v.testBit k := by
  induction hok with
  | nil _ => intro _ _ _ hm; cases hm
  | @cons lo hi o0 w0 v0 rest hlo hhi hv0 hrest ih =>
    intro o w v hm k hk
    cases hm with
    | head =>
      cases rest with
      | nil => show (Nat.shiftLeft v0 o0).testBit (o0 + k) = v0.testBit k; rw [nat_shl_def, Nat.testBit_shiftLeft]; simp
      | cons hd tl =>
        show (Nat.lor (Nat.shiftLeft v0 o0) (packSegs (hd :: tl))).testBit (o0 + k) = v0.testBit k
        rw [nat_lor_def, Nat.testBit_or, nat_shl_def, Nat.testBit_shiftLeft, packSegs_tb_out hrest (o0 + k) (Or.inl (by omega))]
        simp
    | tail _ hm' =>
      have hge := segsOk_ge hrest o w v hm'
      cases rest with
      | nil => cases hm'
      | cons hd tl =>
        show (Nat.lor (Nat.shiftLeft v0 o0) (packSegs (hd :: tl))).testBit (o + k) = v.testBit k
        rw [nat_lor_def, Nat.testBit_or, nat_shl_def, Nat.testBit_shiftLeft, ih o w v hm' k hk, tb_lt_pow hv0 (by omega), Bool.and_false, Bool.false_or]

private theorem packSegs_get_of_tb {hi : Nat} {segs : List (Nat × Nat × Nat)} {w : Nat} (hok : SegsOk 0 hi segs)
    (hwtb : ∀ r, r < hi → w.testBit r = (packSegs segs).testBit r) :
    ∀ o wd v, (o, wd, v) ∈ segs → ∀ k, k < wd → w.testBit (o + k) = v.testBit k := by
  intro o wd v hm k hk
  rw [hwtb (o + k) (by have := segsOk_hi hok o wd v hm; omega)]
  exact packSegs_tb_mem hok o wd v hm k hk

private theorem packListAuxK_spec {α : Type} (shBits : Nat) (f : α → Option Nat)
    (hbnd : ∀ x v, f x = some v → v < 2 ^ (2 ^ shBits)) (xs : List α) :
    ∀ (k acc res : Nat), acc < 2 ^ (k * 2 ^ shBits) → packListAuxK shBits f xs k acc = some res →
      (∀ b, (b < k * 2 ^ shBits ∨ (k + xs.length) * 2 ^ shBits ≤ b) → res.testBit b = acc.testBit b) ∧
      (∀ (j : Nat) (hj : j < xs.length), ∃ v, f xs[j] = some v ∧
        ∀ r, r < 2 ^ shBits → (Nat.shiftRight res (Nat.shiftLeft (k + j) shBits)).testBit r = v.testBit r) := by
  induction xs with
  | nil => intro k acc res _ h; rw [← Option.some.inj h]; exact ⟨fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons x xs ih =>
    intro k acc res hacc h; unfold packListAuxK at h; dsimp only at h
    obtain ⟨v, hfx, hr⟩ := opt_some_peel h; have hv := hbnd x v hfx
    have hsh : Nat.shiftLeft k shBits = k * 2 ^ shBits := by rw [nat_shl_def, Nat.shiftLeft_eq]
    have hacc' : Nat.lor acc (Nat.shiftLeft v (Nat.shiftLeft k shBits)) < 2 ^ (Nat.succ k * 2 ^ shBits) := by
      apply lt_two_pow_of_tb_false; intro b hb; rw [nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hsh]
      rw [Nat.succ_mul] at hb; have h1 : k * 2 ^ shBits ≤ b := Nat.le_trans (Nat.le_add_right _ _) hb
      rw [tb_lt_pow hacc h1, tb_lt_pow hv (Nat.le_sub_of_add_le (by rwa [Nat.add_comm] at hb)), Bool.and_false, Bool.or_false]
    obtain ⟨hout, hin⟩ := ih (Nat.succ k) _ res hacc' hr
    refine ⟨fun b hb => ?_, fun j hj => ?_⟩
    · have hb' : b < Nat.succ k * 2 ^ shBits ∨ (Nat.succ k + xs.length) * 2 ^ shBits ≤ b := by
        simp only [List.length_cons] at hb; rw [Nat.succ_mul]
        have he1 : Nat.succ k + xs.length = k + (xs.length + 1) := by omega
        have he2 : k * 2 ^ shBits ≤ k * 2 ^ shBits + 2 ^ shBits := Nat.le_add_right _ _
        cases hb with | inl h1 => exact Or.inl (by omega) | inr h2 => exact Or.inr (by rwa [he1])
      rw [hout b hb', nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hsh]
      cases hb with
      | inl hlt => simp [show decide (k * 2 ^ shBits ≤ b) = false by simp; omega]
      | inr hge =>
        simp only [List.length_cons] at hge
        have hle := Nat.mul_le_mul_right (2 ^ shBits) (show k + 1 ≤ k + (xs.length + 1) by omega)
        rw [Nat.add_mul, Nat.one_mul] at hle
        rw [tb_lt_pow hv (by omega), Bool.and_false, Bool.or_false]
    · cases j with
      | zero =>
        refine ⟨v, hfx, fun r hr_lt => ?_⟩
        rw [Nat.add_zero, nat_shr_def, Nat.testBit_shiftRight, hsh, hout _ (Or.inl (by rw [Nat.succ_mul]; omega))]
        rw [nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hsh]
        have hsub : k * 2 ^ shBits + r - k * 2 ^ shBits = r := by omega
        have hd : decide (k * 2 ^ shBits ≤ k * 2 ^ shBits + r) = true := by simp
        rw [tb_lt_pow hacc (by omega), hd, hsub, Bool.true_and, Bool.false_or]
      | succ j' =>
        have hj' : j' < xs.length := by simp [List.length_cons] at hj; omega
        simpa [show k + (j' + 1) = Nat.succ k + j' by omega] using hin j' hj'

private theorem packListAuxK_get {α : Type} (shBits : Nat) (f : α → Option Nat)
    (hbnd : ∀ x v, f x = some v → v < 2 ^ (2 ^ shBits)) {xs : List α} {res : Nat}
    (h : packListAuxK shBits f xs 0 0 = some res) (j : Nat) (hj : j < xs.length) :
    ∃ v, f xs[j] = some v ∧ ∀ r, r < 2 ^ shBits → (Nat.shiftRight res (Nat.shiftLeft j shBits)).testBit r = v.testBit r := by
  simpa using (packListAuxK_spec shBits f hbnd xs 0 0 res (by simp) h).2 j hj

private theorem packFilterListAuxK_eq {α : Type} (shBits : Nat) (p : α → Bool) (f : α → Option Nat)
    (xs : List α) (k acc : Nat) :
    packFilterListAuxK shBits p f xs k acc = Option.map (fun r => (k + (xs.filter p).length, r)) (packListAuxK shBits f (xs.filter p) k acc) := by
  induction xs generalizing k acc with
  | nil => simp [packFilterListAuxK, packListAuxK]
  | cons x xs ih =>
    unfold packFilterListAuxK; dsimp only
    cases hp : p x with
    | false =>
      have hf : (x :: xs).filter p = xs.filter p := List.filter_cons_of_neg (by rw [hp]; decide)
      rw [hf]; exact ih k acc
    | true =>
      have hf : (x :: xs).filter p = x :: xs.filter p := List.filter_cons_of_pos hp
      rw [hf]
      cases hfx : f x with
      | none => simp [packListAuxK, hfx]
      | some v =>
        change packFilterListAuxK shBits p f xs (Nat.succ k) (Nat.lor acc (Nat.shiftLeft v (Nat.shiftLeft k shBits))) = _
        rw [ih]
        unfold packListAuxK; dsimp only; rw [hfx]; dsimp only
        rw [show (k.succ + (List.filter p xs).length) = k + (x :: List.filter p xs).length by rw [List.length_cons, Nat.succ_add, Nat.add_succ]]

private theorem packNodeDisAuxK_spec (dis : List Nat) :
    ∀ (sh acc res : Nat), acc < 2 ^ sh → packNodeDisAuxK dis sh acc = some res →
      (∀ d ∈ dis, d < 128) ∧ res < 2 ^ (sh + 7 * dis.length) ∧
      (∀ b, b < sh → res.testBit b = acc.testBit b) ∧
      (∀ (j : Nat) (hj : j < dis.length), ∀ r, r < 7 → res.testBit (sh + 7 * j + r) = dis[j].testBit r) := by
  induction dis with
  | nil => intro sh acc res hacc h; have hr : res = acc := (Option.some.inj h).symm; subst hr; exact ⟨fun _ hm => (nomatch hm), by simpa using hacc, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons d ds ih =>
    intro sh acc res hacc h; unfold packNodeDisAuxK at h; dsimp only at h
    obtain ⟨hble, hr⟩ := ble_some_peel h; have hd : d < 128 := by have := Nat.ble_eq.mp hble; omega
    have hacc' : Nat.lor acc (Nat.shiftLeft d sh) < 2 ^ (Nat.add sh 7) := by
      apply lt_two_pow_of_tb_false; intro b hb; rw [nat_add_def] at hb
      rw [nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, tb_lt_pow hacc (by omega), tb_lt_pow (w := 7) hd (by omega), Bool.and_false, Bool.or_false]
    obtain ⟨hds, hlt, hlo, hget⟩ := ih (Nat.add sh 7) _ res hacc' hr
    refine ⟨fun x hx => by cases hx with | head => exact hd | tail _ hm => exact hds x hm,
            by rw [nat_add_def] at hlt; simp only [List.length_cons]; rwa [show sh + 7 * (ds.length + 1) = sh + 7 + 7 * ds.length by omega],
            fun b hb => by
              rw [hlo b (by rw [nat_add_def]; omega), nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft]
              have hf : decide (sh ≤ b) = false := by simp; omega
              rw [hf, Bool.false_and, Bool.or_false],
            fun j hj r hr_lt => ?_⟩
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, hlo (sh + r) (by rw [nat_add_def]; omega), nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hd' : decide (sh ≤ sh + r) = true := by simp
      have hsub : sh + r - sh = r := by omega
      rw [tb_lt_pow hacc (by omega), hd', hsub, Bool.true_and, Bool.false_or]; rfl
    | succ j' =>
      have := hget j' (by simp [List.length_cons] at hj; omega) r hr_lt; rw [nat_add_def] at this
      rwa [show sh + 7 + 7 * j' + r = sh + 7 * (j' + 1) + r by omega] at this

/-- Check the count and every dart index of a packed vertex entry against its explicit list. -/
public def NodeDartsMatch (entry : Nat) (dis : List Nat) : Prop :=
  dis.length ≤ 12 ∧ (∀ d ∈ dis, d < 128) ∧ Nat.land entry 15 = dis.length ∧
  ∀ (j : Nat) (hj : j < dis.length), Nat.land (Nat.shiftRight entry (4 + 7 * j)) 127 = dis[j]

public theorem packNodeDartsK_spec {dis : List Nat} {entry : Nat} (h : packNodeDartsK dis = some entry) :
    entry < 2 ^ 128 ∧ NodeDartsMatch entry dis := by
  unfold packNodeDartsK at h; obtain ⟨hble, hr⟩ := ble_some_peel h; rw [listLenK_eq] at hble hr
  have hlen : dis.length ≤ 12 := Nat.ble_eq.mp hble
  obtain ⟨hds, hlt, hlo, hget⟩ := packNodeDisAuxK_spec dis 4 dis.length entry (by omega) hr
  exact ⟨Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)), hlen, hds,
    match_nat_of_tb_zero (width := 4) (by decide) (by omega) (fun k hk => hlo k hk),
    fun j hj => match_nat_of_tb_at (o := 4 + 7 * j) (width := 7) (by decide) (hds dis[j] (List.getElem_mem hj)) (fun r hr => hget j hj r hr)⟩

private theorem collectNodeDartsK_eq_dis (v baseAz baseRh : Nat) (rds : List RawDart) :
    collectNodeDartsK v baseAz baseRh rds = ((collectNodeDisK v rds).map (Nat.add baseAz), (collectNodeDisK v rds).map (Nat.add baseRh)) := by
  induction rds with | nil => rfl | cons rd rds ih => unfold collectNodeDartsK collectNodeDisK at ih ⊢; dsimp only at ih ⊢; rw [ih]; cases Nat.beq rd.d.1 v <;> rfl

/-- Relate packed face lengths and dart offsets to the indexed face records and LP offsets. -/
public def FaceInfosMatch (faceP fi0 baseSol baseTau baseAz baseRh : Nat) (fis : List DenseFaceInfo) : Prop :=
  ∀ (j : Nat) (hj : j < fis.length),
    let fi := fis[j]; let fw := Nat.shiftRight faceP (Nat.shiftLeft (fi0 + j) 4)
    let fl := Nat.land fw 127; let di := Nat.land (Nat.shiftRight fw 7) 127
    fl = fi.flen ∧ fi.solId = Nat.add baseSol (fi0 + j) ∧ fi.tauId = Nat.add baseTau (fi0 + j) ∧
    (fl = 3 → fi.azimIds = [Nat.add baseAz di, Nat.add (Nat.add baseAz di) 1, Nat.add (Nat.add baseAz di) 2] ∧
              fi.rhazimIds = [Nat.add baseRh di, Nat.add (Nat.add baseRh di) 1, Nat.add (Nat.add baseRh di) 2]) ∧
    (fl = 4 → fi.rhazimIds = [Nat.add baseRh di, Nat.add (Nat.add baseRh di) 1, Nat.add (Nat.add baseRh di) 2, Nat.add (Nat.add baseRh di) 3]) ∧
    (fl = 5 → fi.rhazimIds = [Nat.add baseRh di, Nat.add (Nat.add baseRh di) 1, Nat.add (Nat.add baseRh di) 2, Nat.add (Nat.add baseRh di) 3, Nat.add (Nat.add baseRh di) 4]) ∧
    (fl = 6 → fi.rhazimIds = [Nat.add baseRh di, Nat.add (Nat.add baseRh di) 1, Nat.add (Nat.add baseRh di) 2, Nat.add (Nat.add baseRh di) 3, Nat.add (Nat.add baseRh di) 4, Nat.add (Nat.add baseRh di) 5])

private theorem buildFaceInfosAuxK_len (oldMask baseSol baseTau baseAz baseRh : Nat) (fs : List (List Nat)) (fi di : Nat) :
    (buildFaceInfosAuxK oldMask baseSol baseTau baseAz baseRh fs fi di).length = fs.length := by
  induction fs generalizing fi di with | nil => rfl | cons f fs ih =>
    change (_ :: buildFaceInfosAuxK oldMask baseSol baseTau baseAz baseRh fs (Nat.succ fi) (Nat.add di (listLenK f))).length = _
    rw [List.length_cons, List.length_cons, ih]

private theorem packFaceListAuxK_sound (oldMask baseSol baseTau baseAz baseRh : Nat) (fs : List (List Nat)) :
    ∀ (fi di acc res : Nat), acc < 2 ^ (fi * 16) → packFaceListAuxK fs fi di acc = some res →
      (∀ b, b < fi * 16 → res.testBit b = acc.testBit b) ∧
      FaceInfosMatch res fi baseSol baseTau baseAz baseRh (buildFaceInfosAuxK oldMask baseSol baseTau baseAz baseRh fs fi di) := by
  induction fs with
  | nil => intro _ _ acc res _ h; rw [← Option.some.inj h]; exact ⟨fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons f fs ih =>
    intro fi di acc res hacc h; unfold packFaceListAuxK at h; dsimp only at h; rw [listLenK_eq] at h
    obtain ⟨w, hf, hr⟩ := opt_some_peel h; unfold packFaceEntryK at hf
    obtain ⟨_, hf1⟩ := ble_some_peel hf; obtain ⟨hb2, hf2⟩ := ble_some_peel hf1; obtain ⟨hb3, hf3⟩ := ble_some_peel hf2
    have hfl2 : f.length ≤ 127 := Nat.ble_eq.mp hb2; have hdi : di ≤ 127 := Nat.ble_eq.mp hb3
    have hw : w = Nat.lor f.length (Nat.shiftLeft di 7) := (Option.some.inj hf3).symm
    have hw_lt : w < 2 ^ 16 := by
      apply lt_two_pow_of_tb_false; intro k hk; rw [hw, nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft,
        tb_lt_pow (w := 7) (by omega) (by omega), tb_lt_pow (w := 7) (by omega) (by omega), Bool.and_false, Bool.or_false]
    have hsh : Nat.shiftLeft fi 4 = fi * 16 := by rw [nat_shl_def, Nat.shiftLeft_eq]
    have hacc' : Nat.lor acc (Nat.shiftLeft w (Nat.shiftLeft fi 4)) < 2 ^ (Nat.succ fi * 16) := by
      apply lt_two_pow_of_tb_false; intro b hb; rw [nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hsh]; rw [Nat.succ_mul] at hb
      rw [tb_lt_pow hacc (by omega), tb_lt_pow hw_lt (by omega), Bool.and_false, Bool.or_false]
    obtain ⟨hlo, hrest⟩ := ih (Nat.succ fi) (Nat.add di f.length) _ res hacc' hr
    refine ⟨fun b hb => by rw [hlo b (by rw [Nat.succ_mul]; omega), nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hsh]; simp [show decide (fi * 16 ≤ b) = false by simp; omega], fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [buildFaceInfosAuxK, List.getElem_cons_zero, Nat.add_zero, listLenK_eq]
      have hfl_eq : Nat.land (Nat.shiftRight res (Nat.shiftLeft fi 4)) 127 = f.length := by
        apply match_nat_of_tb_zero (width := 7) (by decide) (by omega); intro r hr_lt
        rw [nat_shr_def, Nat.testBit_shiftRight, hsh, hlo (fi * 16 + r) (by rw [Nat.succ_mul]; omega), nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hsh, hw]
        have hd0 : decide (fi * 16 ≤ fi * 16 + r) = true := by simp
        have hsub0 : fi * 16 + r - fi * 16 = r := by omega
        have hd7 : decide (7 ≤ r) = false := by simp; omega
        rw [tb_lt_pow hacc (by omega), hd0, hsub0, Bool.true_and, Bool.false_or, nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hd7, Bool.false_and, Bool.or_false]
      have hdi_eq : Nat.land (Nat.shiftRight (Nat.shiftRight res (Nat.shiftLeft fi 4)) 7) 127 = di := by
        apply match_nat_of_tb_zero (width := 7) (by decide) (by omega); intro r hr_lt
        rw [nat_shr_def, Nat.testBit_shiftRight, nat_shr_def, Nat.testBit_shiftRight, hsh, hlo (fi * 16 + (7 + r)) (by rw [Nat.succ_mul]; omega), nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hsh, hw]
        have hd0 : decide (fi * 16 ≤ fi * 16 + (7 + r)) = true := by simp
        have hsub0 : fi * 16 + (7 + r) - fi * 16 = 7 + r := by omega
        have hd7 : decide (7 ≤ 7 + r) = true := by simp
        have hsub7 : 7 + r - 7 = r := by omega
        rw [tb_lt_pow hacc (by omega), hd0, hsub0, Bool.true_and, Bool.false_or, nat_lor_def, nat_shl_def, Nat.testBit_or, Nat.testBit_shiftLeft, hd7, hsub7, Bool.true_and, tb_lt_pow (w := 7) (by omega) (by omega), Bool.false_or]
      rw [hfl_eq, hdi_eq]
      refine ⟨rfl, trivial, trivial, fun h3 => by rw [h3]; exact ⟨rfl, rfl⟩, fun h4 => by rw [h4]; rfl, fun h5 => by rw [h5]; rfl, fun h6 => by rw [h6]; rfl⟩
    | succ j' =>
      have hj' : j' < (buildFaceInfosAuxK oldMask baseSol baseTau baseAz baseRh fs (Nat.succ fi) (Nat.add di f.length)).length := by
        rw [buildFaceInfosAuxK_len] at hj ⊢; rw [List.length_cons] at hj; omega
      have hres := hrest j' hj'
      have heq : fi + (j' + 1) = Nat.succ fi + j' := by omega
      simpa only [buildFaceInfosAuxK, List.getElem_cons_succ, listLenK_eq, heq] using hres

/-- Relate the packed triangle-dart flags, edge classes and variable indices to the explicit
entry. -/
public def D3Match (w : Nat) (x : DenseD3Info) : Prop :=
  Nat.beq (Nat.land w 1) 0 = !x.isOld ∧ Nat.beq (Nat.land (Nat.shiftRight w 1) 1) 0 = !x.isQuad23Diag ∧ Nat.land (Nat.shiftRight w 2) 3 = x.e4Cls ∧ Nat.land (Nat.shiftRight w 4) 3 = x.e5Cls ∧ Nat.land (Nat.shiftRight w 6) 3 = x.e6Cls ∧ Nat.land (Nat.shiftRight w 8) 31 = x.fi ∧ Nat.land (Nat.shiftRight w 13) 31 = x.v1 ∧ Nat.land (Nat.shiftRight w 18) 31 = x.v2 ∧ Nat.land (Nat.shiftRight w 23) 31 = x.v3 ∧ Nat.land (Nat.shiftRight w 28) 63 = x.e4i ∧ Nat.land (Nat.shiftRight w 34) 63 = x.e5i ∧ Nat.land (Nat.shiftRight w 40) 63 = x.e6i ∧ Nat.land (Nat.shiftRight w 46) 511 = x.y1Id ∧ Nat.land (Nat.shiftRight w 55) 511 = x.y2Id ∧ Nat.land (Nat.shiftRight w 64) 511 = x.y3Id ∧ Nat.land (Nat.shiftRight w 73) 511 = x.y4Id ∧ Nat.land (Nat.shiftRight w 82) 511 = x.y5Id ∧ Nat.land (Nat.shiftRight w 91) 511 = x.y6Id ∧ Nat.land (Nat.shiftRight w 100) 511 = x.az1Id ∧ Nat.land (Nat.shiftRight w 109) 511 = x.az2Id ∧ Nat.land (Nat.shiftRight w 118) 511 = x.az3Id ∧ Nat.land (Nat.shiftRight w 127) 511 = x.rh1Id ∧ Nat.land (Nat.shiftRight w 136) 511 = x.solId ∧ Nat.land (Nat.shiftRight w 145) 511 = x.tauId ∧ Nat.land (Nat.shiftRight w 154) 511 = x.oppNextY2Id ∧ Nat.land (Nat.shiftRight w 163) 511 = x.oppNextY6Id ∧ Nat.land (Nat.shiftRight w 172) 511 = x.oppNextAzId

public theorem packD3Entry_spec {x : DenseD3Info} {v : Nat} (h : packD3Entry x = some v) :
    v < 2 ^ 256 ∧ ∀ w, (∀ r, r < 256 → w.testBit r = v.testBit r) → D3Match w x := by
  unfold packD3Entry at h
  obtain ⟨hb2, h0⟩ := ble_some_peel h; clear h; have h := h0; clear h0
  have hlt2 : (Nat.lor x.e6Cls (Nat.lor x.e5Cls (x.e4Cls))) < 2 ^ 2 := by have := Nat.ble_eq.mp hb2; omega
  have h_e6Cls := lor_lt_left hlt2; have hr2_0 := lor_lt_right hlt2
  have h_e5Cls := lor_lt_left hr2_0; have hr2_1 := lor_lt_right hr2_0
  have h_e4Cls := hr2_1
  obtain ⟨hb5, h1⟩ := ble_some_peel h; clear h; have h := h1; clear h1
  have hlt5 : (Nat.lor x.v3 (Nat.lor x.v2 (Nat.lor x.v1 (x.fi)))) < 2 ^ 5 := by have := Nat.ble_eq.mp hb5; omega
  have h_v3 := lor_lt_left hlt5; have hr5_0 := lor_lt_right hlt5
  have h_v2 := lor_lt_left hr5_0; have hr5_1 := lor_lt_right hr5_0
  have h_v1 := lor_lt_left hr5_1; have hr5_2 := lor_lt_right hr5_1
  have h_fi := hr5_2
  obtain ⟨hb6, h2⟩ := ble_some_peel h; clear h; have h := h2; clear h2
  have hlt6 : (Nat.lor x.e6i (Nat.lor x.e5i (x.e4i))) < 2 ^ 6 := by have := Nat.ble_eq.mp hb6; omega
  have h_e6i := lor_lt_left hlt6; have hr6_0 := lor_lt_right hlt6
  have h_e5i := lor_lt_left hr6_0; have hr6_1 := lor_lt_right hr6_0
  have h_e4i := hr6_1
  obtain ⟨hb9, h3⟩ := ble_some_peel h
  have hlt9 : (Nat.lor x.oppNextAzId (Nat.lor x.oppNextY6Id (Nat.lor x.oppNextY2Id (Nat.lor x.tauId (Nat.lor x.solId (Nat.lor x.rh1Id (Nat.lor x.az3Id (Nat.lor x.az2Id (Nat.lor x.az1Id (Nat.lor x.y6Id (Nat.lor x.y5Id (Nat.lor x.y4Id (Nat.lor x.y3Id (Nat.lor x.y2Id (x.y1Id))))))))))))))) < 2 ^ 9 := by have := Nat.ble_eq.mp hb9; omega
  have h_oppNextAzId := lor_lt_left hlt9; have hr9_0 := lor_lt_right hlt9
  have h_oppNextY6Id := lor_lt_left hr9_0; have hr9_1 := lor_lt_right hr9_0
  have h_oppNextY2Id := lor_lt_left hr9_1; have hr9_2 := lor_lt_right hr9_1
  have h_tauId := lor_lt_left hr9_2; have hr9_3 := lor_lt_right hr9_2
  have h_solId := lor_lt_left hr9_3; have hr9_4 := lor_lt_right hr9_3
  have h_rh1Id := lor_lt_left hr9_4; have hr9_5 := lor_lt_right hr9_4
  have h_az3Id := lor_lt_left hr9_5; have hr9_6 := lor_lt_right hr9_5
  have h_az2Id := lor_lt_left hr9_6; have hr9_7 := lor_lt_right hr9_6
  have h_az1Id := lor_lt_left hr9_7; have hr9_8 := lor_lt_right hr9_7
  have h_y6Id := lor_lt_left hr9_8; have hr9_9 := lor_lt_right hr9_8
  have h_y5Id := lor_lt_left hr9_9; have hr9_10 := lor_lt_right hr9_9
  have h_y4Id := lor_lt_left hr9_10; have hr9_11 := lor_lt_right hr9_10
  have h_y3Id := lor_lt_left hr9_11; have hr9_12 := lor_lt_right hr9_11
  have h_y2Id := lor_lt_left hr9_12; have hr9_13 := lor_lt_right hr9_12
  have h_y1Id := hr9_13
  have hv : v = packSegs [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 1, (Bool.casesOn x.isQuad23Diag 0 1)), (2, 2, x.e4Cls), (4, 2, x.e5Cls), (6, 2, x.e6Cls), (8, 5, x.fi), (13, 5, x.v1), (18, 5, x.v2), (23, 5, x.v3), (28, 6, x.e4i), (34, 6, x.e5i), (40, 6, x.e6i), (46, 9, x.y1Id), (55, 9, x.y2Id), (64, 9, x.y3Id), (73, 9, x.y4Id), (82, 9, x.y5Id), (91, 9, x.y6Id), (100, 9, x.az1Id), (109, 9, x.az2Id), (118, 9, x.az3Id), (127, 9, x.rh1Id), (136, 9, x.solId), (145, 9, x.tauId), (154, 9, x.oppNextY2Id), (163, 9, x.oppNextY6Id), (172, 9, x.oppNextAzId)] := by
    have hs := (Option.some.inj h3).symm
    simpa only [packSegs, nat_shl_def, Nat.shiftLeft_zero, nat_lor_def, Nat.or_zero] using hs
  have hok : SegsOk 0 256 [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 1, (Bool.casesOn x.isQuad23Diag 0 1)), (2, 2, x.e4Cls), (4, 2, x.e5Cls), (6, 2, x.e6Cls), (8, 5, x.fi), (13, 5, x.v1), (18, 5, x.v2), (23, 5, x.v3), (28, 6, x.e4i), (34, 6, x.e5i), (40, 6, x.e6i), (46, 9, x.y1Id), (55, 9, x.y2Id), (64, 9, x.y3Id), (73, 9, x.y4Id), (82, 9, x.y5Id), (91, 9, x.y6Id), (100, 9, x.az1Id), (109, 9, x.az2Id), (118, 9, x.az3Id), (127, 9, x.rh1Id), (136, 9, x.solId), (145, 9, x.tauId), (154, 9, x.oppNextY2Id), (163, 9, x.oppNextY6Id), (172, 9, x.oppNextAzId)] := (by exact .cons (by omega) (by omega) (by cases x.isOld <;> decide) (by exact .cons (by omega) (by omega) (by cases x.isQuad23Diag <;> decide) (by exact .cons (by omega) (by omega) (h_e4Cls) (by exact .cons (by omega) (by omega) (h_e5Cls) (by exact .cons (by omega) (by omega) (h_e6Cls) (by exact .cons (by omega) (by omega) (h_fi) (by exact .cons (by omega) (by omega) (h_v1) (by exact .cons (by omega) (by omega) (h_v2) (by exact .cons (by omega) (by omega) (h_v3) (by exact .cons (by omega) (by omega) (h_e4i) (by exact .cons (by omega) (by omega) (h_e5i) (by exact .cons (by omega) (by omega) (h_e6i) (by exact .cons (by omega) (by omega) (h_y1Id) (by exact .cons (by omega) (by omega) (h_y2Id) (by exact .cons (by omega) (by omega) (h_y3Id) (by exact .cons (by omega) (by omega) (h_y4Id) (by exact .cons (by omega) (by omega) (h_y5Id) (by exact .cons (by omega) (by omega) (h_y6Id) (by exact .cons (by omega) (by omega) (h_az1Id) (by exact .cons (by omega) (by omega) (h_az2Id) (by exact .cons (by omega) (by omega) (h_az3Id) (by exact .cons (by omega) (by omega) (h_rh1Id) (by exact .cons (by omega) (by omega) (h_solId) (by exact .cons (by omega) (by omega) (h_tauId) (by exact .cons (by omega) (by omega) (h_oppNextY2Id) (by exact .cons (by omega) (by omega) (h_oppNextY6Id) (by exact .cons (by omega) (by omega) (h_oppNextAzId) (.nil (by omega)))))))))))))))))))))))))))))
  refine ⟨by rw [hv]; exact packSegs_lt hok, fun w hwtb => ?_⟩
  have hg := packSegs_get_of_tb hok (fun r hr => by rw [hwtb r hr, hv])
  exact ⟨match_bool_of_tb_zero (by have h0 := hg 0 1 (Bool.casesOn x.isOld 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isOld <;> rw [hx] at h0 <;> exact h0),
    match_bool_of_tb_at (o := 1) (by have h0 := hg 1 1 (Bool.casesOn x.isQuad23Diag 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isQuad23Diag <;> rw [hx] at h0 <;> exact h0),
    match_nat_of_tb_at (o := 2) (width := 2) (m := 3) (by decide) h_e4Cls (hg 2 2 x.e4Cls (by simp)),
    match_nat_of_tb_at (o := 4) (width := 2) (m := 3) (by decide) h_e5Cls (hg 4 2 x.e5Cls (by simp)),
    match_nat_of_tb_at (o := 6) (width := 2) (m := 3) (by decide) h_e6Cls (hg 6 2 x.e6Cls (by simp)),
    match_nat_of_tb_at (o := 8) (width := 5) (m := 31) (by decide) h_fi (hg 8 5 x.fi (by simp)),
    match_nat_of_tb_at (o := 13) (width := 5) (m := 31) (by decide) h_v1 (hg 13 5 x.v1 (by simp)),
    match_nat_of_tb_at (o := 18) (width := 5) (m := 31) (by decide) h_v2 (hg 18 5 x.v2 (by simp)),
    match_nat_of_tb_at (o := 23) (width := 5) (m := 31) (by decide) h_v3 (hg 23 5 x.v3 (by simp)),
    match_nat_of_tb_at (o := 28) (width := 6) (m := 63) (by decide) h_e4i (hg 28 6 x.e4i (by simp)),
    match_nat_of_tb_at (o := 34) (width := 6) (m := 63) (by decide) h_e5i (hg 34 6 x.e5i (by simp)),
    match_nat_of_tb_at (o := 40) (width := 6) (m := 63) (by decide) h_e6i (hg 40 6 x.e6i (by simp)),
    match_nat_of_tb_at (o := 46) (width := 9) (m := 511) (by decide) h_y1Id (hg 46 9 x.y1Id (by simp)),
    match_nat_of_tb_at (o := 55) (width := 9) (m := 511) (by decide) h_y2Id (hg 55 9 x.y2Id (by simp)),
    match_nat_of_tb_at (o := 64) (width := 9) (m := 511) (by decide) h_y3Id (hg 64 9 x.y3Id (by simp)),
    match_nat_of_tb_at (o := 73) (width := 9) (m := 511) (by decide) h_y4Id (hg 73 9 x.y4Id (by simp)),
    match_nat_of_tb_at (o := 82) (width := 9) (m := 511) (by decide) h_y5Id (hg 82 9 x.y5Id (by simp)),
    match_nat_of_tb_at (o := 91) (width := 9) (m := 511) (by decide) h_y6Id (hg 91 9 x.y6Id (by simp)),
    match_nat_of_tb_at (o := 100) (width := 9) (m := 511) (by decide) h_az1Id (hg 100 9 x.az1Id (by simp)),
    match_nat_of_tb_at (o := 109) (width := 9) (m := 511) (by decide) h_az2Id (hg 109 9 x.az2Id (by simp)),
    match_nat_of_tb_at (o := 118) (width := 9) (m := 511) (by decide) h_az3Id (hg 118 9 x.az3Id (by simp)),
    match_nat_of_tb_at (o := 127) (width := 9) (m := 511) (by decide) h_rh1Id (hg 127 9 x.rh1Id (by simp)),
    match_nat_of_tb_at (o := 136) (width := 9) (m := 511) (by decide) h_solId (hg 136 9 x.solId (by simp)),
    match_nat_of_tb_at (o := 145) (width := 9) (m := 511) (by decide) h_tauId (hg 145 9 x.tauId (by simp)),
    match_nat_of_tb_at (o := 154) (width := 9) (m := 511) (by decide) h_oppNextY2Id (hg 154 9 x.oppNextY2Id (by simp)),
    match_nat_of_tb_at (o := 163) (width := 9) (m := 511) (by decide) h_oppNextY6Id (hg 163 9 x.oppNextY6Id (by simp)),
    match_nat_of_tb_at (o := 172) (width := 9) (m := 511) (by decide) h_oppNextAzId (hg 172 9 x.oppNextAzId (by simp))⟩

/-- Relate the packed quadrilateral-dart flags and indices to the explicit entry. -/
public def D4Match (w : Nat) (x : DenseD4Info) : Prop :=
  Nat.beq (Nat.land w 1) 0 = !x.isOld ∧ Nat.beq (Nat.land (Nat.shiftRight w 1) 1) 0 = !x.diagGe3 ∧ Nat.beq (Nat.land (Nat.shiftRight w 2) 1) 0 = !x.diagGeS8 ∧ Nat.beq (Nat.land (Nat.shiftRight w 3) 1) 0 = !x.isQuad4 ∧ Nat.beq (Nat.land (Nat.shiftRight w 4) 1) 0 = !x.isPent1 ∧ Nat.land (Nat.shiftRight w 5) 3 = x.e5Cls ∧ Nat.land (Nat.shiftRight w 7) 3 = x.e6Cls ∧ Nat.land (Nat.shiftRight w 9) 511 = x.y1Id ∧ Nat.land (Nat.shiftRight w 18) 511 = x.y2Id ∧ Nat.land (Nat.shiftRight w 27) 511 = x.y3Id ∧ Nat.land (Nat.shiftRight w 36) 511 = x.y5Id ∧ Nat.land (Nat.shiftRight w 45) 511 = x.y6Id ∧ Nat.land (Nat.shiftRight w 54) 511 = x.y5PrevId ∧ Nat.land (Nat.shiftRight w 63) 511 = x.y6PrevId ∧ Nat.land (Nat.shiftRight w 72) 511 = x.y5NextId ∧ Nat.land (Nat.shiftRight w 81) 511 = x.y6NextId ∧ Nat.land (Nat.shiftRight w 90) 511 = x.azId ∧ Nat.land (Nat.shiftRight w 99) 511 = x.tauId

public theorem packD4Entry_spec {x : DenseD4Info} {v : Nat} (h : packD4Entry x = some v) :
    v < 2 ^ 128 ∧ ∀ w, (∀ r, r < 128 → w.testBit r = v.testBit r) → D4Match w x := by
  unfold packD4Entry at h
  obtain ⟨hb2, h0⟩ := ble_some_peel h; clear h; have h := h0; clear h0
  have hlt2 : (Nat.lor x.e6Cls (x.e5Cls)) < 2 ^ 2 := by have := Nat.ble_eq.mp hb2; omega
  have h_e6Cls := lor_lt_left hlt2; have hr2_0 := lor_lt_right hlt2
  have h_e5Cls := hr2_0
  obtain ⟨hb9, h1⟩ := ble_some_peel h
  have hlt9 : (Nat.lor x.tauId (Nat.lor x.azId (Nat.lor x.y6NextId (Nat.lor x.y5NextId (Nat.lor x.y6PrevId (Nat.lor x.y5PrevId (Nat.lor x.y6Id (Nat.lor x.y5Id (Nat.lor x.y3Id (Nat.lor x.y2Id (x.y1Id))))))))))) < 2 ^ 9 := by have := Nat.ble_eq.mp hb9; omega
  have h_tauId := lor_lt_left hlt9; have hr9_0 := lor_lt_right hlt9
  have h_azId := lor_lt_left hr9_0; have hr9_1 := lor_lt_right hr9_0
  have h_y6NextId := lor_lt_left hr9_1; have hr9_2 := lor_lt_right hr9_1
  have h_y5NextId := lor_lt_left hr9_2; have hr9_3 := lor_lt_right hr9_2
  have h_y6PrevId := lor_lt_left hr9_3; have hr9_4 := lor_lt_right hr9_3
  have h_y5PrevId := lor_lt_left hr9_4; have hr9_5 := lor_lt_right hr9_4
  have h_y6Id := lor_lt_left hr9_5; have hr9_6 := lor_lt_right hr9_5
  have h_y5Id := lor_lt_left hr9_6; have hr9_7 := lor_lt_right hr9_6
  have h_y3Id := lor_lt_left hr9_7; have hr9_8 := lor_lt_right hr9_7
  have h_y2Id := lor_lt_left hr9_8; have hr9_9 := lor_lt_right hr9_8
  have h_y1Id := hr9_9
  have hv : v = packSegs [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 1, (Bool.casesOn x.diagGe3 0 1)), (2, 1, (Bool.casesOn x.diagGeS8 0 1)), (3, 1, (Bool.casesOn x.isQuad4 0 1)), (4, 1, (Bool.casesOn x.isPent1 0 1)), (5, 2, x.e5Cls), (7, 2, x.e6Cls), (9, 9, x.y1Id), (18, 9, x.y2Id), (27, 9, x.y3Id), (36, 9, x.y5Id), (45, 9, x.y6Id), (54, 9, x.y5PrevId), (63, 9, x.y6PrevId), (72, 9, x.y5NextId), (81, 9, x.y6NextId), (90, 9, x.azId), (99, 9, x.tauId)] := by
    have hs := (Option.some.inj h1).symm
    simpa only [packSegs, nat_shl_def, Nat.shiftLeft_zero, nat_lor_def, Nat.or_zero] using hs
  have hok : SegsOk 0 128 [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 1, (Bool.casesOn x.diagGe3 0 1)), (2, 1, (Bool.casesOn x.diagGeS8 0 1)), (3, 1, (Bool.casesOn x.isQuad4 0 1)), (4, 1, (Bool.casesOn x.isPent1 0 1)), (5, 2, x.e5Cls), (7, 2, x.e6Cls), (9, 9, x.y1Id), (18, 9, x.y2Id), (27, 9, x.y3Id), (36, 9, x.y5Id), (45, 9, x.y6Id), (54, 9, x.y5PrevId), (63, 9, x.y6PrevId), (72, 9, x.y5NextId), (81, 9, x.y6NextId), (90, 9, x.azId), (99, 9, x.tauId)] := (by exact .cons (by omega) (by omega) (by cases x.isOld <;> decide) (by exact .cons (by omega) (by omega) (by cases x.diagGe3 <;> decide) (by exact .cons (by omega) (by omega) (by cases x.diagGeS8 <;> decide) (by exact .cons (by omega) (by omega) (by cases x.isQuad4 <;> decide) (by exact .cons (by omega) (by omega) (by cases x.isPent1 <;> decide) (by exact .cons (by omega) (by omega) (h_e5Cls) (by exact .cons (by omega) (by omega) (h_e6Cls) (by exact .cons (by omega) (by omega) (h_y1Id) (by exact .cons (by omega) (by omega) (h_y2Id) (by exact .cons (by omega) (by omega) (h_y3Id) (by exact .cons (by omega) (by omega) (h_y5Id) (by exact .cons (by omega) (by omega) (h_y6Id) (by exact .cons (by omega) (by omega) (h_y5PrevId) (by exact .cons (by omega) (by omega) (h_y6PrevId) (by exact .cons (by omega) (by omega) (h_y5NextId) (by exact .cons (by omega) (by omega) (h_y6NextId) (by exact .cons (by omega) (by omega) (h_azId) (by exact .cons (by omega) (by omega) (h_tauId) (.nil (by omega))))))))))))))))))))
  refine ⟨by rw [hv]; exact packSegs_lt hok, fun w hwtb => ?_⟩
  have hg := packSegs_get_of_tb hok (fun r hr => by rw [hwtb r hr, hv])
  exact ⟨match_bool_of_tb_zero (by have h0 := hg 0 1 (Bool.casesOn x.isOld 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isOld <;> rw [hx] at h0 <;> exact h0),
    match_bool_of_tb_at (o := 1) (by have h0 := hg 1 1 (Bool.casesOn x.diagGe3 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.diagGe3 <;> rw [hx] at h0 <;> exact h0),
    match_bool_of_tb_at (o := 2) (by have h0 := hg 2 1 (Bool.casesOn x.diagGeS8 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.diagGeS8 <;> rw [hx] at h0 <;> exact h0),
    match_bool_of_tb_at (o := 3) (by have h0 := hg 3 1 (Bool.casesOn x.isQuad4 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isQuad4 <;> rw [hx] at h0 <;> exact h0),
    match_bool_of_tb_at (o := 4) (by have h0 := hg 4 1 (Bool.casesOn x.isPent1 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isPent1 <;> rw [hx] at h0 <;> exact h0),
    match_nat_of_tb_at (o := 5) (width := 2) (m := 3) (by decide) h_e5Cls (hg 5 2 x.e5Cls (by simp)),
    match_nat_of_tb_at (o := 7) (width := 2) (m := 3) (by decide) h_e6Cls (hg 7 2 x.e6Cls (by simp)),
    match_nat_of_tb_at (o := 9) (width := 9) (m := 511) (by decide) h_y1Id (hg 9 9 x.y1Id (by simp)),
    match_nat_of_tb_at (o := 18) (width := 9) (m := 511) (by decide) h_y2Id (hg 18 9 x.y2Id (by simp)),
    match_nat_of_tb_at (o := 27) (width := 9) (m := 511) (by decide) h_y3Id (hg 27 9 x.y3Id (by simp)),
    match_nat_of_tb_at (o := 36) (width := 9) (m := 511) (by decide) h_y5Id (hg 36 9 x.y5Id (by simp)),
    match_nat_of_tb_at (o := 45) (width := 9) (m := 511) (by decide) h_y6Id (hg 45 9 x.y6Id (by simp)),
    match_nat_of_tb_at (o := 54) (width := 9) (m := 511) (by decide) h_y5PrevId (hg 54 9 x.y5PrevId (by simp)),
    match_nat_of_tb_at (o := 63) (width := 9) (m := 511) (by decide) h_y6PrevId (hg 63 9 x.y6PrevId (by simp)),
    match_nat_of_tb_at (o := 72) (width := 9) (m := 511) (by decide) h_y5NextId (hg 72 9 x.y5NextId (by simp)),
    match_nat_of_tb_at (o := 81) (width := 9) (m := 511) (by decide) h_y6NextId (hg 81 9 x.y6NextId (by simp)),
    match_nat_of_tb_at (o := 90) (width := 9) (m := 511) (by decide) h_azId (hg 90 9 x.azId (by simp)),
    match_nat_of_tb_at (o := 99) (width := 9) (m := 511) (by decide) h_tauId (hg 99 9 x.tauId (by simp))⟩

/-- Relate the common packed dart flags, edge classes and indices to the explicit entry. -/
public def DartMatch (w : Nat) (x : DenseDartInfo) : Prop :=
  Nat.beq (Nat.land w 1) 0 = !x.isOld ∧ Nat.beq (Nat.land (Nat.shiftRight w 1) 1) 0 = !x.diagGeS8 ∧ Nat.land (Nat.shiftRight w 2) 3 = x.e5Cls ∧ Nat.land (Nat.shiftRight w 4) 3 = x.e6Cls ∧ Nat.land (Nat.shiftRight w 6) 31 = x.v1 ∧ Nat.land (Nat.shiftRight w 11) 127 = x.flen ∧ Nat.land (Nat.shiftRight w 18) 511 = x.y1Id ∧ Nat.land (Nat.shiftRight w 27) 511 = x.y2Id ∧ Nat.land (Nat.shiftRight w 36) 511 = x.y3Id ∧ Nat.land (Nat.shiftRight w 45) 511 = x.y5Id ∧ Nat.land (Nat.shiftRight w 54) 511 = x.y6Id ∧ Nat.land (Nat.shiftRight w 63) 511 = x.azId ∧ Nat.land (Nat.shiftRight w 72) 511 = x.rhId

public theorem packDartEntry_spec {x : DenseDartInfo} {v : Nat} (h : packDartEntry x = some v) :
    v < 2 ^ 128 ∧ ∀ w, (∀ r, r < 128 → w.testBit r = v.testBit r) → DartMatch w x := by
  unfold packDartEntry at h
  obtain ⟨hb2, h0⟩ := ble_some_peel h; clear h; have h := h0; clear h0
  have hlt2 : (Nat.lor x.e6Cls (x.e5Cls)) < 2 ^ 2 := by have := Nat.ble_eq.mp hb2; omega
  have h_e6Cls := lor_lt_left hlt2; have hr2_0 := lor_lt_right hlt2
  have h_e5Cls := hr2_0
  obtain ⟨hb5, h1⟩ := ble_some_peel h; clear h; have h := h1; clear h1
  have hlt5 : (x.v1) < 2 ^ 5 := by have := Nat.ble_eq.mp hb5; omega
  have h_v1 := hlt5
  obtain ⟨hb7, h2⟩ := ble_some_peel h; clear h; have h := h2; clear h2
  have hlt7 : (x.flen) < 2 ^ 7 := by have := Nat.ble_eq.mp hb7; omega
  have h_flen := hlt7
  obtain ⟨hb9, h3⟩ := ble_some_peel h
  have hlt9 : (Nat.lor x.rhId (Nat.lor x.azId (Nat.lor x.y6Id (Nat.lor x.y5Id (Nat.lor x.y3Id (Nat.lor x.y2Id (x.y1Id))))))) < 2 ^ 9 := by have := Nat.ble_eq.mp hb9; omega
  have h_rhId := lor_lt_left hlt9; have hr9_0 := lor_lt_right hlt9
  have h_azId := lor_lt_left hr9_0; have hr9_1 := lor_lt_right hr9_0
  have h_y6Id := lor_lt_left hr9_1; have hr9_2 := lor_lt_right hr9_1
  have h_y5Id := lor_lt_left hr9_2; have hr9_3 := lor_lt_right hr9_2
  have h_y3Id := lor_lt_left hr9_3; have hr9_4 := lor_lt_right hr9_3
  have h_y2Id := lor_lt_left hr9_4; have hr9_5 := lor_lt_right hr9_4
  have h_y1Id := hr9_5
  have hv : v = packSegs [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 1, (Bool.casesOn x.diagGeS8 0 1)), (2, 2, x.e5Cls), (4, 2, x.e6Cls), (6, 5, x.v1), (11, 7, x.flen), (18, 9, x.y1Id), (27, 9, x.y2Id), (36, 9, x.y3Id), (45, 9, x.y5Id), (54, 9, x.y6Id), (63, 9, x.azId), (72, 9, x.rhId)] := by
    have hs := (Option.some.inj h3).symm
    simpa only [packSegs, nat_shl_def, Nat.shiftLeft_zero, nat_lor_def, Nat.or_zero] using hs
  have hok : SegsOk 0 128 [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 1, (Bool.casesOn x.diagGeS8 0 1)), (2, 2, x.e5Cls), (4, 2, x.e6Cls), (6, 5, x.v1), (11, 7, x.flen), (18, 9, x.y1Id), (27, 9, x.y2Id), (36, 9, x.y3Id), (45, 9, x.y5Id), (54, 9, x.y6Id), (63, 9, x.azId), (72, 9, x.rhId)] := (by exact .cons (by omega) (by omega) (by cases x.isOld <;> decide) (by exact .cons (by omega) (by omega) (by cases x.diagGeS8 <;> decide) (by exact .cons (by omega) (by omega) (h_e5Cls) (by exact .cons (by omega) (by omega) (h_e6Cls) (by exact .cons (by omega) (by omega) (h_v1) (by exact .cons (by omega) (by omega) (h_flen) (by exact .cons (by omega) (by omega) (h_y1Id) (by exact .cons (by omega) (by omega) (h_y2Id) (by exact .cons (by omega) (by omega) (h_y3Id) (by exact .cons (by omega) (by omega) (h_y5Id) (by exact .cons (by omega) (by omega) (h_y6Id) (by exact .cons (by omega) (by omega) (h_azId) (by exact .cons (by omega) (by omega) (h_rhId) (.nil (by omega)))))))))))))))
  refine ⟨by rw [hv]; exact packSegs_lt hok, fun w hwtb => ?_⟩
  have hg := packSegs_get_of_tb hok (fun r hr => by rw [hwtb r hr, hv])
  exact ⟨match_bool_of_tb_zero (by have h0 := hg 0 1 (Bool.casesOn x.isOld 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isOld <;> rw [hx] at h0 <;> exact h0),
    match_bool_of_tb_at (o := 1) (by have h0 := hg 1 1 (Bool.casesOn x.diagGeS8 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.diagGeS8 <;> rw [hx] at h0 <;> exact h0),
    match_nat_of_tb_at (o := 2) (width := 2) (m := 3) (by decide) h_e5Cls (hg 2 2 x.e5Cls (by simp)),
    match_nat_of_tb_at (o := 4) (width := 2) (m := 3) (by decide) h_e6Cls (hg 4 2 x.e6Cls (by simp)),
    match_nat_of_tb_at (o := 6) (width := 5) (m := 31) (by decide) h_v1 (hg 6 5 x.v1 (by simp)),
    match_nat_of_tb_at (o := 11) (width := 7) (m := 127) (by decide) h_flen (hg 11 7 x.flen (by simp)),
    match_nat_of_tb_at (o := 18) (width := 9) (m := 511) (by decide) h_y1Id (hg 18 9 x.y1Id (by simp)),
    match_nat_of_tb_at (o := 27) (width := 9) (m := 511) (by decide) h_y2Id (hg 27 9 x.y2Id (by simp)),
    match_nat_of_tb_at (o := 36) (width := 9) (m := 511) (by decide) h_y3Id (hg 36 9 x.y3Id (by simp)),
    match_nat_of_tb_at (o := 45) (width := 9) (m := 511) (by decide) h_y5Id (hg 45 9 x.y5Id (by simp)),
    match_nat_of_tb_at (o := 54) (width := 9) (m := 511) (by decide) h_y6Id (hg 54 9 x.y6Id (by simp)),
    match_nat_of_tb_at (o := 63) (width := 9) (m := 511) (by decide) h_azId (hg 63 9 x.azId (by simp)),
    match_nat_of_tb_at (o := 72) (width := 9) (m := 511) (by decide) h_rhId (hg 72 9 x.rhId (by simp))⟩

/-- Relate the packed pentagonal dart's status, face-class flag and score index to the explicit
entry. -/
public def D5Match (w : Nat) (x : DenseD5Info) : Prop :=
  Nat.beq (Nat.land w 1) 0 = !x.isOld ∧ Nat.beq (Nat.land (Nat.shiftRight w 1) 1) 0 = !x.isPent0 ∧ Nat.land (Nat.shiftRight w 2) 511 = x.tauId

public theorem packD5Entry_spec {x : DenseD5Info} {v : Nat} (h : packD5Entry x = some v) :
    v < 2 ^ 16 ∧ ∀ w, (∀ r, r < 16 → w.testBit r = v.testBit r) → D5Match w x := by
  unfold packD5Entry at h
  obtain ⟨hb9, h0⟩ := ble_some_peel h
  have hlt9 : (x.tauId) < 2 ^ 9 := by have := Nat.ble_eq.mp hb9; omega
  have h_tauId := hlt9
  have hv : v = packSegs [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 1, (Bool.casesOn x.isPent0 0 1)), (2, 9, x.tauId)] := by
    have hs := (Option.some.inj h0).symm
    simpa only [packSegs, nat_shl_def, Nat.shiftLeft_zero, nat_lor_def, Nat.or_zero] using hs
  have hok : SegsOk 0 16 [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 1, (Bool.casesOn x.isPent0 0 1)), (2, 9, x.tauId)] := (by exact .cons (by omega) (by omega) (by cases x.isOld <;> decide) (by exact .cons (by omega) (by omega) (by cases x.isPent0 <;> decide) (by exact .cons (by omega) (by omega) (h_tauId) (.nil (by omega)))))
  refine ⟨by rw [hv]; exact packSegs_lt hok, fun w hwtb => ?_⟩
  have hg := packSegs_get_of_tb hok (fun r hr => by rw [hwtb r hr, hv])
  exact ⟨match_bool_of_tb_zero (by have h0 := hg 0 1 (Bool.casesOn x.isOld 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isOld <;> rw [hx] at h0 <;> exact h0),
    match_bool_of_tb_at (o := 1) (by have h0 := hg 1 1 (Bool.casesOn x.isPent0 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isPent0 <;> rw [hx] at h0 <;> exact h0),
    match_nat_of_tb_at (o := 2) (width := 9) (m := 511) (by decide) h_tauId (hg 2 9 x.tauId (by simp))⟩

/-- Relate the packed hexagonal dart's status and score index to the explicit entry. -/
public def D6Match (w : Nat) (x : DenseD6Info) : Prop :=
  Nat.beq (Nat.land w 1) 0 = !x.isOld ∧ Nat.land (Nat.shiftRight w 1) 511 = x.tauId

public theorem packD6Entry_spec {x : DenseD6Info} {v : Nat} (h : packD6Entry x = some v) :
    v < 2 ^ 16 ∧ ∀ w, (∀ r, r < 16 → w.testBit r = v.testBit r) → D6Match w x := by
  unfold packD6Entry at h
  obtain ⟨hb9, h0⟩ := ble_some_peel h
  have hlt9 : (x.tauId) < 2 ^ 9 := by have := Nat.ble_eq.mp hb9; omega
  have h_tauId := hlt9
  have hv : v = packSegs [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 9, x.tauId)] := by
    have hs := (Option.some.inj h0).symm
    simpa only [packSegs, nat_shl_def, Nat.shiftLeft_zero, nat_lor_def, Nat.or_zero] using hs
  have hok : SegsOk 0 16 [(0, 1, (Bool.casesOn x.isOld 0 1)), (1, 9, x.tauId)] := (by exact .cons (by omega) (by omega) (by cases x.isOld <;> decide) (by exact .cons (by omega) (by omega) (h_tauId) (.nil (by omega))))
  refine ⟨by rw [hv]; exact packSegs_lt hok, fun w hwtb => ?_⟩
  have hg := packSegs_get_of_tb hok (fun r hr => by rw [hwtb r hr, hv])
  exact ⟨match_bool_of_tb_zero (by have h0 := hg 0 1 (Bool.casesOn x.isOld 0 1) (by simp) 0 (by decide); rw [Nat.add_zero] at h0; cases hx : x.isOld <;> rw [hx] at h0 <;> exact h0),
    match_nat_of_tb_at (o := 1) (width := 9) (m := 511) (by decide) h_tauId (hg 1 9 x.tauId (by simp))⟩

/-! ## §6 `L8.get2K` / `L8.get3K` Indexing & `buildPackedCacheK_sound` -/

private theorem l8_take8K_spec {α : Type} (xs : List α) (defv : α) :
    (L8.take8K xs).2 = xs.drop 8 ∧ ∀ j (hj : j < xs.length), j < 8 → L8.get1K j defv (L8.take8K xs).1 = xs[j] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, r7⟩⟩⟩⟩⟩⟩⟩⟩
  · exact ⟨rfl, fun j hj _ => absurd hj (Nat.not_lt_zero j)⟩
  · exact ⟨rfl, fun j hj _ => by match j, hj with | 0, _ => rfl | n+1, h => simp at h⟩
  · exact ⟨rfl, fun j hj _ => by match j, hj with | 0, _ | 1, _ => rfl | n+2, h => exact absurd h (by simp)⟩
  · exact ⟨rfl, fun j hj _ => by match j, hj with | 0, _ | 1, _ | 2, _ => rfl | n+3, h => exact absurd h (by simp)⟩
  · exact ⟨rfl, fun j hj _ => by match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | n+4, h => exact absurd h (by simp)⟩
  · exact ⟨rfl, fun j hj _ => by match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl | n+5, h => exact absurd h (by simp)⟩
  · exact ⟨rfl, fun j hj _ => by match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | n+6, h => exact absurd h (by simp)⟩
  · exact ⟨rfl, fun j hj _ => by match j, hj with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl | n+7, h => exact absurd h (by simp)⟩
  · exact ⟨rfl, fun j _ h8 => by match j, h8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl | n+8, h => omega⟩

private theorem l8_take64K_spec {α : Type} (xs : List α) (defv : α) :
    (L8.take64K xs).2 = xs.drop 64 ∧ ∀ j (hj : j < xs.length), j < 64 → L8.get2K j defv (L8.take64K xs).1 = xs[j] := by
  have hk_arm : ∀ (l : List α) (d j : Nat) (hj : j < l.length), d % 8 = 0 → d ≤ j → j < d + 8 →
      L8.get1K (j % 8) defv (L8.take8K (l.drop d)).1 = l[j] := by
    intro l d j hj hd8 h1 h2
    have := (l8_take8K_spec (l.drop d) defv).2 (j - d) (by simp [List.length_drop]; omega) (by omega)
    rw [show j % 8 = j - d by omega, this]; simp only [List.getElem_drop]; congr 1; omega
  have hdrop_arm : ∀ (l : List α) (d : Nat), (L8.take8K (l.drop d)).2 = l.drop (d + 8) := fun l d => by
    rw [(l8_take8K_spec _ defv).1, List.drop_drop]
  have hsh : ∀ j, Nat.shiftRight j 3 = j / 8 := fun j => by rw [nat_shr_def, Nat.shiftRight_eq_div_pow]
  have hlo : ∀ j, Nat.land j 7 = j % 8 := fun j => by simpa [nat_land_def] using Nat.and_two_pow_sub_one_eq_mod j 3
  cases xs with
  | nil => exact ⟨rfl, fun j hj _ => absurd hj (Nat.not_lt_zero j)⟩
  | cons a r =>
    let l := a :: r
    have hfin : ∀ j (hj : j < l.length) (h64 : j < 64),
        L8.get1K (j % 8) defv (Bool.casesOn (Nat.ble (j / 8) 7) (L8.take8K (l.drop 56)).1
          (L8.pick8 (j / 8) (L8.take8K (l.drop 0)).1 (L8.take8K (l.drop 8)).1 (L8.take8K (l.drop 16)).1 (L8.take8K (l.drop 24)).1
            (L8.take8K (l.drop 32)).1 (L8.take8K (l.drop 40)).1 (L8.take8K (l.drop 48)).1 (L8.take8K (l.drop 56)).1)) = l[j] := by
      intro j hj h64
      have hdiv : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨ j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
      rcases hdiv with h | h | h | h | h | h | h | h <;> rw [h]
      · exact hk_arm l 0 j hj (by decide) (by omega) (by omega)
      · exact hk_arm l 8 j hj (by decide) (by omega) (by omega)
      · exact hk_arm l 16 j hj (by decide) (by omega) (by omega)
      · exact hk_arm l 24 j hj (by decide) (by omega) (by omega)
      · exact hk_arm l 32 j hj (by decide) (by omega) (by omega)
      · exact hk_arm l 40 j hj (by decide) (by omega) (by omega)
      · exact hk_arm l 48 j hj (by decide) (by omega) (by omega)
      · exact hk_arm l 56 j hj (by decide) (by omega) (by omega)
    have hnil_eq : ∀ d, l.drop d = [] → (L8.take8K (l.drop d)).1 = .e := fun d h => by rw [h]; rfl
    have heq : (L8.take64K l).1 = .n (L8.take8K (l.drop 0)).1 (L8.take8K (l.drop 8)).1 (L8.take8K (l.drop 16)).1 (L8.take8K (l.drop 24)).1
        (L8.take8K (l.drop 32)).1 (L8.take8K (l.drop 40)).1 (L8.take8K (l.drop 48)).1 (L8.take8K (l.drop 56)).1 ∧ (L8.take64K l).2 = l.drop 64 := by
      have hnil_step : ∀ d k, l.drop d = [] → d ≤ k → l.drop k = [] := fun d k hle hdk => by
        rw [List.drop_eq_nil_iff] at hle ⊢; omega
      have ht0 : L8.take64K l =
          (let p0 := L8.take8K l
           List.casesOn p0.2 (L8.n p0.1 .e .e .e .e .e .e .e, []) (fun _ _ =>
           let p1 := L8.take8K p0.2
           List.casesOn p1.2 (L8.n p0.1 p1.1 .e .e .e .e .e .e, []) (fun _ _ =>
           let p2 := L8.take8K p1.2
           List.casesOn p2.2 (L8.n p0.1 p1.1 p2.1 .e .e .e .e .e, []) (fun _ _ =>
           let p3 := L8.take8K p2.2
           List.casesOn p3.2 (L8.n p0.1 p1.1 p2.1 p3.1 .e .e .e .e, []) (fun _ _ =>
           let p4 := L8.take8K p3.2
           List.casesOn p4.2 (L8.n p0.1 p1.1 p2.1 p3.1 p4.1 .e .e .e, []) (fun _ _ =>
           let p5 := L8.take8K p4.2
           List.casesOn p5.2 (L8.n p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 .e .e, []) (fun _ _ =>
           let p6 := L8.take8K p5.2
           List.casesOn p6.2 (L8.n p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 .e, []) (fun _ _ =>
           let p7 := L8.take8K p6.2
           (L8.n p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1, p7.2))))))))) := rfl
      rw [ht0]; dsimp only
      have hd0 : (L8.take8K l).2 = l.drop 8 := hdrop_arm l 0
      rw [hd0]
      cases h1 : l.drop 8 with
      | nil => simp only [hnil_eq 16 (hnil_step 8 16 h1 (by decide)), hnil_eq 24 (hnil_step 8 24 h1 (by decide)), hnil_eq 32 (hnil_step 8 32 h1 (by decide)), hnil_eq 40 (hnil_step 8 40 h1 (by decide)), hnil_eq 48 (hnil_step 8 48 h1 (by decide)), hnil_eq 56 (hnil_step 8 56 h1 (by decide)), hnil_step 8 64 h1 (by decide)]; exact ⟨rfl, trivial⟩
      | cons _ _ =>
        dsimp only; rw [← h1, hdrop_arm l 8]
        cases h2 : l.drop 16 with
        | nil => simp only [hnil_eq 24 (hnil_step 16 24 h2 (by decide)), hnil_eq 32 (hnil_step 16 32 h2 (by decide)), hnil_eq 40 (hnil_step 16 40 h2 (by decide)), hnil_eq 48 (hnil_step 16 48 h2 (by decide)), hnil_eq 56 (hnil_step 16 56 h2 (by decide)), hnil_step 16 64 h2 (by decide)]; exact ⟨rfl, trivial⟩
        | cons _ _ =>
          dsimp only; rw [← h2, hdrop_arm l 16]
          cases h3 : l.drop 24 with
          | nil => simp only [hnil_eq 32 (hnil_step 24 32 h3 (by decide)), hnil_eq 40 (hnil_step 24 40 h3 (by decide)), hnil_eq 48 (hnil_step 24 48 h3 (by decide)), hnil_eq 56 (hnil_step 24 56 h3 (by decide)), hnil_step 24 64 h3 (by decide)]; exact ⟨rfl, trivial⟩
          | cons _ _ =>
            dsimp only; rw [← h3, hdrop_arm l 24]
            cases h4 : l.drop 32 with
            | nil => simp only [hnil_eq 40 (hnil_step 32 40 h4 (by decide)), hnil_eq 48 (hnil_step 32 48 h4 (by decide)), hnil_eq 56 (hnil_step 32 56 h4 (by decide)), hnil_step 32 64 h4 (by decide)]; exact ⟨rfl, trivial⟩
            | cons _ _ =>
              dsimp only; rw [← h4, hdrop_arm l 32]
              cases h5 : l.drop 40 with
              | nil => simp only [hnil_eq 48 (hnil_step 40 48 h5 (by decide)), hnil_eq 56 (hnil_step 40 56 h5 (by decide)), hnil_step 40 64 h5 (by decide)]; exact ⟨rfl, trivial⟩
              | cons _ _ =>
                dsimp only; rw [← h5, hdrop_arm l 40]
                cases h6 : l.drop 48 with
                | nil => simp only [hnil_eq 56 (hnil_step 48 56 h6 (by decide)), hnil_step 48 64 h6 (by decide)]; exact ⟨rfl, trivial⟩
                | cons _ _ =>
                  dsimp only; rw [← h6, hdrop_arm l 48]
                  cases h7 : l.drop 56 with
                  | nil => simp only [hnil_step 56 64 h7 (by decide)]; exact ⟨rfl, trivial⟩
                  | cons _ _ => dsimp only; rw [← h7, hdrop_arm l 56]; exact ⟨rfl, rfl⟩
    exact ⟨heq.2, fun j hj h64 => by rw [heq.1]; change L8.get1K (Nat.land j 7) defv _ = _; rw [hsh, hlo]; exact hfin j hj h64⟩

private theorem l8_get2K_ofList2K {α : Type} (l : List α) (defv : α) (j : Nat) (hj : j < l.length) (h64 : j < 64) :
    L8.get2K j defv (L8.ofList2K l) = l[j] := (l8_take64K_spec l defv).2 j hj h64

private theorem l8_get3K_ofList3K_128 {α : Type} (l : List α) (defv : α) (j : Nat) (hj : j < l.length) (h128 : j < 128) :
    L8.get3K j defv (L8.ofList3K l) = l[j] := by
  cases l with
  | nil => exact absurd hj (Nat.not_lt_zero j)
  | cons a r =>
    let l0 := a :: r; have hd0 : (L8.take64K l0).2 = l0.drop 64 := (l8_take64K_spec l0 defv).1
    have hg0 := (l8_take64K_spec l0 defv).2; let p0 := L8.take64K l0
    have hstep : ∀ (t : L8 α) (c1 c2 c3 c4 c5 c6 c7 : L8 α),
        t = .n p0.1 c1 c2 c3 c4 c5 c6 c7 → (64 ≤ j → c1 = (L8.take64K (l0.drop 64)).1) → L8.get3K j defv t = l0[j] := by
      intro t c1 c2 c3 c4 c5 c6 c7 ht hc1; rw [ht]
      change L8.casesOn (Bool.casesOn (Nat.ble (Nat.shiftRight j 6) 7) c7 (L8.pick8 (Nat.shiftRight j 6) p0.1 c1 c2 c3 c4 c5 c6 c7)) defv (fun _ => defv)
        (fun d0 d1 d2 d3 d4 d5 d6 d7 => L8.get1K (Nat.land j 7) defv (L8.pick8 (Nat.land (Nat.shiftRight j 3) 7) d0 d1 d2 d3 d4 d5 d6 d7)) = l0[j]
      by_cases hj64 : j < 64
      · rw [show Nat.shiftRight j 6 = 0 by rw [nat_shr_def, Nat.shiftRight_eq_div_pow]; omega]
        have hsub := hg0 j hj hj64; rw [← hsub]
        cases p0.1 with | e => rfl | l _ => rfl | n d0 d1 d2 d3 d4 d5 d6 d7 =>
          change _ = L8.get1K (Nat.land j 7) defv (Bool.casesOn (Nat.ble (Nat.shiftRight j 3) 7) d7 (L8.pick8 (Nat.shiftRight j 3) d0 d1 d2 d3 d4 d5 d6 d7))
          have hlt7 : Nat.shiftRight j 3 ≤ 7 := by rw [nat_shr_def, Nat.shiftRight_eq_div_pow]; omega
          have hmod3 : Nat.land (Nat.shiftRight j 3) 7 = Nat.shiftRight j 3 := by
            have := Nat.and_two_pow_sub_one_eq_mod (Nat.shiftRight j 3) 3
            rw [show (2 ^ 3 - 1 : Nat) = 7 by decide] at this
            rw [nat_land_def, this, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.ble_eq.mpr hlt7, hmod3]; rfl
      · rw [show Nat.shiftRight j 6 = 1 by rw [nat_shr_def, Nat.shiftRight_eq_div_pow]; omega, hc1 (by omega)]
        have hlen0 : l0.length = (a :: r).length := rfl
        have hsub := (l8_take64K_spec (l0.drop 64) defv).2 (j - 64) (by rw [List.length_drop, hlen0]; omega) (by omega)
        have hleq : (l0.drop 64)[j - 64]'(by rw [List.length_drop, hlen0]; omega) = l0[j] := by simp only [List.getElem_drop]; congr 1; omega
        rw [hleq] at hsub; rw [← hsub]
        cases (L8.take64K (l0.drop 64)).1 with | e => rfl | l _ => rfl | n d0 d1 d2 d3 d4 d5 d6 d7 =>
          change _ = L8.get1K (Nat.land (j - 64) 7) defv (Bool.casesOn (Nat.ble (Nat.shiftRight (j - 64) 3) 7) d7 (L8.pick8 (Nat.shiftRight (j - 64) 3) d0 d1 d2 d3 d4 d5 d6 d7))
          have hlt7 : Nat.shiftRight (j - 64) 3 ≤ 7 := by rw [nat_shr_def, Nat.shiftRight_eq_div_pow]; omega
          have hmod1 : Nat.land j 7 = Nat.land (j - 64) 7 := by
            have e1 := Nat.and_two_pow_sub_one_eq_mod j 3; have e2 := Nat.and_two_pow_sub_one_eq_mod (j - 64) 3
            rw [show (2 ^ 3 - 1 : Nat) = 7 by decide] at e1 e2; rw [nat_land_def, nat_land_def, e1, e2]; omega
          have hmod2 : Nat.land (Nat.shiftRight j 3) 7 = Nat.shiftRight (j - 64) 3 := by
            have e1 := Nat.and_two_pow_sub_one_eq_mod (Nat.shiftRight j 3) 3
            rw [show (2 ^ 3 - 1 : Nat) = 7 by decide] at e1; rw [nat_land_def, e1, nat_shr_def, nat_shr_def, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
          rw [Nat.ble_eq.mpr hlt7, hmod1, hmod2]; rfl
    unfold L8.ofList3K; dsimp only
    have hlen0 : l0.length = (a :: r).length := rfl
    cases hr0 : p0.2 with
    | nil => exact hstep _ _ _ _ _ _ _ _ rfl (fun h => by
        have hl : l0.length ≤ 64 := by
          have := congrArg List.length (hd0.symm.trans hr0)
          simp only [List.length_drop, List.length_nil] at this
          omega
        rw [hlen0] at hl; omega)
    | cons h t =>
      have hc1 : (L8.take64K (h :: t)).1 = (L8.take64K (l0.drop 64)).1 := by rw [← hd0, hr0]
      change L8.get3K j defv (let p1 := L8.take64K (h :: t)
        List.casesOn p1.2 (.n p0.1 p1.1 .e .e .e .e .e .e) fun _ _ =>
        let p2 := L8.take64K p1.2
        List.casesOn p2.2 (.n p0.1 p1.1 p2.1 .e .e .e .e .e) fun _ _ =>
        let p3 := L8.take64K p2.2
        List.casesOn p3.2 (.n p0.1 p1.1 p2.1 p3.1 .e .e .e .e) fun _ _ =>
        let p4 := L8.take64K p3.2
        List.casesOn p4.2 (.n p0.1 p1.1 p2.1 p3.1 p4.1 .e .e .e) fun _ _ =>
        let p5 := L8.take64K p4.2
        List.casesOn p5.2 (.n p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 .e .e) fun _ _ =>
        let p6 := L8.take64K p5.2
        List.casesOn p6.2 (.n p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 .e) fun _ _ =>
        .n p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 (L8.take64K p6.2).1) = l0[j]
      cases hmk1 : L8.take64K (h :: t) with | mk c1 r1 =>
      rw [hmk1] at hc1; dsimp only at hc1 ⊢
      cases r1 with | nil => exact hstep _ _ _ _ _ _ _ _ rfl (fun _ => hc1) | cons _ _ =>
      cases (L8.take64K (_ :: _)) with | mk c2 r2 =>
      cases r2 with | nil => exact hstep _ _ _ _ _ _ _ _ rfl (fun _ => hc1) | cons _ _ =>
      cases (L8.take64K (_ :: _)) with | mk c3 r3 =>
      cases r3 with | nil => exact hstep _ _ _ _ _ _ _ _ rfl (fun _ => hc1) | cons _ _ =>
      cases (L8.take64K (_ :: _)) with | mk c4 r4 =>
      cases r4 with | nil => exact hstep _ _ _ _ _ _ _ _ rfl (fun _ => hc1) | cons _ _ =>
      cases (L8.take64K (_ :: _)) with | mk c5 r5 =>
      cases r5 with | nil => exact hstep _ _ _ _ _ _ _ _ rfl (fun _ => hc1) | cons _ _ =>
      cases (L8.take64K (_ :: _)) with | mk c6 r6 =>
      cases r6 with | nil => exact hstep _ _ _ _ _ _ _ _ rfl (fun _ => hc1) | cons _ _ =>
      exact hstep _ _ _ _ _ _ _ _ rfl (fun _ => hc1)

private theorem buildRawDartsFace_len (fi flen : Nat) (prs : List (Nat × Nat)) (startIdx : Nat) :
    (buildRawDartsFace fi flen prs startIdx).length = prs.length := by
  unfold buildRawDartsFace; cases prs with | nil => rfl | cons first rest =>
    suffices hgo : ∀ ps prev prevDi di, (buildRawDartsFace.go fi flen startIdx first prev prevDi di ps).length = ps.length from hgo _ _ _ _
    intro ps; induction ps with | nil => intros; rfl | cons d rs ih => intros; cases rs with | nil => rfl | cons _ _ => simp [buildRawDartsFace.go, ih]

private theorem buildRawDartsFace_di (fi flen : Nat) (prs : List (Nat × Nat)) (startIdx : Nat) :
    ∀ (j : Nat) (hj : j < (buildRawDartsFace fi flen prs startIdx).length), (buildRawDartsFace fi flen prs startIdx)[j].di = startIdx + j := by
  unfold buildRawDartsFace; cases prs with | nil => intro j hj; exact absurd hj (Nat.not_lt_zero j) | cons first _ =>
    suffices hgo : ∀ ps prev prevDi di j (hj : j < (buildRawDartsFace.go fi flen startIdx first prev prevDi di ps).length),
        (buildRawDartsFace.go fi flen startIdx first prev prevDi di ps)[j].di = di + j from fun j hj => hgo _ _ _ _ j hj
    intro ps; induction ps with | nil => intro _ _ _ j hj; exact absurd hj (Nat.not_lt_zero j) | cons d rest ih =>
      intro prev prevDi di j hj; cases rest with
      | nil => match j, hj with | 0, _ => simp [buildRawDartsFace.go] | n + 1, h => simp [buildRawDartsFace.go] at h
      | cons nxt rs => cases j with
        | zero => simp [buildRawDartsFace.go]
        | succ j' =>
          have := ih d di (Nat.add di 1) j' (by simp [buildRawDartsFace.go] at hj; omega)
          simp only [buildRawDartsFace.go, List.getElem_cons_succ, this]; change di + 1 + j' = di + (j' + 1); omega

private theorem buildRawDartsAllK_cons (f : List Nat) (fs : List (List Nat)) (fi di : Nat) :
    buildRawDartsAllK (f :: fs) fi di =
      (match f with
       | [] => buildRawDartsAllK fs (Nat.succ fi) di
       | [a] => buildRawDartsFace fi 1 [(a, a)] di ++ buildRawDartsAllK fs (Nat.succ fi) (Nat.succ di)
       | [a, b] => buildRawDartsFace fi 2 [(a, b), (b, a)] di ++ buildRawDartsAllK fs (Nat.succ fi) (Nat.add di 2)
       | [a, b, c] => ⟨(a, b), di, fi, 3, (b, c), (c, a), Nat.add di 1, Nat.add di 2⟩ ::
           ⟨(b, c), Nat.add di 1, fi, 3, (c, a), (a, b), Nat.add di 2, di⟩ ::
           ⟨(c, a), Nat.add di 2, fi, 3, (a, b), (b, c), di, Nat.add di 1⟩ :: buildRawDartsAllK fs (Nat.succ fi) (Nat.add di 3)
       | [a, b, c, d] => ⟨(a, b), di, fi, 4, (b, c), (d, a), Nat.add di 1, Nat.add di 3⟩ ::
           ⟨(b, c), Nat.add di 1, fi, 4, (c, d), (a, b), Nat.add di 2, di⟩ ::
           ⟨(c, d), Nat.add di 2, fi, 4, (d, a), (b, c), Nat.add di 3, Nat.add di 1⟩ ::
           ⟨(d, a), Nat.add di 3, fi, 4, (a, b), (c, d), di, Nat.add di 2⟩ :: buildRawDartsAllK fs (Nat.succ fi) (Nat.add di 4)
       | [a, b, c, d, e] => ⟨(a, b), di, fi, 5, (b, c), (e, a), Nat.add di 1, Nat.add di 4⟩ ::
           ⟨(b, c), Nat.add di 1, fi, 5, (c, d), (a, b), Nat.add di 2, di⟩ ::
           ⟨(c, d), Nat.add di 2, fi, 5, (d, e), (b, c), Nat.add di 3, Nat.add di 1⟩ ::
           ⟨(d, e), Nat.add di 3, fi, 5, (e, a), (c, d), Nat.add di 4, Nat.add di 2⟩ ::
           ⟨(e, a), Nat.add di 4, fi, 5, (a, b), (d, e), di, Nat.add di 3⟩ :: buildRawDartsAllK fs (Nat.succ fi) (Nat.add di 5)
       | f => let prs := listPairs f; buildRawDartsFace fi (listLenK f) prs di ++ buildRawDartsAllK fs (Nat.succ fi) (Nat.add di (listLenK prs))) := by
  rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, r6⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem buildRawDartsAllK_di (fs : List (List Nat)) :
    ∀ (fi di j : Nat) (hj : j < (buildRawDartsAllK fs fi di).length), (buildRawDartsAllK fs fi di)[j].di = di + j := by
  induction fs with | nil => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero j) | cons f fs ih =>
    intro fi di j hj; simp only [buildRawDartsAllK_cons] at hj ⊢
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, r6⟩⟩⟩⟩⟩⟩
    · exact ih _ _ j hj
    · dsimp only at hj ⊢; have hl : (buildRawDartsFace fi 1 [(a, a)] di).length = 1 := by rw [buildRawDartsFace_len]; rfl
      by_cases h0 : j < (buildRawDartsFace fi 1 [(a, a)] di).length
      · rw [List.getElem_append_left h0]; exact buildRawDartsFace_di _ _ _ _ j h0
      · rw [List.getElem_append_right (by omega)]; have hgt : 1 ≤ j := by omega
        have := ih (Nat.succ fi) (Nat.succ di) (j - 1) (by rw [List.length_append, hl] at hj; omega); simp only [hl] at *; rw [this]; change di + 1 + (j - 1) = di + j; omega
    · dsimp only at hj ⊢; have hl : (buildRawDartsFace fi 2 [(a, b), (b, a)] di).length = 2 := by rw [buildRawDartsFace_len]; rfl
      by_cases h0 : j < (buildRawDartsFace fi 2 [(a, b), (b, a)] di).length
      · rw [List.getElem_append_left h0]; exact buildRawDartsFace_di _ _ _ _ j h0
      · rw [List.getElem_append_right (by omega)]; have hgt : 2 ≤ j := by omega
        have := ih (Nat.succ fi) (Nat.add di 2) (j - 2) (by rw [List.length_append, hl] at hj; omega); simp only [hl] at *; rw [this]; change di + 2 + (j - 2) = di + j; omega
    · dsimp only at hj ⊢; match j with
      | 0 => rfl | 1 => rfl | 2 => rfl
      | j' + 3 =>
        have hlen : j' < (buildRawDartsAllK fs (Nat.succ fi) (Nat.add di 3)).length := by simp only [List.length_cons] at hj; omega
        have := ih (Nat.succ fi) (Nat.add di 3) j' hlen; simp only [List.getElem_cons_succ, this]; change di + 3 + j' = di + (j' + 3); omega
    · dsimp only at hj ⊢; match j with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      | j' + 4 =>
        have hlen : j' < (buildRawDartsAllK fs (Nat.succ fi) (Nat.add di 4)).length := by simp only [List.length_cons] at hj; omega
        have := ih (Nat.succ fi) (Nat.add di 4) j' hlen; simp only [List.getElem_cons_succ, this]; change di + 4 + j' = di + (j' + 4); omega
    · dsimp only at hj ⊢; match j with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      | j' + 5 =>
        have hlen : j' < (buildRawDartsAllK fs (Nat.succ fi) (Nat.add di 5)).length := by simp only [List.length_cons] at hj; omega
        have := ih (Nat.succ fi) (Nat.add di 5) j' hlen; simp only [List.getElem_cons_succ, this]; change di + 5 + j' = di + (j' + 5); omega
    · dsimp only at hj ⊢; let prs := listPairs (a :: b :: c :: d :: e :: x :: r6)
      have hl : (buildRawDartsFace fi (listLenK (a :: b :: c :: d :: e :: x :: r6)) prs di).length = prs.length := buildRawDartsFace_len _ _ _ _
      by_cases h0 : j < (buildRawDartsFace fi (listLenK (a :: b :: c :: d :: e :: x :: r6)) prs di).length
      · rw [List.getElem_append_left h0]; exact buildRawDartsFace_di _ _ prs di j h0
      · have hgt : prs.length ≤ j := by rw [hl] at h0; omega
        rw [List.getElem_append_right (by rw [hl]; exact hgt)]
        have hlen : j - prs.length < (buildRawDartsAllK fs (Nat.succ fi) (Nat.add di (listLenK prs))).length := by
          rw [List.length_append] at hj
          change j < (buildRawDartsFace fi (listLenK (a :: b :: c :: d :: e :: x :: r6)) prs di).length + (buildRawDartsAllK fs (Nat.succ fi) (Nat.add di (listLenK prs))).length at hj
          rw [hl] at hj; omega
        have hih := ih (Nat.succ fi) (Nat.add di (listLenK prs)) (j - prs.length) hlen
        change (buildRawDartsAllK fs (Nat.succ fi) (Nat.add di (listLenK prs)))[j - (buildRawDartsFace fi (listLenK (a :: b :: c :: d :: e :: x :: r6)) prs di).length].di = di + j
        simp only [hl]; rw [hih, listLenK_eq]; change di + prs.length + (j - prs.length) = di + j; omega

private theorem buildNodeInfosAuxK_len (rawDarts : List RawDart) (baseLn baseRho baseAz baseRh : Nat) (vs : List Nat) (ni : Nat) :
    (buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh vs ni).length = vs.length := by
  induction vs generalizing ni with | nil => rfl | cons v vs ih =>
    change (_ :: buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh vs (Nat.succ ni)).length = _
    rw [List.length_cons, List.length_cons, ih]



private theorem buildNodeInfosAuxK_spec (rawDarts : List RawDart) (baseLn baseRho baseAz baseRh : Nat) (vs : List Nat) :
    ∀ (ni j : Nat) (hj : j < (buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh vs ni).length),
      let info := (buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh vs ni)[j]
      let vj := vs[j]'(by rw [← buildNodeInfosAuxK_len rawDarts baseLn baseRho baseAz baseRh vs ni]; exact hj)
      info.ynId = ni + j ∧ info.lnId = Nat.add baseLn (ni + j) ∧ info.rhoId = Nat.add baseRho (ni + j) ∧
      info.azimIds = (collectNodeDisK vj rawDarts).map (Nat.add baseAz) ∧ info.rhazimIds = (collectNodeDisK vj rawDarts).map (Nat.add baseRh) := by
  induction vs with | nil => intro _ j hj; exact absurd hj (Nat.not_lt_zero j) | cons v vs ih =>
    intro ni j hj; cases j with
    | zero => simp only [buildNodeInfosAuxK, List.getElem_cons_zero, Nat.add_zero, collectNodeDartsK_eq_dis]; exact ⟨trivial, trivial, trivial, trivial, trivial⟩
    | succ j' =>
      have hj' : j' < (buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh vs (Nat.succ ni)).length := by
        change j' + 1 < (_ :: buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh vs (Nat.succ ni)).length at hj
        rw [List.length_cons] at hj; omega
      simpa [buildNodeInfosAuxK, show ni + (j' + 1) = Nat.succ ni + j' by omega] using ih (Nat.succ ni) j' hj'

/-- The packed cache metadata agrees with the indexed graph cache. -/
public structure CacheMetaOk (dgc : DenseGraphCache) (m : DenseCacheMeta) : Prop where
  nE          : m.nE = dgc.nE
  nEd         : m.nEd = dgc.nEd
  nF          : m.nF = dgc.nF
  nD          : m.nD = dgc.nD
  nD3         : m.nD3 = dgc.nD3
  nD4         : m.nD4 = dgc.nD4
  nD5         : m.nD5 = dgc.nD5
  nD6         : m.nD6 = dgc.nD6
  nVars       : m.nVars = dgc.nVars
  baseLn      : m.baseLn = dgc.baseLn
  baseRho     : m.baseRho = dgc.baseRho
  baseYe      : m.baseYe = dgc.baseYe
  baseSol     : m.baseSol = dgc.baseSol
  baseTau     : m.baseTau = dgc.baseTau
  baseAz      : m.baseAz = dgc.baseAz
  baseRh      : m.baseRh = dgc.baseRh
  elemMask    : m.elemMask = dgc.elemMask
  elems       : m.elems = dgc.elems
  edgeClasses : m.edgeClasses = dgc.edgeClasses
  rawPairNat  : m.rawPairNat = dgc.rawPairNat
  edgeIdxNat  : m.edgeIdxNat = dgc.edgeIdxNat

/-- The packed lookup words agree with the corresponding records in the indexed graph cache. -/
public structure PackedValid (dgc : DenseGraphCache) (pdc : PackedDgc) : Prop where
  di_ids : ∀ i, i < dgc.nD →
    (L8.getD 3 i defaultDartInfo dgc.dartInfoTree).azId = Nat.add dgc.baseAz i ∧
    (L8.getD 3 i defaultDartInfo dgc.dartInfoTree).rhId = Nat.add dgc.baseRh i
  d3 : ∀ i, i < dgc.nD3 → D3Match (Nat.shiftRight pdc.dk3P (Nat.shiftLeft i 8)) (L8.getD 3 i defaultD3Info dgc.dk3Tree)
  d4 : ∀ i, i < dgc.nD4 → D4Match (Nat.shiftRight pdc.dk4P (Nat.shiftLeft i 7)) (L8.getD 3 i defaultD4Info dgc.dk4Tree)
  di : ∀ i, i < dgc.nD → DartMatch (Nat.shiftRight pdc.dartP (Nat.shiftLeft i 7)) (L8.getD 3 i defaultDartInfo dgc.dartInfoTree)
  d5 : ∀ i, i < dgc.nD5 → D5Match (Nat.shiftRight pdc.d5P (Nat.shiftLeft i 4)) (L8.getD 3 i defaultD5Info dgc.dk5Tree)
  d6 : ∀ i, i < dgc.nD6 → D6Match (Nat.shiftRight pdc.d6P (Nat.shiftLeft i 4)) (L8.getD 3 i defaultD6Info dgc.dk6Tree)
  node : ∀ i, i < dgc.nE →
    let ni := L8.getD 2 i defaultNodeInfo dgc.nodeInfoTree
    ni.ynId = i ∧ ni.lnId = Nat.add dgc.baseLn i ∧ ni.rhoId = Nat.add dgc.baseRho i ∧
    ∃ dis, NodeDartsMatch (Nat.shiftRight pdc.nodeP (Nat.shiftLeft i 7)) dis ∧
      ni.azimIds = dis.map (Nat.add dgc.baseAz) ∧ ni.rhazimIds = dis.map (Nat.add dgc.baseRh)
  face : ∀ i, i < dgc.nF →
    let fi := L8.getD 2 i defaultFaceInfo dgc.faceInfoTree
    let fw := Nat.shiftRight pdc.faceP (Nat.shiftLeft i 4)
    let fl := Nat.land fw 127; let di := Nat.land (Nat.shiftRight fw 7) 127
    fl = fi.flen ∧ fi.solId = Nat.add dgc.baseSol i ∧ fi.tauId = Nat.add dgc.baseTau i ∧
    (fl = 3 → fi.azimIds = [Nat.add dgc.baseAz di, Nat.add (Nat.add dgc.baseAz di) 1, Nat.add (Nat.add dgc.baseAz di) 2] ∧
              fi.rhazimIds = [Nat.add dgc.baseRh di, Nat.add (Nat.add dgc.baseRh di) 1, Nat.add (Nat.add dgc.baseRh di) 2]) ∧
    (fl = 4 → fi.rhazimIds = [Nat.add dgc.baseRh di, Nat.add (Nat.add dgc.baseRh di) 1, Nat.add (Nat.add dgc.baseRh di) 2, Nat.add (Nat.add dgc.baseRh di) 3]) ∧
    (fl = 5 → fi.rhazimIds = [Nat.add dgc.baseRh di, Nat.add (Nat.add dgc.baseRh di) 1, Nat.add (Nat.add dgc.baseRh di) 2, Nat.add (Nat.add dgc.baseRh di) 3, Nat.add (Nat.add dgc.baseRh di) 4]) ∧
    (fl = 6 → fi.rhazimIds = [Nat.add dgc.baseRh di, Nat.add (Nat.add dgc.baseRh di) 1, Nat.add (Nat.add dgc.baseRh di) 2, Nat.add (Nat.add dgc.baseRh di) 3, Nat.add (Nat.add dgc.baseRh di) 4, Nat.add (Nat.add dgc.baseRh di) 5])

public theorem buildPackedCacheK_sound (fs : DenseFaceState) (m : DenseCacheMeta) (pdc : PackedDgc)
    (h : buildPackedCacheK fs = some (m, pdc)) :
    ∃ dgc, buildDenseCache fs = some dgc ∧ CacheMetaOk dgc m ∧ PackedValid dgc pdc := by
  show ∃ dgc, buildDenseCacheK fs = some dgc ∧ CacheMetaOk dgc m ∧ PackedValid dgc pdc
  unfold buildPackedCacheK at h
  cases hfb_c : facesBoundOkK fs.faces with
  | false => rw [hfb_c] at h; cases h
  | true =>
    rw [hfb_c] at h; dsimp only at h
    let rawDarts := buildRawDartsAllK fs.faces 0 0
    cases hnd_c : checkNodupDartsNatK rawDarts 0 with
    | false => rw [hnd_c] at h; cases h
    | true =>
      rw [hnd_c] at h; dsimp only at h
      obtain ⟨hnE, h⟩ := ble_some_peel h; obtain ⟨hnEd, h⟩ := ble_some_peel h
      obtain ⟨hnD, h⟩ := ble_some_peel h; obtain ⟨hnVars, h⟩ := ble_some_peel h
      have hnE_le : listLenK (elementsGoFastK (flattenRevK fs.faces []) 0 []) ≤ 31 := Nat.ble_eq.mp hnE
      have hnD_le : listLenK rawDarts ≤ 127 := Nat.ble_eq.mp hnD
      have hnF_le : listLenK fs.faces ≤ 31 := by
        rw [facesBoundOkK_eq] at hfb_c; unfold facesBoundOk at hfb_c; simp only [Bool.and_eq_true, Nat.blt_eq] at hfb_c
        rw [listLenK_eq]; omega
      rw [listLenK_eq] at hnE_le hnD_le hnF_le
      obtain ⟨nodeP, hnodeP, h⟩ := opt_some_peel h; obtain ⟨faceP, hfaceP, h⟩ := opt_some_peel h
      obtain ⟨dartP, hdartP, h⟩ := opt_some_peel h
      obtain ⟨p3, hp3, h⟩ := opt_some_peel h; obtain ⟨p4, hp4, h⟩ := opt_some_peel h
      obtain ⟨p5, hp5, h⟩ := opt_some_peel h; obtain ⟨p6, hp6, h⟩ := opt_some_peel h
      have heq_mp := Option.some.inj h; have hm_eq := congrArg Prod.fst heq_mp; have hp_eq := congrArg Prod.snd heq_mp
      subst hm_eq; subst hp_eq
      rw [packFilterListAuxK_eq] at hp3 hp4 hp5 hp6
      cases hpf3 : packListAuxK 8 _ (rawDarts.filter (fun rd => Nat.beq rd.flen 3)) 0 0 with | none => rw [hpf3] at hp3; cases hp3 | some d3P =>
        rw [hpf3] at hp3; have := (Option.some.inj hp3).symm; subst this
        cases hpf4 : packListAuxK 7 _ (rawDarts.filter (fun rd => Nat.beq rd.flen 4)) 0 0 with | none => rw [hpf4] at hp4; cases hp4 | some d4P =>
          rw [hpf4] at hp4; have := (Option.some.inj hp4).symm; subst this
          cases hpf5 : packListAuxK 4 _ (rawDarts.filter (fun rd => Nat.beq rd.flen 5)) 0 0 with | none => rw [hpf5] at hp5; cases hp5 | some d5P =>
            rw [hpf5] at hp5; have := (Option.some.inj hp5).symm; subst this
            cases hpf6 : packListAuxK 4 _ (rawDarts.filter (fun rd => Nat.beq rd.flen 6)) 0 0 with | none => rw [hpf6] at hp6; cases hp6 | some d6P =>
              rw [hpf6] at hp6; have := (Option.some.inj hp6).symm; subst this
              refine ⟨_, by unfold buildDenseCacheK; rw [hfb_c]; dsimp only; rw [hnd_c]; dsimp only; rw [hnE, hnEd, hnD, hnVars], ?_, ?_⟩
              · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                all_goals simp only [Nat.zero_add, listLenK_eq, filterMapK_eq, List.length_map]
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro i hi; dsimp only at hi; rw [listLenK_eq] at hi; have hi' : i < rawDarts.length := hi
                  rw [← l8_get3K_eq, l8_get3K_ofList3K_128 _ _ i (by rw [mapK_eq, List.length_map]; exact hi') (by omega)]; simp only [mapK_eq, List.getElem_map]
                  have hdi := buildRawDartsAllK_di fs.faces 0 0 i hi'; simp only [Nat.zero_add] at hdi; rw [hdi]; exact ⟨rfl, rfl⟩
                · intro i hi; dsimp only at hi; rw [listLenK_eq, filterMapK_eq, List.length_map] at hi; have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 3)).length := hi
                  rw [← l8_get3K_eq, l8_get3K_ofList3K_128 _ _ i (by rw [filterMapK_eq, List.length_map]; exact hi') (by have := List.length_filter_le (fun rd : RawDart => Nat.beq rd.flen 3) rawDarts; omega)]; simp only [filterMapK_eq, List.getElem_map]
                  obtain ⟨v, hv, htb⟩ := packListAuxK_get 8 _ (fun _ _ hp => (packD3Entry_spec hp).1) hpf3 i hi'
                  exact (packD3Entry_spec hv).2 _ htb
                · intro i hi; dsimp only at hi; rw [listLenK_eq, filterMapK_eq, List.length_map] at hi; have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 4)).length := hi
                  rw [← l8_get3K_eq, l8_get3K_ofList3K_128 _ _ i (by rw [filterMapK_eq, List.length_map]; exact hi') (by have := List.length_filter_le (fun rd : RawDart => Nat.beq rd.flen 4) rawDarts; omega)]; simp only [filterMapK_eq, List.getElem_map]
                  obtain ⟨v, hv, htb⟩ := packListAuxK_get 7 _ (fun _ _ hp => (packD4Entry_spec hp).1) hpf4 i hi'
                  exact (packD4Entry_spec hv).2 _ htb
                · intro i hi; dsimp only at hi; rw [listLenK_eq] at hi; have hi' : i < rawDarts.length := hi
                  rw [← l8_get3K_eq, l8_get3K_ofList3K_128 _ _ i (by rw [mapK_eq, List.length_map]; exact hi') (by omega)]; simp only [mapK_eq, List.getElem_map]
                  obtain ⟨v, hv, htb⟩ := packListAuxK_get 7 _ (fun _ _ hp => (packDartEntry_spec hp).1) hdartP i hi'
                  exact (packDartEntry_spec hv).2 _ htb
                · intro i hi; dsimp only at hi; rw [listLenK_eq, filterMapK_eq, List.length_map] at hi; have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 5)).length := hi
                  rw [← l8_get3K_eq, l8_get3K_ofList3K_128 _ _ i (by rw [filterMapK_eq, List.length_map]; exact hi') (by have := List.length_filter_le (fun rd : RawDart => Nat.beq rd.flen 5) rawDarts; omega)]; simp only [filterMapK_eq, List.getElem_map]
                  obtain ⟨v, hv, htb⟩ := packListAuxK_get 4 _ (fun _ _ hp => (packD5Entry_spec hp).1) hpf5 i hi'
                  exact (packD5Entry_spec hv).2 _ htb
                · intro i hi; dsimp only at hi; rw [listLenK_eq, filterMapK_eq, List.length_map] at hi; have hi' : i < (rawDarts.filter (fun rd => Nat.beq rd.flen 6)).length := hi
                  rw [← l8_get3K_eq, l8_get3K_ofList3K_128 _ _ i (by rw [filterMapK_eq, List.length_map]; exact hi') (by have := List.length_filter_le (fun rd : RawDart => Nat.beq rd.flen 6) rawDarts; omega)]; simp only [filterMapK_eq, List.getElem_map]
                  obtain ⟨v, hv, htb⟩ := packListAuxK_get 4 _ (fun _ _ hp => (packD6Entry_spec hp).1) hpf6 i hi'
                  exact (packD6Entry_spec hv).2 _ htb
                · intro i hi; dsimp only at hi; rw [listLenK_eq] at hi
                  let elems := elementsGoFastK (flattenRevK fs.faces []) 0 []
                  let nE := listLenK elems; let nEd := (dedupEdgesAndIdxK rawDarts 0 0 0).2.1; let nF := listLenK fs.faces; let nD := listLenK rawDarts
                  let baseLn := nE; let baseRho := Nat.add baseLn nE; let baseYe := Nat.add baseRho nE
                  let baseSol := Nat.add baseYe nEd; let baseTau := Nat.add baseSol nF; let baseAz := Nat.add baseTau nF; let baseRh := Nat.add baseAz nD
                  have hni_len : i < (buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh elems 0).length := by rw [buildNodeInfosAuxK_len]; exact hi
                  rw [← l8_get2K_eq, l8_get2K_ofList2K _ _ i hni_len (by omega)]
                  have hns := buildNodeInfosAuxK_spec rawDarts baseLn baseRho baseAz baseRh elems 0 i hni_len; simp only [Nat.zero_add] at hns
                  obtain ⟨v, hv, htb⟩ := packListAuxK_get 7 _ (fun _ _ hp => (packNodeDartsK_spec hp).1) hnodeP i hi
                  have hvm := (packNodeDartsK_spec hv).2
                  refine ⟨hns.1, hns.2.1, hns.2.2.1, collectNodeDisK _ rawDarts, ⟨hvm.1, hvm.2.1, ?_, fun j hj => ?_⟩, hns.2.2.2.1, hns.2.2.2.2⟩
                  · rw [← hvm.2.2.1]; apply Nat.eq_of_testBit_eq; intro b
                    rw [nat_land_def, nat_land_def, Nat.testBit_and, Nat.testBit_and]
                    cases hb : (15 : Nat).testBit b with
                    | false => simp
                    | true =>
                      have hblt : b < 4 := by
                        by_cases h4 : b < 4
                        · exact h4
                        · rw [show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.testBit_two_pow_sub_one] at hb; simp at hb; omega
                      rw [Bool.and_true, Bool.and_true]
                      exact htb b (by omega)
                  · rw [← hvm.2.2.2 j hj]; apply Nat.eq_of_testBit_eq; intro b
                    rw [nat_land_def, nat_land_def, Nat.testBit_and, Nat.testBit_and]
                    cases hb : (127 : Nat).testBit b with
                    | false => simp
                    | true =>
                      have hblt : b < 7 := by
                        by_cases h7 : b < 7
                        · exact h7
                        · rw [show (127 : Nat) = 2 ^ 7 - 1 by decide, Nat.testBit_two_pow_sub_one] at hb; simp at hb; omega
                      rw [Bool.and_true, Bool.and_true]
                      have h1 := htb (4 + 7 * j + b) (by have hc := hvm.1; change (collectNodeDisK _ rawDarts).length ≤ 12 at hc; omega)
                      rw [nat_shr_def, Nat.testBit_shiftRight] at h1
                      simp only [nat_shr_def, Nat.testBit_shiftRight]
                      exact h1
                · intro i hi; dsimp only at hi; rw [listLenK_eq] at hi
                  let elems := elementsGoFastK (flattenRevK fs.faces []) 0 []
                  let nE := listLenK elems; let nEd := (dedupEdgesAndIdxK rawDarts 0 0 0).2.1; let nF := listLenK fs.faces; let nD := listLenK rawDarts
                  let baseLn := nE; let baseRho := Nat.add baseLn nE; let baseYe := Nat.add baseRho nE
                  let baseSol := Nat.add baseYe nEd; let baseTau := Nat.add baseSol nF; let baseAz := Nat.add baseTau nF; let baseRh := Nat.add baseAz nD
                  let oldMask := buildBoolMaskK fs.oldFlags 0 0
                  have hfi_len : i < (buildFaceInfosAuxK oldMask baseSol baseTau baseAz baseRh fs.faces 0 0).length := by rw [buildFaceInfosAuxK_len]; exact hi
                  rw [← l8_get2K_eq, l8_get2K_ofList2K _ _ i hfi_len (by omega)]
                  simpa only [Nat.zero_add] using (packFaceListAuxK_sound oldMask baseSol baseTau baseAz baseRh fs.faces 0 0 0 faceP (by simp) hfaceP).2 i hfi_len

end Kepler.Text.LP.DenseCore.Core
