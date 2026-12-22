/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Pure-Kernel Zero-Mathlib Soundness Equivalence Between `CheckerKernel` and `CheckerSpec`
  (`Kepler.Graphs.StaticCert.SoundKernel`).

  Proves `checkPackedStaticDagK_imp`:
    `checkPackedStaticDagK maxFace arch archDepth seeds root ps = true →`
    `checkPackedStaticDagSpec maxFace arch archDepth seeds root ps = true`
  with ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import LeanPool.Kepler.Graphs.StaticCert.CheckerKernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Bitwise & Arithmetic Bridges -/

theorem nat_shiftLeft_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b :=
  Nat.shiftLeft_eq a b

theorem nat_shiftRight_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

theorem nat_lor_assoc (a b c : Nat) : Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) :=
  Nat.or_assoc a b c

theorem pow2_16_eq_shift (n : Nat) : vertexMaskBit n = Nat.shiftLeft 1 n := by
  rw [nat_shiftLeft_eq, Nat.one_mul]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | k + 16 => rfl

theorem pow4v_eq_shift (n : Nat) : pow4v n = Nat.shiftLeft 1 (Nat.mul 4 n) := by
  rw [nat_shiftLeft_eq, Nat.one_mul]
  change pow4v n = 2 ^ (4 * n)
  rw [Nat.pow_mul]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
  | k + 17 => rfl

theorem pow16v_eq_shift (n : Nat) : pow16v n = Nat.shiftLeft 1 (Nat.mul 16 n) := by
  rw [nat_shiftLeft_eq, Nat.one_mul]
  change pow16v n = 2 ^ (16 * n)
  rw [Nat.pow_mul, show (2 ^ 16 : Nat) = 65536 from rfl]
  unfold pow16v
  split <;> rfl

theorem pow2_256_eq_shift (u v : Nat) :
    adjacencyPairBit u v = Nat.shiftLeft 1 (Nat.add (Nat.mul 16 u) v) := by
  unfold adjacencyPairBit
  rw [nat_shiftLeft_eq, Nat.one_mul]
  rfl

theorem land_shift_sub_one_eq_mod (x k : Nat) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 k) 1) = Nat.mod x (Nat.shiftLeft 1 k) := by
  rw [nat_shiftLeft_eq, Nat.one_mul]
  exact Nat.and_two_pow_sub_one_eq_mod x k

theorem shiftRight_eq_div_shift (x k : Nat) :
    Nat.shiftRight x k = Nat.div x (Nat.shiftLeft 1 k) := by
  rw [nat_shiftLeft_eq, Nat.one_mul]
  exact nat_shiftRight_eq x k

theorem shiftRight_1_eq_div2 (x : Nat) : Nat.shiftRight x 1 = Nat.div x 2 := shiftRight_eq_div_shift x 1
theorem shiftRight_2_eq_div4 (x : Nat) : Nat.shiftRight x 2 = Nat.div x 4 := shiftRight_eq_div_shift x 2
theorem shiftRight_3_eq_div8 (x : Nat) : Nat.shiftRight x 3 = Nat.div x 8 := shiftRight_eq_div_shift x 3
theorem shiftRight_4_eq_div16 (x : Nat) : Nat.shiftRight x 4 = Nat.div x 16 := shiftRight_eq_div_shift x 4
theorem shiftRight_6_eq_div64 (x : Nat) : Nat.shiftRight x 6 = Nat.div x 64 := shiftRight_eq_div_shift x 6
theorem shiftRight_8_eq_div256 (x : Nat) : Nat.shiftRight x 8 = Nat.div x 256 := shiftRight_eq_div_shift x 8
theorem shiftRight_13_eq_div8192 (x : Nat) : Nat.shiftRight x 13 = Nat.div x 8192 := shiftRight_eq_div_shift x 13
theorem shiftRight_21_eq_div (x : Nat) : Nat.shiftRight x 21 = Nat.div x 2097152 := shiftRight_eq_div_shift x 21
theorem shiftRight_32_eq_div (x : Nat) : Nat.shiftRight x 32 = Nat.div x 4294967296 := shiftRight_eq_div_shift x 32

theorem shiftLeft_eq_mul_shift (y k : Nat) :
    Nat.shiftLeft y k = Nat.mul y (Nat.shiftLeft 1 k) := by
  rw [nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul]; rfl

theorem land_1_eq_mod2 (x : Nat) : Nat.land x 1 = Nat.mod x 2 := Nat.and_two_pow_sub_one_eq_mod x 1
theorem land_3_eq_mod4 (x : Nat) : Nat.land x 3 = Nat.mod x 4 := Nat.and_two_pow_sub_one_eq_mod x 2
theorem land_7_eq_mod8 (x : Nat) : Nat.land x 7 = Nat.mod x 8 := Nat.and_two_pow_sub_one_eq_mod x 3
theorem land_15_eq_mod16 (x : Nat) : Nat.land x 15 = Nat.mod x 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem land_31_eq_mod32 (x : Nat) : Nat.land x 31 = Nat.mod x 32 := Nat.and_two_pow_sub_one_eq_mod x 5
theorem land_63_eq_mod64 (x : Nat) : Nat.land x 63 = Nat.mod x 64 := Nat.and_two_pow_sub_one_eq_mod x 6
theorem land_4095_eq_mod4096 (x : Nat) : Nat.land x 4095 = Nat.mod x 4096 := Nat.and_two_pow_sub_one_eq_mod x 12
theorem land_16383_eq_mod16384 (x : Nat) : Nat.land x 16383 = Nat.mod x 16384 := Nat.and_two_pow_sub_one_eq_mod x 14
theorem land_65535_eq_mod65536 (x : Nat) : Nat.land x 65535 = Nat.mod x 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
theorem land_1048575_eq_mod1048576 (x : Nat) : Nat.land x 1048575 = Nat.mod x 1048576 := Nat.and_two_pow_sub_one_eq_mod x 20
theorem land_4294967295_eq_mod (x : Nat) : Nat.land x 4294967295 = Nat.mod x 4294967296 := Nat.and_two_pow_sub_one_eq_mod x 32
theorem land_68719476735_eq_mod (x : Nat) : Nat.land x 68719476735 = Nat.mod x 68719476736 := Nat.and_two_pow_sub_one_eq_mod x 36
theorem land_274877906943_eq_mod (x : Nat) : Nat.land x 274877906943 = Nat.mod x 274877906944 := Nat.and_two_pow_sub_one_eq_mod x 38

theorem land_pow2_eq_zero_iff (mask x : Nat) :
    Nat.beq (Nat.land mask (Nat.shiftLeft 1 x)) 0 =
      !(Nat.beq (Nat.mod (Nat.div mask (Nat.shiftLeft 1 x)) 2) 1) := by
  rw [nat_shiftLeft_eq, Nat.one_mul]
  have h1 : (mask &&& 2 ^ x) = if mask.testBit x then 2 ^ x else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    cases hix : (x == i)
    · have hne : x ≠ i := fun h => by subst h; simp at hix
      cases htb : mask.testBit x <;> simp [hne]
    · have heq : x = i := Nat.eq_of_beq_eq_true hix
      subst heq
      cases htb : mask.testBit x <;> simp
  have hpos : 0 < 2 ^ x := Nat.two_pow_pos x
  have hbit : Nat.land mask (2 ^ x) = if Nat.beq ((mask / 2 ^ x) % 2) 1 then 2 ^ x else 0 := by
    change (mask &&& 2 ^ x) = _
    rw [h1, Nat.testBit_eq_decide_div_mod_eq]
    rfl
  change Nat.beq (Nat.land mask (2 ^ x)) 0 = !(Nat.beq ((mask / 2 ^ x) % 2) 1)
  rw [hbit]
  cases hm : Nat.beq ((mask / 2 ^ x) % 2) 1
  · rfl
  · change Nat.beq (2 ^ x) 0 = false
    cases h0 : Nat.beq (2 ^ x) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true h0; omega

theorem nat_ble_eq_not_blt (a b : Nat) : Nat.ble b a = !(Nat.blt a b) := by
  cases h1 : Nat.ble b a <;> cases h2 : Nat.blt a b
  · exfalso
    have : ¬ (b ≤ a) := fun h => by rw [Nat.ble_eq.mpr h] at h1; cases h1
    have : ¬ (a < b) := fun h => by rw [Nat.blt_eq.mpr h] at h2; cases h2
    omega
  · rfl
  · rfl
  · exfalso
    have := Nat.ble_eq.mp h1
    have := Nat.blt_eq.mp h2
    omega

theorem nat_ble_succ_eq_blt (a b : Nat) : Nat.ble (Nat.add a 1) b = Nat.blt a b := by
  change Nat.ble (a + 1) b = Nat.blt a b
  cases h1 : Nat.ble (a + 1) b <;> cases h2 : Nat.blt a b
  · rfl
  · exfalso
    have := Nat.blt_eq.mp h2
    have : Nat.ble (a + 1) b = true := Nat.ble_eq.mpr (by omega)
    rw [this] at h1; cases h1
  · exfalso
    have := Nat.ble_eq.mp h1
    have : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    rw [this] at h2; cases h2
  · rfl

theorem bool_rec_eq_ite {α : Type _} (b : Bool) (f t : α) :
    Bool.rec f t b = if b = true then t else f := by
  cases b <;> rfl

theorem bool_casesOn_eq_ite {α : Type _} (b : Bool) (f t : α) :
    Bool.casesOn b f t = if b = true then t else f := by
  cases b <;> rfl

/-! ## §2 Raw List, Tree, & Map Primitives -/

theorem listLenK_eq {α : Type} (xs : List α) (acc : Nat) :
    listLenK xs acc = listLenAux xs acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (acc + 1)

theorem natGetK_eq (xs : List Nat) (n : Nat) :
    natGetK xs n = natGet xs n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

theorem listGetOptK_eq {α : Type} (xs : List α) (n : Nat) :
    listGetOptK xs n = listGetOpt xs n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

theorem natContainsK_eq (x : Nat) (xs : List Nat) :
    natContainsK x xs = natContains x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hstep : natContainsK x (y :: ys) = Bool.rec (natContainsK x ys) true (Nat.beq x y) := rfl
    rw [hstep]
    unfold natContains
    cases Nat.beq x y
    · exact ih
    · rfl

theorem listEqNatK_eq (xs ys : List Nat) :
    listEqNatK xs ys = listEqNat xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hstep : listEqNatK (x :: xs) (y :: ys) = Bool.rec false (listEqNatK xs ys) (Nat.beq x y) := rfl
      rw [hstep]
      unfold listEqNat
      cases Nat.beq x y
      · rfl
      · exact ih ys

theorem appendK_eq {α : Type} (xs ys : List α) :
    appendK xs ys = appendFast xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem revAccK_eq {α : Type} (xs acc : List α) :
    revAccK xs acc = revAcc xs acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)

theorem revFastK_eq (xs : List Nat) : revFastK xs = revFast xs := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] => rfl
  | a :: b :: c :: d :: e :: f :: g :: rest =>
    exact revAccK_eq (a :: b :: c :: d :: e :: f :: g :: rest) []

theorem dropK_eq {α : Type} (n : Nat) (xs : List α) :
    dropK n xs = dropFast n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons _ xs => exact ih xs

theorem takeK_eq {α : Type} (n : Nat) (xs : List α) :
    takeK n xs = takeFast n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons x) (ih xs)

theorem eraseIdxK_eq {α : Type} (xs : List α) (n : Nat) :
    eraseIdxK xs n = eraseIdxFast xs n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => exact congrArg (List.cons x) (ih k)

theorem rotateFastK_eq (l : List Nat) (r : Nat) :
    rotateFastK l r = rotateFast l r := by
  cases l with
  | nil => rfl
  | cons _ _ =>
    unfold rotateFastK rotateFast
    simp only [listLenK_eq, appendK_eq, dropK_eq, takeK_eq, bool_casesOn_eq_ite]

theorem natMinK_eq (a b : Nat) : natMinK a b = natMin a b := by
  unfold natMinK natMin
  cases Nat.ble a b <;> rfl

theorem squanderFaceFastK_eq (k : Nat) : squanderFaceFastK k = squanderFaceFast k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl

theorem archGetAtK_eq (d : Nat) (t : ArchTree) (idx : Nat) :
    archGetAtK d t idx = t.getAt d idx := by
  induction d generalizing t idx with
  | zero => cases t <;> rfl
  | succ d ih =>
    cases t with
    | empty => rfl
    | leaf _ => rfl
    | node l r =>
      have hstep : archGetAtK (d + 1) (.node l r) idx =
          Bool.rec (archGetAtK d l idx) (archGetAtK d r (Nat.sub idx (Nat.shiftLeft 1 d)))
            (Nat.ble (Nat.shiftLeft 1 d) idx) := rfl
      rw [hstep]
      unfold ArchTree.getAt; dsimp only
      have hpow : Nat.shiftLeft 1 d = Nat.pow 2 d := by rw [nat_shiftLeft_eq, Nat.one_mul]; rfl
      rw [hpow, nat_ble_eq_not_blt]
      cases Nat.blt idx (Nat.pow 2 d)
      · exact ih r _
      · exact ih l _

theorem mapGetAuxK_eq (fuel : Nat) (m : StaticCertMap) (k : Nat) :
    mapGetAuxK fuel m k = m.getAux fuel k := by
  induction fuel generalizing m k with
  | zero => rfl
  | succ fuel ih =>
    cases m with
    | empty => rfl
    | node v l r =>
      have hstep : mapGetAuxK (fuel + 1) (.node v l r) k =
          Bool.rec
            (Bool.rec (mapGetAuxK fuel r (Nat.shiftRight (Nat.sub k 1) 1))
              (mapGetAuxK fuel l (Nat.shiftRight (Nat.sub k 1) 1))
              (Nat.beq (Nat.land k 1) 1))
            v (Nat.beq k 0) := rfl
      rw [hstep]
      unfold StaticCertMap.getAux
      rw [land_1_eq_mod2, shiftRight_eq_div_shift]
      cases Nat.beq k 0
      · cases Nat.beq (Nat.mod k 2) 1
        · exact ih r _
        · exact ih l _
      · rfl

theorem mapSetAuxK_eq (fuel : Nat) (m : StaticCertMap) (k : Nat) (P : PeelState) :
    mapSetAuxK fuel m k P = m.setAux fuel k P := by
  induction fuel generalizing m k with
  | zero => rfl
  | succ fuel ih =>
    cases m with
    | empty =>
      unfold mapSetAuxK StaticCertMap.setAux; dsimp only
      rw [land_1_eq_mod2, shiftRight_eq_div_shift]
      cases Nat.beq k 0
      · cases Nat.beq (Nat.mod k 2) 1
        · exact congrArg (StaticCertMap.node none .empty) (ih .empty _)
        · exact congrArg (fun x => StaticCertMap.node none x .empty) (ih .empty _)
      · rfl
    | node v l r =>
      unfold mapSetAuxK StaticCertMap.setAux; dsimp only
      rw [land_1_eq_mod2, shiftRight_eq_div_shift]
      cases Nat.beq k 0
      · cases Nat.beq (Nat.mod k 2) 1
        · exact congrArg (StaticCertMap.node v l) (ih r _)
        · exact congrArg (fun x => StaticCertMap.node v x r) (ih l _)
      · rfl

theorem mapOfListK_eq (xs : List (Nat × PeelState)) :
    mapOfListK xs = StaticCertMap.ofList xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    change mapSetAuxK 20 (mapOfListK rest) p.1 p.2 = (StaticCertMap.ofList rest).set p.1 p.2
    rw [ih, mapSetAuxK_eq]; rfl

theorem drainCommitsK_eq (st : List StaticDagFrame) (tbl : StaticCertMap) :
    drainCommitsK st tbl = drainCommits st tbl := by
  induction st generalizing tbl with
  | nil => rfl
  | cons fr rest ih =>
    cases fr with
    | todo P => rfl
    | commit slot P =>
      unfold drainCommitsK drainCommits; dsimp only
      rw [mapSetAuxK_eq]; exact ih _

/-! ## §3 Adjacency, Valid Specs, & Peel Application -/

theorem buildAdjGmpK_eq (fs : List (List Nat)) (m : Nat) :
    buildAdjGmpK fs m = buildAdjGmp fs m := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih =>
    match f with
    | [a, b, c] =>
      refine (ih _).trans ?_
      change buildAdjGmp fs _ = buildAdjGmp fs _
      congr 1; simp only [pow2_256_eq_shift, nat_lor_assoc]
    | [a, b, c, d] =>
      refine (ih _).trans ?_
      change buildAdjGmp fs _ = buildAdjGmp fs _
      congr 1; simp only [pow2_256_eq_shift, nat_lor_assoc]
    | [a, b, c, d, e] =>
      refine (ih _).trans ?_
      change buildAdjGmp fs _ = buildAdjGmp fs _
      congr 1; simp only [pow2_256_eq_shift, nat_lor_assoc]
    | [a, b, c, d, e, g] =>
      refine (ih _).trans ?_
      change buildAdjGmp fs _ = buildAdjGmp fs _
      congr 1; simp only [pow2_256_eq_shift, nat_lor_assoc]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      exact ih m

theorem hasEdgeGmpK_eq (adj u v : Nat) :
    hasEdgeGmpK adj u v = hasEdgeGmp adj u v := by
  unfold hasEdgeGmpK hasEdgeGmp Nat.testBit
  rw [Nat.and_comm 1 _]
  have hle : ((adj >>> (16 * u + v)) &&& 1) < 2 := by
    change Nat.land (Nat.shiftRight adj (16 * u + v)) 1 < 2
    rw [land_1_eq_mod2]; exact Nat.mod_lt _ (by decide)
  change Nat.beq ((adj >>> (16 * u + v)) &&& 1) 1 = (((adj >>> (16 * u + v)) &&& 1) != 0)
  generalize ((adj >>> (16 * u + v)) &&& 1) = b at hle ⊢
  match b with
  | 0 | 1 => rfl
  | _ + 2 => omega

theorem prependContactK_eq (c : Nat × Nat) (sps tail : List PeelSpec) :
    prependContactK c sps tail = prependContact c sps tail := by
  induction sps with
  | nil => rfl
  | cons sp sps ih => exact congrArg (List.cons _) ih

theorem closeLoopGmpK_eq (adj : Nat) (C : List Nat) (m lastCi count p : Nat) (acc : List PeelSpec) :
    closeLoopGmpK adj C m lastCi count p acc = closeLoopGmp adj C m lastCi count p acc := by
  induction count generalizing p acc with
  | zero => rfl
  | succ count ih =>
    have hstep : closeLoopGmpK adj C m lastCi (count + 1) p acc =
        Bool.casesOn (Nat.beq p 0)
          (⟨[], p⟩ :: closeLoopGmpK adj C m lastCi count (Nat.add p 1) acc)
          (Bool.casesOn (Nat.ble m (Nat.add lastCi 1))
            (Bool.casesOn (hasEdgeGmpK adj (natGetK C lastCi) (natGetK C 0))
              (⟨[], p⟩ :: closeLoopGmpK adj C m lastCi count (Nat.add p 1) acc)
              (closeLoopGmpK adj C m lastCi count (Nat.add p 1) acc))
            (⟨[], p⟩ :: closeLoopGmpK adj C m lastCi count (Nat.add p 1) acc)) := rfl
    rw [hstep]
    unfold closeLoopGmp; dsimp only
    rw [ih, natGetK_eq, natGetK_eq, hasEdgeGmpK_eq, nat_ble_eq_not_blt]
    cases Nat.beq p 0 <;> cases Nat.blt (lastCi + 1) m <;>
      cases hasEdgeGmp adj (natGet C lastCi) (natGet C 0) <;> rfl

theorem contPLoopGmpK_eq (adj : Nat) (C : List Nat) (lastCi nextCi curLen curFresh : Nat)
    (rec1 rec2 : Nat → Nat → Nat → List PeelSpec → List PeelSpec)
    (hrec : ∀ a b c d, rec1 a b c d = rec2 a b c d)
    (count p : Nat) (tail : List PeelSpec) :
    contPLoopGmpK adj C lastCi nextCi curLen curFresh rec1 count p tail =
      contPLoopGmp adj C lastCi nextCi curLen curFresh rec2 count p tail := by
  induction count generalizing p tail with
  | zero => rfl
  | succ count ih =>
    have hstep : contPLoopGmpK adj C lastCi nextCi curLen curFresh rec1 (count + 1) p tail =
        Bool.casesOn (Nat.beq p 0)
          (prependContactK (nextCi, p) (rec1 nextCi (Nat.add (Nat.add curLen p) 1) (Nat.add curFresh p) [])
            (contPLoopGmpK adj C lastCi nextCi curLen curFresh rec1 count (Nat.add p 1) tail))
          (Bool.casesOn (Nat.ble nextCi (Nat.add lastCi 1))
            (Bool.casesOn (hasEdgeGmpK adj (natGetK C lastCi) (natGetK C nextCi))
              (prependContactK (nextCi, 0) (rec1 nextCi (Nat.add curLen 1) curFresh [])
                (contPLoopGmpK adj C lastCi nextCi curLen curFresh rec1 count (Nat.add p 1) tail))
              (contPLoopGmpK adj C lastCi nextCi curLen curFresh rec1 count (Nat.add p 1) tail))
            (prependContactK (nextCi, 0) (rec1 nextCi (Nat.add curLen 1) curFresh [])
              (contPLoopGmpK adj C lastCi nextCi curLen curFresh rec1 count (Nat.add p 1) tail))) := rfl
    rw [hstep]
    unfold contPLoopGmp; dsimp only
    rw [ih, natGetK_eq, natGetK_eq, hasEdgeGmpK_eq, nat_ble_eq_not_blt, prependContactK_eq,
      prependContactK_eq, hrec, hrec]
    cases hp : Nat.beq p 0
    · rfl
    · have hp0 : p = 0 := Nat.eq_of_beq_eq_true hp
      subst hp0
      cases Nat.blt (lastCi + 1) nextCi <;>
        cases hasEdgeGmp adj (natGet C lastCi) (natGet C nextCi) <;> rfl

theorem contCiLoopGmpK_eq (adj : Nat) (C : List Nat) (lastCi curLen curFresh maxP2 : Nat)
    (rec1 rec2 : Nat → Nat → Nat → List PeelSpec → List PeelSpec)
    (hrec : ∀ a b c d, rec1 a b c d = rec2 a b c d)
    (count nextCi : Nat) (tail : List PeelSpec) :
    contCiLoopGmpK adj C lastCi curLen curFresh maxP2 rec1 count nextCi tail =
      contCiLoopGmp adj C lastCi curLen curFresh maxP2 rec2 count nextCi tail := by
  induction count generalizing nextCi tail with
  | zero => rfl
  | succ count ih =>
    have hstep : contCiLoopGmpK adj C lastCi curLen curFresh maxP2 rec1 (count + 1) nextCi tail =
        contPLoopGmpK adj C lastCi nextCi curLen curFresh rec1 (Nat.add maxP2 1) 0
          (contCiLoopGmpK adj C lastCi curLen curFresh maxP2 rec1 count (Nat.add nextCi 1) tail) := rfl
    rw [hstep]
    unfold contCiLoopGmp; dsimp only
    rw [ih, contPLoopGmpK_eq adj C lastCi nextCi curLen curFresh rec1 rec2 hrec]

theorem validSpecsGmpK_eq (maxFace maxVerts nv adj : Nat) (C : List Nat) (m fuel : Nat)
    (lastCi curLen curFresh : Nat) (tail : List PeelSpec) :
    validSpecsGmpK maxFace maxVerts nv adj C m fuel lastCi curLen curFresh tail =
      validSpecsGmp maxFace maxVerts nv adj C m fuel lastCi curLen curFresh tail := by
  induction fuel generalizing lastCi curLen curFresh tail with
  | zero => rfl
  | succ fuel ih =>
    let tail1K : List PeelSpec :=
      Bool.casesOn (Nat.ble (Nat.add curLen 1) maxFace) tail
        (Bool.casesOn (Nat.ble (Nat.add nv curFresh) maxVerts) tail
          (Bool.casesOn (Nat.ble m (Nat.add lastCi 1))
            (contCiLoopGmpK adj C lastCi curLen curFresh
              (natMinK (Nat.sub maxFace (Nat.add curLen 1)) (Nat.sub maxVerts (Nat.add nv curFresh)))
              (validSpecsGmpK maxFace maxVerts nv adj C m fuel)
              (Nat.sub m (Nat.add lastCi 1)) (Nat.add lastCi 1) tail)
            tail))
    have hstep : validSpecsGmpK maxFace maxVerts nv adj C m (fuel + 1) lastCi curLen curFresh tail =
        Bool.casesOn (Nat.ble curLen maxFace) tail1K
          (Bool.casesOn (Nat.ble (Nat.add nv curFresh) maxVerts) tail1K
            (let maxP := natMinK (Nat.sub maxFace curLen) (Nat.sub maxVerts (Nat.add nv curFresh))
             let minP := Bool.casesOn (Nat.ble 3 curLen) (Nat.sub 3 curLen) 0
             Bool.casesOn (Nat.ble minP maxP) tail1K
               (closeLoopGmpK adj C m lastCi (Nat.add (Nat.sub maxP minP) 1) minP tail1K))) := rfl
    rw [hstep]
    unfold validSpecsGmp; dsimp only
    have ht1 : tail1K =
        if (Nat.ble (curLen + 1) maxFace && Nat.ble (nv + curFresh) maxVerts && Nat.blt (lastCi + 1) m) = true then
          contCiLoopGmp adj C lastCi curLen curFresh
            (natMin (maxFace - (curLen + 1)) (maxVerts - (nv + curFresh)))
            (validSpecsGmp maxFace maxVerts nv adj C m fuel)
            (m - (lastCi + 1)) (lastCi + 1) tail
        else tail := by
      dsimp only [tail1K]
      rw [nat_ble_eq_not_blt (lastCi + 1) m, natMinK_eq,
        contCiLoopGmpK_eq adj C lastCi curLen curFresh _ _ _ ih]
      cases Nat.ble (curLen + 1) maxFace <;> cases Nat.ble (nv + curFresh) maxVerts <;>
        cases Nat.blt (lastCi + 1) m <;> rfl
    rw [ht1]
    generalize
      (if (Nat.ble (curLen + 1) maxFace && Nat.ble (nv + curFresh) maxVerts && Nat.blt (lastCi + 1) m) = true then
        contCiLoopGmp adj C lastCi curLen curFresh
          (natMin (maxFace - (curLen + 1)) (maxVerts - (nv + curFresh)))
          (validSpecsGmp maxFace maxVerts nv adj C m fuel) (m - (lastCi + 1)) (lastCi + 1) tail
      else tail) = t1
    rw [nat_ble_eq_not_blt curLen 3, natMinK_eq, closeLoopGmpK_eq]
    cases Nat.ble curLen maxFace <;> cases Nat.ble (nv + curFresh) maxVerts <;>
      cases Nat.blt curLen 3 <;>
      (simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, bool_rec_eq_ite]; try rfl)

theorem freshRangeK_eq (count start : Nat) :
    freshRangeK count start = freshRangeFastAux start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => exact congrArg (List.cons start) (ih (start + 1))

theorem freshRangeRevK_eq (count start : Nat) (acc : List Nat) :
    freshRangeRevK count start acc = freshRangeRevAux start count acc := by
  induction count generalizing start acc with
  | zero => rfl
  | succ count ih => exact ih (start + 1) (start :: acc)

theorem arcSliceK_eq (C : List Nat) (iStart iEnd : Nat) :
    arcSliceK C iStart iEnd = arcSliceFast C iStart iEnd := by
  cases C with
  | nil =>
    unfold arcSliceK arcSliceFast; dsimp only
    rw [takeK_eq, dropK_eq]; rfl
  | cons a tl =>
    unfold arcSliceK arcSliceFast; dsimp only
    rw [appendK_eq, takeK_eq, dropK_eq]; rfl

private theorem appendFast_nil {α : Type} (l : List α) : appendFast l [] = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem applyContactsK_eq (C : List Nat) (cs : List (Nat × Nat))
    (lastCi nextV : Nat) (faceAcc : List Nat) (holesAcc : List (List Nat)) :
    applyContactsK C cs lastCi nextV faceAcc holesAcc =
      applyContactsFast C cs lastCi nextV faceAcc holesAcc := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨nextCi, p⟩
    refine (ih _ _ _ _).trans ?_
    have hstep : applyContactsFast C ((nextCi, p) :: rest) lastCi nextV faceAcc holesAcc =
        applyContactsFast C rest nextCi (nextV + p)
          (appendFast (appendFast faceAcc (freshRangeFastAux nextV p)) [natGet C nextCi])
          (if (Nat.beq p 0 && Nat.beq nextCi (lastCi + 1)) = true then holesAcc
           else appendFast holesAcc [appendFast (arcSliceFast C lastCi nextCi) (freshRangeRevAux nextV p [])]) := rfl
    rw [hstep]
    simp only [freshRangeK_eq, appendK_eq, natGetK_eq, arcSliceK_eq, freshRangeRevK_eq]
    congr 1
    cases hp : Nat.beq p 0
    · rfl
    · have hp0 : p = 0 := Nat.eq_of_beq_eq_true hp
      subst hp0
      cases Nat.beq nextCi (lastCi + 1)
      · dsimp only [freshRangeRevAux]
        rw [appendFast_nil]; rfl
      · rfl

theorem applyPeelSpecFastCK_eq (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat) (sp : PeelSpec) :
    applyPeelSpecFastCK P C m holesRest c0 c1 sp =
      applyPeelSpecFastC P C m holesRest c0 c1 sp := by
  unfold applyPeelSpecFastCK applyPeelSpecFastC
  rw [applyContactsK_eq]
  cases applyContactsFast C sp.contacts 1 P.nv [c0, c1] [] with
  | mk lastCi r1 =>
    rcases r1 with ⟨nextV, faceAcc, holesAcc⟩
    dsimp only
    rw [freshRangeK_eq, appendK_eq, appendK_eq, appendK_eq, appendK_eq, appendK_eq,
      arcSliceK_eq, freshRangeRevK_eq]
    cases hp : Nat.beq sp.pClose 0
    · rfl
    · have hp0 : sp.pClose = 0 := Nat.eq_of_beq_eq_true hp
      rw [hp0]
      cases Nat.beq m (lastCi + 1)
      · dsimp only [freshRangeRevAux]
        rw [appendFast_nil]; rfl
      · rfl

/-! ## §4 Permutation, Rotation & Isomorphism Soundness -/

theorem natNodupMaskLtK_eq (bound : Nat) (xs : List Nat) (mask : Nat) :
    natNodupMaskLtK bound xs mask = natNodupMaskLt bound mask xs := by
  induction xs generalizing mask with
  | nil => rfl
  | cons x xs ih =>
    have hstep : natNodupMaskLtK bound (x :: xs) mask =
        Bool.casesOn (Nat.ble bound x)
          (Bool.casesOn (Nat.beq (Nat.land mask (Nat.shiftLeft 1 x)) 0) false
            (natNodupMaskLtK bound xs (Nat.add mask (Nat.shiftLeft 1 x))))
          false := rfl
    rw [hstep]
    unfold natNodupMaskLt; dsimp only
    rw [pow2_16_eq_shift, land_pow2_eq_zero_iff]
    cases Nat.ble bound x
    · cases Nat.beq (Nat.mod (Nat.div mask (Nat.shiftLeft 1 x)) 2) 1
      · exact ih _
      · rfl
    · rfl

theorem isPermOfRangeK_eq (xs : List Nat) (n : Nat) :
    isPermOfRangeK xs n = isPermOfRange xs n := by
  unfold isPermOfRangeK isPermOfRange
  rw [listLenK_eq, natNodupMaskLtK_eq]
  cases Nat.beq (listLenAux xs 0) n <;> rfl

theorem listNodupNatK_eq (xs : List Nat) :
    listNodupNatK xs = listNodupNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hstep : listNodupNatK (x :: xs) = Bool.casesOn (natContainsK x xs) (listNodupNatK xs) false := rfl
    rw [hstep]
    unfold listNodupNat; dsimp only
    rw [natContainsK_eq, ih]
    cases natContains x xs <;> rfl

theorem permBitsGetK_eq (permBits v : Nat) :
    permBitsGetK permBits v = permBitsGet permBits v := by
  unfold permBitsGetK permBitsGet
  rw [pow4v_eq_shift, shiftRight_eq_div_shift, land_15_eq_mod16]

theorem isPermBitsK_eq (bound n mask code : Nat) :
    isPermBitsK bound n mask code = isPermBitsAux bound mask n code := by
  induction n generalizing mask code with
  | zero => rfl
  | succ n ih =>
    have hstep : isPermBitsK bound (n + 1) mask code =
        Bool.casesOn (Nat.ble bound (Nat.land code 15))
          (Bool.casesOn (Nat.beq (Nat.land mask (Nat.shiftLeft 1 (Nat.land code 15))) 0) false
            (isPermBitsK bound n (Nat.add mask (Nat.shiftLeft 1 (Nat.land code 15))) (Nat.shiftRight code 4)))
          false := rfl
    rw [hstep]
    unfold isPermBitsAux; dsimp only
    rw [land_15_eq_mod16, pow2_16_eq_shift, land_pow2_eq_zero_iff, shiftRight_eq_div_shift]
    cases Nat.ble bound (Nat.mod code 16)
    · cases Nat.beq (Nat.mod (Nat.div mask (Nat.shiftLeft 1 (Nat.mod code 16))) 2) 1
      · exact ih _ _
      · rfl
    · rfl

theorem mapPermBitsRecK_eq (permBits : Nat) (vs : List Nat) :
    mapPermBitsRecK permBits vs = mapPermBits permBits vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    match vs with
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
      simp [mapPermBitsRecK, mapPermBits, permBitsGetK_eq]
    | b :: c :: d :: e :: g :: h :: rest =>
      unfold mapPermBitsRecK mapPermBits; dsimp only
      rw [permBitsGetK_eq]; exact congrArg (List.cons _) ih

theorem mapPermBitsK_eq (permBits : Nat) (xs : List Nat) :
    mapPermBitsK permBits xs = mapPermBits permBits xs := by
  match xs with
  | [] => rfl
  | [a] => exact mapPermBitsRecK_eq permBits [a]
  | [a, b] => exact mapPermBitsRecK_eq permBits [a, b]
  | [a, b, c] => simp [mapPermBitsK, mapPermBits, permBitsGetK_eq]
  | [a, b, c, d] => simp [mapPermBitsK, mapPermBits, permBitsGetK_eq]
  | [a, b, c, d, e] => simp [mapPermBitsK, mapPermBits, permBitsGetK_eq]
  | [a, b, c, d, e, g] => simp [mapPermBitsK, mapPermBits, permBitsGetK_eq]
  | a :: b :: c :: d :: e :: g :: h :: rest =>
    exact mapPermBitsRecK_eq permBits (a :: b :: c :: d :: e :: g :: h :: rest)

theorem mapNatGetK_eq (perm vs : List Nat) :
    mapNatGetK perm vs = mapNatGet perm vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change natGetK perm v :: mapNatGetK perm vs = _
    unfold mapNatGet
    rw [natGetK_eq, ih]

private theorem appendFast_eq_append {α : Type} (xs ys : List α) :
    appendFast xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem takeFast_eq_take {α : Type} (n : Nat) (xs : List α) :
    takeFast n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons x) (ih xs)

private theorem listLenAux_eq_add {α : Type} (xs : List α) (acc : Nat) :
    listLenAux xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [listLenAux]
  | cons _ xs ih => simp only [listLenAux, ih, List.length_cons]; omega

private theorem rotListFast_eq_drop_take (k : Nat) (b : List Nat) (hk : k ≤ b.length) :
    rotListFast k b = b.drop k ++ b.take k := by
  induction k generalizing b with
  | zero => simp [rotListFast]
  | succ k ih =>
    cases b with
    | nil => simp at hk
    | cons x xs =>
      simp only [List.length_cons] at hk
      simp only [rotListFast, appendFast_eq_append]
      rw [ih (xs ++ [x]) (by simp; omega)]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      simp [List.append_assoc]

private theorem rotFast_eq_drop_take (k : Nat) (b : List Nat) (hk : k < b.length) :
    rotFast k b = b.drop k ++ b.take k := by
  match k, b with
  | 0, _ => simp [rotFast]
  | 1, [_, _, _] | 2, [_, _, _] => rfl
  | 1, [_, _, _, _] | 2, [_, _, _, _] | 3, [_, _, _, _] => rfl
  | 1, [_, _, _, _, _] | 2, [_, _, _, _, _] | 3, [_, _, _, _, _] | 4, [_, _, _, _, _] => rfl
  | 1, [_, _, _, _, _, _] | 2, [_, _, _, _, _, _] | 3, [_, _, _, _, _, _]
  | 4, [_, _, _, _, _, _] | 5, [_, _, _, _, _, _] => rfl
  | k + 1, [] => simp at hk
  | k + 1, [_] => simp at hk
  | k + 1, [a, b] =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 => exact rotListFast_eq_drop_take _ [a, b] (Nat.le_of_lt hk)
  | k + 3, [_, _, _] => simp at hk; omega
  | k + 4, [_, _, _, _] => simp at hk; omega
  | k + 5, [_, _, _, _, _] => simp at hk; omega
  | k + 6, [_, _, _, _, _, _] => simp at hk; omega
  | k + 1, a :: b :: c :: d :: e :: f :: g :: rest =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
      exact rotListFast_eq_drop_take _ (a :: b :: c :: d :: e :: f :: g :: rest) (Nat.le_of_lt hk)

private theorem isRotEqAux_of_exists (a b : List Nat) (fuel : Nat)
    (h : ∃ j < fuel, listEqNat a (rotFast j b) = true) :
    isRotEqAux a b fuel = true := by
  induction fuel with
  | zero => obtain ⟨j, hj, _⟩ := h; omega
  | succ fuel ih =>
    obtain ⟨j, hj, heq⟩ := h
    unfold isRotEqAux
    cases hc : listEqNat a (rotFast fuel b)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : j ≠ fuel := fun hje => by subst hje; rw [heq] at hc; cases hc
      exact ih ⟨j, by omega, heq⟩
    · rfl

private theorem isRotEqScanK_imp (a0 : Nat) (a b suf : List Nat) (k : Nat)
    (hsuf : suf = b.drop k)
    (h : isRotEqScanK a0 a b suf k = true) :
    ∃ j < b.length, listEqNat a (b.drop j ++ b.take j) = true := by
  induction suf generalizing k with
  | nil => cases h
  | cons x suf' ih =>
    have hklt : k < b.length :=
      match Nat.lt_or_ge k b.length with
      | .inl hlt => hlt
      | .inr hge => by
        have hnil := List.drop_eq_nil_of_le hge
        rw [hnil] at hsuf; cases hsuf
    have hsuf' : suf' = b.drop (k + 1) := by
      have hdrop : b.drop k = b[k]'hklt :: b.drop (k + 1) := List.drop_eq_getElem_cons hklt
      rw [hdrop] at hsuf
      exact (List.cons.inj hsuf).2
    unfold isRotEqScanK at h; dsimp only at h
    cases ha : Nat.beq a0 x
    · rw [ha] at h; exact ih (k + 1) hsuf' h
    · rw [ha] at h
      cases heq : listEqNatK a (appendK (x :: suf') (takeK k b))
      · rw [heq] at h; exact ih (k + 1) hsuf' h
      · rw [listEqNatK_eq, appendK_eq, appendFast_eq_append, takeK_eq, takeFast_eq_take, hsuf] at heq
        exact ⟨k, hklt, heq⟩

theorem isRotEqK_imp (a b : List Nat) (h : isRotEqK a b = true) : isRotEq a b = true := by
  cases a with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons a0 as =>
    unfold isRotEqK at h; dsimp only at h
    rw [listLenK_eq, listLenK_eq] at h
    cases hlen : Nat.beq (listLenAux (a0 :: as) 0) (listLenAux b 0)
    · rw [hlen] at h; cases h
    · rw [hlen] at h
      obtain ⟨j, hj, hrot⟩ := isRotEqScanK_imp a0 (a0 :: as) b b 0 rfl h
      unfold isRotEq; dsimp only
      rw [ite_eq_left hlen]
      have hlen_eq : (a0 :: as).length = b.length := by
        have := Nat.eq_of_beq_eq_true hlen
        rw [listLenAux_eq_add, listLenAux_eq_add] at this
        omega
      have hne0 : Nat.beq (listLenAux (a0 :: as) 0) 0 = false := by
        rw [listLenAux_eq_add]; change Nat.beq (as.length + 1) 0 = false; rfl
      rw [ite_eq_right (by rw [hne0]; decide)]
      refine isRotEqAux_of_exists (a0 :: as) b (listLenAux (a0 :: as) 0) ⟨j, ?_, ?_⟩
      · rw [listLenAux_eq_add]; omega
      · rw [rotFast_eq_drop_take j b hj]; exact hrot

private theorem listEqNat_refl (l : List Nat) : listEqNat l l = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold listEqNat
    rw [Nat.beq_refl]; exact ih

theorem isRotEqFastK_imp_isRotEqFast (a b : List Nat) (h : isRotEqFastK a b = true) :
    isRotEqFast a b = true := by
  match a with
  | [] => exact isRotEqK_imp [] b h
  | [x] => exact isRotEqK_imp [x] b h
  | [x, y] => exact isRotEqK_imp [x, y] b h
  | a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    exact isRotEqK_imp (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) b h
  | [a1, a2, a3] =>
    match b with
    | [b1, b2, b3] =>
      unfold isRotEqFastK isRotEq3K at h; dsimp only at h; simp only [bool_rec_eq_ite] at h; unfold isRotEqFast
      cases h11 : Nat.beq a1 b1
      · rw [h11] at h; cases h12 : Nat.beq a1 b2
        · rw [h12] at h; cases h13 : Nat.beq a1 b3
          · rw [h13] at h; cases h
          · rw [h13] at h; cases Nat.beq a2 b1 <;> cases Nat.beq a3 b2 <;> simp_all
        · rw [h12] at h; cases Nat.beq a2 b3 <;> cases Nat.beq a3 b1 <;> simp_all
      · rw [h11] at h; cases Nat.beq a2 b2 <;> cases Nat.beq a3 b3 <;> simp_all
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases h
  | [a1, a2, a3, a4] =>
    match b with
    | [b1, b2, b3, b4] =>
      unfold isRotEqFastK isRotEq4K at h; dsimp only at h; simp only [bool_rec_eq_ite] at h; unfold isRotEqFast
      cases h11 : Nat.beq a1 b1
      · rw [h11] at h; cases h12 : Nat.beq a1 b2
        · rw [h12] at h; cases h13 : Nat.beq a1 b3
          · rw [h13] at h; cases h14 : Nat.beq a1 b4
            · rw [h14] at h; cases h
            · rw [h14] at h; cases Nat.beq a2 b1 <;> cases Nat.beq a3 b2 <;>
                cases Nat.beq a4 b3 <;> simp_all
          · rw [h13] at h; cases Nat.beq a2 b4 <;> cases Nat.beq a3 b1 <;>
              cases Nat.beq a4 b2 <;> simp_all
        · rw [h12] at h; cases Nat.beq a2 b3 <;> cases Nat.beq a3 b4 <;>
            cases Nat.beq a4 b1 <;> simp_all
      · rw [h11] at h; cases Nat.beq a2 b2 <;> cases Nat.beq a3 b3 <;>
          cases Nat.beq a4 b4 <;> simp_all
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases h
  | [a1, a2, a3, a4, a5] =>
    match b with
    | [b1, b2, b3, b4, b5] =>
      unfold isRotEqFastK isRotEq5K at h; dsimp only at h; simp only [bool_rec_eq_ite] at h; unfold isRotEqFast
      cases h11 : Nat.beq a1 b1
      · rw [h11] at h; cases h12 : Nat.beq a1 b2
        · rw [h12] at h; cases h13 : Nat.beq a1 b3
          · rw [h13] at h; cases h14 : Nat.beq a1 b4
            · rw [h14] at h; cases h15 : Nat.beq a1 b5
              · rw [h15] at h; cases h
              · rw [h15] at h; cases Nat.beq a2 b1 <;> cases Nat.beq a3 b2 <;>
                  cases Nat.beq a4 b3 <;> cases Nat.beq a5 b4 <;> simp_all
            · rw [h14] at h; cases Nat.beq a2 b5 <;> cases Nat.beq a3 b1 <;>
                cases Nat.beq a4 b2 <;> cases Nat.beq a5 b3 <;> simp_all
          · rw [h13] at h; cases Nat.beq a2 b4 <;> cases Nat.beq a3 b5 <;>
              cases Nat.beq a4 b1 <;> cases Nat.beq a5 b2 <;> simp_all
        · rw [h12] at h; cases Nat.beq a2 b3 <;> cases Nat.beq a3 b4 <;>
            cases Nat.beq a4 b5 <;> cases Nat.beq a5 b1 <;> simp_all
      · rw [h11] at h; cases Nat.beq a2 b2 <;> cases Nat.beq a3 b3 <;>
          cases Nat.beq a4 b4 <;> cases Nat.beq a5 b5 <;> simp_all
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h
  | [a1, a2, a3, a4, a5, a6] =>
    match b with
    | [b1, b2, b3, b4, b5, b6] =>
      unfold isRotEqFastK isRotEq6K at h; dsimp only at h; simp only [bool_rec_eq_ite] at h; unfold isRotEqFast
      cases h11 : Nat.beq a1 b1
      · rw [h11] at h; cases h12 : Nat.beq a1 b2
        · rw [h12] at h; cases h13 : Nat.beq a1 b3
          · rw [h13] at h; cases h14 : Nat.beq a1 b4
            · rw [h14] at h; cases h15 : Nat.beq a1 b5
              · rw [h15] at h; cases h16 : Nat.beq a1 b6
                · rw [h16] at h; cases h
                · rw [h16] at h; cases Nat.beq a2 b1 <;> cases Nat.beq a3 b2 <;>
                    cases Nat.beq a4 b3 <;> cases Nat.beq a5 b4 <;> cases Nat.beq a6 b5 <;> simp_all
              · rw [h15] at h; cases Nat.beq a2 b6 <;> cases Nat.beq a3 b1 <;>
                  cases Nat.beq a4 b2 <;> cases Nat.beq a5 b3 <;> cases Nat.beq a6 b4 <;> simp_all
            · rw [h14] at h; cases Nat.beq a2 b5 <;> cases Nat.beq a3 b6 <;>
                cases Nat.beq a4 b1 <;> cases Nat.beq a5 b2 <;> cases Nat.beq a6 b3 <;> simp_all
          · rw [h13] at h; cases Nat.beq a2 b4 <;> cases Nat.beq a3 b5 <;>
              cases Nat.beq a4 b6 <;> cases Nat.beq a5 b1 <;> cases Nat.beq a6 b2 <;> simp_all
        · rw [h12] at h; cases Nat.beq a2 b3 <;> cases Nat.beq a3 b4 <;>
            cases Nat.beq a4 b5 <;> cases Nat.beq a5 b6 <;> cases Nat.beq a6 b1 <;> simp_all
      · rw [h11] at h; cases Nat.beq a2 b2 <;> cases Nat.beq a3 b3 <;>
          cases Nat.beq a4 b4 <;> cases Nat.beq a5 b5 <;> cases Nat.beq a6 b6 <;> simp_all
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h

theorem isRotEqFast_imp_isRotEq (a b : List Nat) (h : isRotEqFast a b = true) :
    isRotEq a b = true := by
  match a, b with
  | [a1, a2, a3], [b1, b2, b3] =>
    unfold isRotEqFast at h; unfold isRotEq
    simp only [listLenAux, Nat.zero_add, Nat.beq_refl, ↓reduceIte]
    have hne : Nat.beq 3 0 = false := rfl
    rw [ite_eq_right (by rw [hne]; decide)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact isRotEqAux_of_exists _ _ 3 ⟨0, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 3 ⟨1, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 3 ⟨2, by omega, listEqNat_refl _⟩
  | [a1, a2, a3, a4], [b1, b2, b3, b4] =>
    unfold isRotEqFast at h; unfold isRotEq
    simp only [listLenAux, Nat.zero_add, Nat.beq_refl, ↓reduceIte]
    have hne : Nat.beq 4 0 = false := rfl
    rw [ite_eq_right (by rw [hne]; decide)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    · exact isRotEqAux_of_exists _ _ 4 ⟨0, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 4 ⟨1, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 4 ⟨2, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 4 ⟨3, by omega, listEqNat_refl _⟩
  | [a1, a2, a3, a4, a5], [b1, b2, b3, b4, b5] =>
    unfold isRotEqFast at h; unfold isRotEq
    simp only [listLenAux, Nat.zero_add, Nat.beq_refl, ↓reduceIte]
    have hne : Nat.beq 5 0 = false := rfl
    rw [ite_eq_right (by rw [hne]; decide)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with (((⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) |
        ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · exact isRotEqAux_of_exists _ _ 5 ⟨0, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 5 ⟨1, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 5 ⟨2, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 5 ⟨3, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 5 ⟨4, by omega, listEqNat_refl _⟩
  | [a1, a2, a3, a4, a5, a6], [b1, b2, b3, b4, b5, b6] =>
    unfold isRotEqFast at h; unfold isRotEq
    simp only [listLenAux, Nat.zero_add, Nat.beq_refl, ↓reduceIte]
    have hne : Nat.beq 6 0 = false := rfl
    rw [ite_eq_right (by rw [hne]; decide)]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ((((⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩) |
        ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩) |
        ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · exact isRotEqAux_of_exists _ _ 6 ⟨0, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 6 ⟨1, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 6 ⟨2, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 6 ⟨3, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 6 ⟨4, by omega, listEqNat_refl _⟩
    · exact isRotEqAux_of_exists _ _ 6 ⟨5, by omega, listEqNat_refl _⟩
  | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact h
  | [_, _, _], [] | [_, _, _], [_] | [_, _, _], [_, _] | [_, _, _], _ :: _ :: _ :: _ :: _ => exact h
  | [_, _, _, _], [] | [_, _, _, _], [_] | [_, _, _, _], [_, _] | [_, _, _, _], [_, _, _]
  | [_, _, _, _], _ :: _ :: _ :: _ :: _ :: _ => exact h
  | [_, _, _, _, _], [] | [_, _, _, _, _], [_] | [_, _, _, _, _], [_, _]
  | [_, _, _, _, _], [_, _, _] | [_, _, _, _, _], [_, _, _, _]
  | [_, _, _, _, _], _ :: _ :: _ :: _ :: _ :: _ :: _ => exact h
  | [_, _, _, _, _, _], [] | [_, _, _, _, _, _], [_] | [_, _, _, _, _, _], [_, _]
  | [_, _, _, _, _, _], [_, _, _] | [_, _, _, _, _, _], [_, _, _, _]
  | [_, _, _, _, _, _], [_, _, _, _, _]
  | [_, _, _, _, _, _], _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => exact h

theorem checkFacesMapBitsK_imp (permBits : Nat) (fs₂ : List (List Nat)) (mir : Bool)
    (fs₁ : List (List Nat)) (idxs : List Nat)
    (h : checkFacesMapBitsK permBits fs₂ mir fs₁ idxs = true) :
    checkFacesMapBits permBits fs₂ mir fs₁ idxs = true := by
  induction fs₁ generalizing idxs with
  | nil =>
    cases idxs with
    | nil => rfl
    | cons _ _ => cases h
  | cons f₁ rest₁ ih =>
    cases idxs with
    | nil => cases h
    | cons idx restIdx =>
      change Option.casesOn (listGetOptK fs₂ idx) false
          (fun f₂ => Bool.casesOn (isRotEqFastK (mapPermBitsK permBits f₁) (Bool.casesOn mir f₂ (revFastK f₂)))
            false (checkFacesMapBitsK permBits fs₂ mir rest₁ restIdx)) = true at h
      rw [listGetOptK_eq] at h
      unfold checkFacesMapBits
      cases hget : listGetOpt fs₂ idx with
      | none => rw [hget] at h; cases h
      | some f₂ =>
        rw [hget] at h; dsimp only at h ⊢
        rw [revFastK_eq, mapPermBitsK_eq, bool_rec_eq_ite mir] at h
        cases hrot : isRotEqFastK (mapPermBits permBits f₁) (if mir = true then revFast f₂ else f₂)
        · rw [hrot] at h; cases h
        · rw [hrot] at h
          rw [ite_eq_left (isRotEqFastK_imp_isRotEqFast _ _ hrot)]
          exact ih restIdx h

theorem checkPeelIsoBitsK_imp (P₁ P₂ : PeelState) (permBits : Nat) (fmF fmH : List Nat) (mir : Bool)
    (h : checkPeelIsoBitsK P₁ P₂ permBits fmF fmH mir = true) :
    checkPeelIsoBits P₁ P₂ permBits fmF fmH mir = true := by
  unfold checkPeelIsoBitsK at h; unfold checkPeelIsoBits; dsimp only at h ⊢
  rw [isPermBitsK_eq, listLenK_eq, listLenK_eq, isPermOfRangeK_eq,
      listLenK_eq, listLenK_eq, isPermOfRangeK_eq] at h
  cases h1 : Nat.beq P₁.nv P₂.nv
  · rw [h1] at h; cases h
  · rw [h1] at h; cases h2 : isPermBitsAux P₁.nv 0 P₁.nv permBits
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h3 : Nat.beq (listLenAux P₁.finals 0) (listLenAux P₂.finals 0)
      · rw [h3] at h; cases h
      · rw [h3] at h; cases h4 : isPermOfRange fmF (listLenAux P₁.finals 0)
        · rw [h4] at h; cases h
        · rw [h4] at h; cases h5 : Nat.beq (listLenAux P₁.holes 0) (listLenAux P₂.holes 0)
          · rw [h5] at h; cases h
          · rw [h5] at h; cases h6 : isPermOfRange fmH (listLenAux P₁.holes 0)
            · rw [h6] at h; cases h
            · rw [h6] at h; cases h7 : checkFacesMapBitsK permBits P₂.finals mir P₁.finals fmF
              · rw [h7] at h; cases h
              · rw [h7] at h
                simp only [checkFacesMapBitsK_imp _ _ _ _ _ h7,
                  checkFacesMapBitsK_imp _ _ _ _ _ h, Bool.and_self]

theorem checkFacesMapK_imp (perm : List Nat) (fs₂ : List (List Nat)) (mir : Bool)
    (fs₁ : List (List Nat)) (idxs : List Nat)
    (h : checkFacesMapK perm fs₂ mir fs₁ idxs = true) :
    checkFacesMap perm fs₂ mir fs₁ idxs = true := by
  induction fs₁ generalizing idxs with
  | nil =>
    cases idxs with
    | nil => rfl
    | cons _ _ => cases h
  | cons f₁ rest₁ ih =>
    cases idxs with
    | nil => cases h
    | cons idx restIdx =>
      change Option.casesOn (listGetOptK fs₂ idx) false
          (fun f₂ => Bool.casesOn (isRotEqFastK (mapNatGetK perm f₁) (Bool.casesOn mir f₂ (revFastK f₂)))
            false (checkFacesMapK perm fs₂ mir rest₁ restIdx)) = true at h
      rw [listGetOptK_eq] at h
      unfold checkFacesMap
      cases hget : listGetOpt fs₂ idx with
      | none => rw [hget] at h; cases h
      | some f₂ =>
        rw [hget] at h; dsimp only at h ⊢
        rw [revFastK_eq, mapNatGetK_eq, bool_rec_eq_ite mir] at h
        cases hrot : isRotEqFastK (mapNatGet perm f₁) (if mir = true then revFast f₂ else f₂)
        · rw [hrot] at h; cases h
        · rw [hrot] at h
          rw [ite_eq_left (isRotEqFast_imp_isRotEq _ _ (isRotEqFastK_imp_isRotEqFast _ _ hrot))]
          exact ih restIdx h

theorem checkArchLeafK_imp (arch : ArchTree) (archDepth : Nat) (P : PeelState)
    (archIdx : Nat) (perm fmF : List Nat) (mir : Bool)
    (h : checkArchLeafK arch archDepth P archIdx perm fmF mir = true) :
    checkArchLeaf arch archDepth P archIdx perm fmF mir = true := by
  unfold checkArchLeafK at h; unfold checkArchLeaf
  cases hholes : P.holes with
  | cons _ _ => rw [hholes] at h; cases h
  | nil =>
    rw [hholes] at h; dsimp only at h ⊢
    rw [archGetAtK_eq] at h
    cases hget : arch.getAt archDepth archIdx with
    | none => rw [hget] at h; cases h
    | some a =>
      rw [hget] at h; dsimp only at h ⊢
      rw [listLenK_eq, listNodupNatK_eq, listLenK_eq, listLenK_eq, isPermOfRangeK_eq] at h
      cases h1 : Nat.beq (listLenAux perm 0) P.nv
      · rw [h1] at h; cases h
      · rw [h1] at h; cases h2 : listNodupNat perm
        · rw [h2] at h; cases h
        · rw [h2] at h; cases h3 : Nat.beq (listLenAux P.finals 0) (listLenAux a 0)
          · rw [h3] at h; cases h
          · rw [h3] at h; cases h4 : isPermOfRange fmF (listLenAux P.finals 0)
            · rw [h4] at h; cases h
            · rw [h4] at h
              simp only [checkFacesMapK_imp _ _ _ _ _ h, Bool.and_self]

/-! ## §5 Shared Unboxed Scans & Unpackers -/

theorem vCountHolesAuxK_eq (v : Nat) (hs : List (List Nat)) (acc : Nat) :
    vCountHolesAuxK v hs acc = vCountHolesAux v hs acc := by
  induction hs generalizing acc with
  | nil => rfl
  | cons h hs ih =>
    match h with
    | [a, b, c] =>
      unfold vCountHolesAuxK vCountHolesAux; dsimp only
      cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;> exact ih _
    | [a, b, c, d] =>
      unfold vCountHolesAuxK vCountHolesAux; dsimp only
      cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;>
        cases Nat.beq v d <;> exact ih _
    | [a, b, c, d, e] =>
      unfold vCountHolesAuxK vCountHolesAux; dsimp only
      cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;>
        cases Nat.beq v d <;> cases Nat.beq v e <;> exact ih _
    | [a, b, c, d, e, g] =>
      unfold vCountHolesAuxK vCountHolesAux; dsimp only
      cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;>
        cases Nat.beq v d <;> cases Nat.beq v e <;> cases Nat.beq v g <;> exact ih _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      unfold vCountHolesAuxK vCountHolesAux; dsimp only
      rw [natContainsK_eq]; cases natContains v _ <;> exact ih _

theorem faceSqSumAuxK_eq (fs : List (List Nat)) (acc : Nat) :
    faceSqSumAuxK fs acc = faceSqSumAux fs acc := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    match f with
    | [_, _, _] => exact ih acc
    | [_, _, _, _] => exact ih (acc + 2058)
    | [_, _, _, _, _] => exact ih (acc + 4819)
    | [_, _, _, _, _, _] => exact ih (acc + 7120)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      unfold faceSqSumAuxK faceSqSumAux; dsimp only
      rw [listLenK_eq, squanderFaceFastK_eq]; exact ih _

theorem singleVScanFinalsK_eq (v : Nat) (fs : List (List Nat)) (fsq t q r5 r6 : Nat) :
    let r := singleVScanFinalsK v fs fsq t q r5 r6
    (r.1, (⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩ : VCountP)) =
      singleVScanFinals v fs fsq t q r5 r6 := by
  induction fs generalizing fsq t q r5 r6 with
  | nil => rfl
  | cons f fs ih =>
    match f with
    | [a, b, c] =>
      dsimp only [singleVScanFinalsK, singleVScanFinals]
      cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;> exact ih _ _ _ _ _
    | [a, b, c, d] =>
      dsimp only [singleVScanFinalsK, singleVScanFinals]
      cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;>
        cases Nat.beq v d <;> exact ih _ _ _ _ _
    | [a, b, c, d, e] =>
      dsimp only [singleVScanFinalsK, singleVScanFinals]
      cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;>
        cases Nat.beq v d <;> cases Nat.beq v e <;> exact ih _ _ _ _ _
    | [a, b, c, d, e, g] =>
      dsimp only [singleVScanFinalsK, singleVScanFinals]
      cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;>
        cases Nat.beq v d <;> cases Nat.beq v e <;> cases Nat.beq v g <;> exact ih _ _ _ _ _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [singleVScanFinalsK, singleVScanFinals]
      rw [listLenK_eq, squanderFaceFastK_eq, natContainsK_eq]
      cases natContains v _
      · exact ih _ _ _ _ _
      · match listLenAux _ 0 with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => exact ih _ _ _ _ _

theorem twoVScanFinalsK_eq (u v : Nat) (fs : List (List Nat))
    (fsq tu qu r5u r6u tv qv r5v r6v : Nat) :
    let r := twoVScanFinalsK u v fs fsq tu qu r5u r6u tv qv r5v r6v
    (r.1, (⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩ : VCountP),
          (⟨r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩ : VCountP)) =
      twoVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v := by
  induction fs generalizing fsq tu qu r5u r6u tv qv r5v r6v with
  | nil => rfl
  | cons f fs ih =>
    match f with
    | [a, b, c] =>
      dsimp only [twoVScanFinalsK, twoVScanFinals]
      have hu : Bool.rec (Bool.rec (Bool.rec tu (Nat.add tu 1) (Nat.beq u c)) (Nat.add tu 1) (Nat.beq u b))
          (Nat.add tu 1) (Nat.beq u a) =
          if (Nat.beq u a || Nat.beq u b || Nat.beq u c) = true then tu + 1 else tu := by
        cases Nat.beq u a <;> cases Nat.beq u b <;> cases Nat.beq u c <;> rfl
      have hv : Bool.rec (Bool.rec (Bool.rec tv (Nat.add tv 1) (Nat.beq v c)) (Nat.add tv 1) (Nat.beq v b))
          (Nat.add tv 1) (Nat.beq v a) =
          if (Nat.beq v a || Nat.beq v b || Nat.beq v c) = true then tv + 1 else tv := by
        cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;> rfl
      rw [hu, hv]; exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d] =>
      dsimp only [twoVScanFinalsK, twoVScanFinals]
      have hu : Bool.rec (Bool.rec (Bool.rec (Bool.rec qu (Nat.add qu 1) (Nat.beq u d)) (Nat.add qu 1) (Nat.beq u c))
          (Nat.add qu 1) (Nat.beq u b)) (Nat.add qu 1) (Nat.beq u a) =
          if (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d) = true then qu + 1 else qu := by
        cases Nat.beq u a <;> cases Nat.beq u b <;> cases Nat.beq u c <;> cases Nat.beq u d <;> rfl
      have hv : Bool.rec (Bool.rec (Bool.rec (Bool.rec qv (Nat.add qv 1) (Nat.beq v d)) (Nat.add qv 1) (Nat.beq v c))
          (Nat.add qv 1) (Nat.beq v b)) (Nat.add qv 1) (Nat.beq v a) =
          if (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) = true then qv + 1 else qv := by
        cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;> cases Nat.beq v d <;> rfl
      rw [hu, hv]; exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d, e] =>
      dsimp only [twoVScanFinalsK, twoVScanFinals]
      have hu : Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec r5u (Nat.add r5u 1) (Nat.beq u e))
          (Nat.add r5u 1) (Nat.beq u d)) (Nat.add r5u 1) (Nat.beq u c)) (Nat.add r5u 1) (Nat.beq u b))
          (Nat.add r5u 1) (Nat.beq u a) =
          if (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e) = true then r5u + 1 else r5u := by
        cases Nat.beq u a <;> cases Nat.beq u b <;> cases Nat.beq u c <;> cases Nat.beq u d <;> cases Nat.beq u e <;> rfl
      have hv : Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec r5v (Nat.add r5v 1) (Nat.beq v e))
          (Nat.add r5v 1) (Nat.beq v d)) (Nat.add r5v 1) (Nat.beq v c)) (Nat.add r5v 1) (Nat.beq v b))
          (Nat.add r5v 1) (Nat.beq v a) =
          if (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) = true then r5v + 1 else r5v := by
        cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;> cases Nat.beq v d <;> cases Nat.beq v e <;> rfl
      rw [hu, hv]; exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d, e, g] =>
      dsimp only [twoVScanFinalsK, twoVScanFinals]
      have hu : Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec r6u (Nat.add r6u 1) (Nat.beq u g))
          (Nat.add r6u 1) (Nat.beq u e)) (Nat.add r6u 1) (Nat.beq u d)) (Nat.add r6u 1) (Nat.beq u c))
          (Nat.add r6u 1) (Nat.beq u b)) (Nat.add r6u 1) (Nat.beq u a) =
          if (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e || Nat.beq u g) = true then r6u + 1 else r6u := by
        cases Nat.beq u a <;> cases Nat.beq u b <;> cases Nat.beq u c <;> cases Nat.beq u d <;> cases Nat.beq u e <;> cases Nat.beq u g <;> rfl
      have hv : Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec r6v (Nat.add r6v 1) (Nat.beq v g))
          (Nat.add r6v 1) (Nat.beq v e)) (Nat.add r6v 1) (Nat.beq v d)) (Nat.add r6v 1) (Nat.beq v c))
          (Nat.add r6v 1) (Nat.beq v b)) (Nat.add r6v 1) (Nat.beq v a) =
          if (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g) = true then r6v + 1 else r6v := by
        cases Nat.beq v a <;> cases Nat.beq v b <;> cases Nat.beq v c <;> cases Nat.beq v d <;> cases Nat.beq v e <;> cases Nat.beq v g <;> rfl
      rw [hu, hv]; exact ih _ _ _ _ _ _ _ _ _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      refine (ih _ _ _ _ _ _ _ _ _).trans ?_
      change twoVScanFinals u v fs _ _ _ _ _ _ _ _ _ = twoVScanFinals u v fs _ _ _ _ _ _ _ _ _
      simp only [listLenK_eq, squanderFaceFastK_eq, natContainsK_eq]
      have hsel : ∀ (b1 b2 : Bool) (n : Nat),
          Bool.rec n (Bool.rec n (Nat.add n 1) b2) b1 = if (b1 && b2) = true then n + 1 else n := by
        intro b1 b2 n; cases b1 <;> cases b2 <;> rfl
      simp only [hsel]; rfl

theorem pairVScanHolesK_eq (u v : Nat) (hs : List (List Nat)) (hu hv : Nat) :
    pairVScanHolesK u v hs hu hv = pairVScanHoles u v hs hu hv := by
  induction hs generalizing hu hv with
  | nil => rfl
  | cons h hs ih =>
    unfold pairVScanHolesK pairVScanHoles; dsimp only
    rw [natContainsK_eq, natContainsK_eq]
    cases natContains u h <;> cases natContains v h <;> try rfl
    · exact ih _ _
    · exact ih _ _
    · exact ih _ _

theorem pairVScanFinalsK_eq (u v : Nat) (fs : List (List Nat))
    (fsq tu qu r5u r6u tv qv r5v r6v : Nat) :
    (pairVScanFinalsK u v fs fsq tu qu r5u r6u tv qv r5v r6v).map
      (fun r => (r.1, (⟨r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩ : VCountP),
                      (⟨r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩ : VCountP))) =
      pairVScanFinals u v fs fsq tu qu r5u r6u tv qv r5v r6v := by
  induction fs generalizing fsq tu qu r5u r6u tv qv r5v r6v with
  | nil => rfl
  | cons f fs ih =>
    have hnc3 : ∀ x a b c, natContainsK x [a, b, c] = (Nat.beq x a || Nat.beq x b || Nat.beq x c) := by
      intro x a b c; simp only [natContainsK]; cases Nat.beq x a <;> cases Nat.beq x b <;> cases Nat.beq x c <;> rfl
    have hnc4 : ∀ x a b c d, natContainsK x [a, b, c, d] = (Nat.beq x a || Nat.beq x b || Nat.beq x c || Nat.beq x d) := by
      intro x a b c d; simp only [natContainsK]
      cases Nat.beq x a <;> cases Nat.beq x b <;> cases Nat.beq x c <;> cases Nat.beq x d <;> rfl
    have hnc5 : ∀ x a b c d e, natContainsK x [a, b, c, d, e] =
        (Nat.beq x a || Nat.beq x b || Nat.beq x c || Nat.beq x d || Nat.beq x e) := by
      intro x a b c d e; simp only [natContainsK]
      cases Nat.beq x a <;> cases Nat.beq x b <;> cases Nat.beq x c <;> cases Nat.beq x d <;> cases Nat.beq x e <;> rfl
    have hnc6 : ∀ x a b c d e g, natContainsK x [a, b, c, d, e, g] =
        (Nat.beq x a || Nat.beq x b || Nat.beq x c || Nat.beq x d || Nat.beq x e || Nat.beq x g) := by
      intro x a b c d e g; simp only [natContainsK]
      cases Nat.beq x a <;> cases Nat.beq x b <;> cases Nat.beq x c <;>
        cases Nat.beq x d <;> cases Nat.beq x e <;> cases Nat.beq x g <;> rfl
    match f with
    | [a, b, c] =>
      dsimp only [pairVScanFinalsK, pairVScanFinals]
      rw [hnc3 u, hnc3 v]
      cases (Nat.beq u a || Nat.beq u b || Nat.beq u c) <;>
        cases (Nat.beq v a || Nat.beq v b || Nat.beq v c) <;> try rfl
      · exact ih _ _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d] =>
      dsimp only [pairVScanFinalsK, pairVScanFinals]
      rw [hnc4 u, hnc4 v]
      cases (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d) <;>
        cases (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d) <;> try rfl
      · exact ih _ _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d, e] =>
      dsimp only [pairVScanFinalsK, pairVScanFinals]
      rw [hnc5 u, hnc5 v]
      cases (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e) <;>
        cases (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e) <;> try rfl
      · exact ih _ _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _ _
    | [a, b, c, d, e, g] =>
      dsimp only [pairVScanFinalsK, pairVScanFinals]
      rw [hnc6 u, hnc6 v]
      cases (Nat.beq u a || Nat.beq u b || Nat.beq u c || Nat.beq u d || Nat.beq u e || Nat.beq u g) <;>
        cases (Nat.beq v a || Nat.beq v b || Nat.beq v c || Nat.beq v d || Nat.beq v e || Nat.beq v g) <;> try rfl
      · exact ih _ _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _ _
      · exact ih _ _ _ _ _ _ _ _ _
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only [pairVScanFinalsK, pairVScanFinals]
      rw [natContainsK_eq, natContainsK_eq, listLenK_eq, squanderFaceFastK_eq]
      cases natContains u _ <;> cases natContains v _
      · exact ih _ _ _ _ _ _ _ _ _
      · match listLenAux _ 0 with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => exact ih _ _ _ _ _ _ _ _ _
      · match listLenAux _ 0 with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => exact ih _ _ _ _ _ _ _ _ _
      · rfl

theorem scanFinalsGmpK_eq (fs : List (List Nat)) (fsq acc : Nat) :
    scanFinalsGmpK fs fsq acc = scanFinalsGmp fs fsq acc := by
  induction fs generalizing fsq acc with
  | nil => rfl
  | cons f fs ih =>
    match f with
    | [a, b, c] =>
      refine (ih _ _).trans ?_
      change scanFinalsGmp fs _ _ = scanFinalsGmp fs _ _
      rw [pow16v_eq_shift a, pow16v_eq_shift b, pow16v_eq_shift c]; rfl
    | [a, b, c, d] =>
      refine (ih _ _).trans ?_
      change scanFinalsGmp fs _ _ = scanFinalsGmp fs _ _
      rw [pow16v_eq_shift a, pow16v_eq_shift b, pow16v_eq_shift c, pow16v_eq_shift d,
        shiftLeft_eq_mul_shift]
      congr 1
      have hm : ∀ x, Nat.mul x (Nat.shiftLeft 1 4) = 16 * x := fun x => Nat.mul_comm x 16
      rw [hm]; congr 1; simp only [Nat.add_eq]; omega
    | [a, b, c, d, e] =>
      refine (ih _ _).trans ?_
      change scanFinalsGmp fs _ _ = scanFinalsGmp fs _ _
      rw [pow16v_eq_shift a, pow16v_eq_shift b, pow16v_eq_shift c, pow16v_eq_shift d,
        pow16v_eq_shift e, shiftLeft_eq_mul_shift]
      congr 1
      have hm : ∀ x, Nat.mul x (Nat.shiftLeft 1 8) = 256 * x := fun x => Nat.mul_comm x 256
      rw [hm]; congr 1; simp only [Nat.add_eq]; omega
    | [a, b, c, d, e, g] =>
      refine (ih _ _).trans ?_
      change scanFinalsGmp fs _ _ = scanFinalsGmp fs _ _
      rw [pow16v_eq_shift a, pow16v_eq_shift b, pow16v_eq_shift c, pow16v_eq_shift d,
        pow16v_eq_shift e, pow16v_eq_shift g, shiftLeft_eq_mul_shift]
      congr 1
      have hm : ∀ x, Nat.mul x (Nat.shiftLeft 1 12) = 4096 * x := fun x => Nat.mul_comm x 4096
      rw [hm]; congr 1; simp only [Nat.add_eq]; omega
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      refine (ih _ _).trans ?_
      change scanFinalsGmp fs _ _ = scanFinalsGmp fs _ _
      rw [listLenK_eq, squanderFaceFastK_eq]; rfl

theorem getDual16K_eq (tbl v : Nat) : getDual16K tbl v = getDual16 tbl v := by
  unfold getDual16K getDual16
  rw [pow16v_eq_shift, shiftRight_eq_div_shift, land_65535_eq_mod65536]

theorem unpackNibbles4K_eq (n code : Nat) :
    unpackNibbles4K n code = unpackNibbles4 n code := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    change Nat.land code 15 :: unpackNibbles4K n (Nat.shiftRight code 4) = _
    unfold unpackNibbles4
    rw [land_15_eq_mod16, shiftRight_eq_div_shift, ih]; rfl

theorem unpackBits5K_eq (n code : Nat) :
    unpackBits5K n code = unpackBits5 n code := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih =>
    change Nat.land code 31 :: unpackBits5K n (Nat.shiftRight code 5) = _
    unfold unpackBits5
    rw [land_31_eq_mod32, shiftRight_eq_div_shift, ih]; rfl

theorem specInfoK_eq (cs : List (Nat × Nat)) (lastCi acc : Nat) :
    specInfoK cs lastCi acc = specInfo cs lastCi acc := by
  induction cs generalizing lastCi acc with
  | nil => rfl
  | cons p rest ih => exact ih p.1 (acc + p.2 + 1)

theorem specC1OpenK_eq (m : Nat) (sp : PeelSpec) :
    specC1OpenK m sp = specC1Open m sp := by
  unfold specC1OpenK specC1Open
  cases sp.contacts with
  | nil =>
    cases Nat.beq sp.pClose 0 <;> cases Nat.beq m 2 <;> rfl
  | cons p rest =>
    rcases p with ⟨a, b⟩
    match a, b with
    | 2, 0 | 0, _ | 1, _ | _ + 3, _ | 2, _ + 1 => rfl

/-! ## §6 TQ Weights, Pruners, & `checkPackedStaticDagK_imp` -/

theorem squanderVertexFastK_eq (t q : Nat) :
    squanderVertexFastK t q = squanderVertexFast t q := by
  match t, q with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, _ + 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, _ + 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, _ + 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, _ + 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, _ + 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, _ + 5
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, _ + 5
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, _ + 5
  | _ + 8, 0 | _ + 8, 1 | _ + 8, 2 | _ + 8, 3 | _ + 8, 4 | _ + 8, _ + 5 => rfl

theorem squanderVertexS7FastK_eq (t q r5 r6 : Nat) :
    squanderVertexS7FastK t q r5 r6 = squanderVertexS7Fast t q r5 r6 := by
  unfold squanderVertexS7FastK
  cases r5 with
  | zero =>
    cases r6 with
    | zero => exact squanderVertexFastK_eq t q
    | succ _ => rfl
  | succ _ => rfl

theorem minVWeightTQFastK_eq (q minDeg : Nat) :
    minVWeightTQFastK q minDeg = minVWeightTQFast q minDeg := by
  unfold minVWeightTQFastK minVWeightTQFast
  match q with
  | 0 => cases Nat.ble minDeg 5 <;> cases Nat.beq minDeg 6 <;> rfl
  | 1 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> cases Nat.beq minDeg 6 <;> rfl
  | 2 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
  | 3 => cases Nat.ble minDeg 4 <;> cases Nat.beq minDeg 5 <;> rfl
  | _ + 4 => rfl

theorem minVertexWeightK_eq (maxFace t q r5 r6 hOcc : Nat) (nmq : Bool) :
    minVertexWeightK maxFace t q r5 r6 hOcc nmq = minVertexWeight maxFace ⟨t, q, r5, r6⟩ hOcc nmq := by
  unfold minVertexWeightK; dsimp only
  have h8 : Nat.ble 8 (Nat.add (Nat.add (Nat.add (Nat.add t q) r5) r6) hOcc) =
      Nat.blt 7 (t + q + r5 + r6 + hOcc) := nat_ble_succ_eq_blt 7 _
  rw [h8]
  cases hgt : Nat.blt 7 (t + q + r5 + r6 + hOcc)
  · cases hh : Nat.beq hOcc 0
    · cases hm : Nat.ble maxFace 4
      · rfl
      · cases hr5 : Nat.beq r5 0
        · rfl
        · cases hr6 : Nat.beq r6 0
          · rfl
          · unfold minVertexWeight
            simp only [hgt, hh, hm, hr5, hr6, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
            exact minVWeightTQFastK_eq q (t + q + r5 + r6 + hOcc)
    · unfold minVertexWeight
      simp only [hgt, hh, Bool.false_eq_true, ↓reduceIte]
      exact squanderVertexS7FastK_eq t q r5 r6
  · unfold minVertexWeight
    simp only [hgt, ↓reduceIte]; rfl

end Kepler.Graphs.StaticCert
