/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.GaloisRep.LabelUniqueness
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.ChainNorms

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Part of: Good forms on different unitary groups have equal traces (see New.Trace.GoodFormTransfer).

This file: A Hecke eigensystem meets at most one primitive cuspidal type at a chosen place. -/

@[expose] public section

namespace GRH

open Matrix

seal CStarMatrix in
/-- Let w in M be split, u of level `AuxPair.levelGroup` and character `AuxPair.auxLevelChar`,
π(k)u = kf for k in GL_n(E_w), F(g) = `AuxPair.chosenGLRep`(g at w)u. Then `HasParahoricType` holds:
integral k preserving the ι-span mod w, with ι-block x, give kf = ψ_w(det x)⁻¹F(x). -/
lemma Data.hasParahoricType_chosenGLRep {P} (D : Data P) {n} [Fintype n] {r} [Fintype r] {O :
  AuxPair D.E r n} {S : Submodule ℂ (_ → WeylIndex n O.κ → ℂ)} {π : Representation ℂ _ S} {u i v f}
  (e : ∀ k, (π (atSplit v k) u.val).val = rightRegular ℂ _ _ (atSplit v k) f) :
  HasParahoricType f v O.incl (if · ∈ Set.range O.incl then 0 else 1) (O.ψ _)⁻¹ (s := 1) 1 fun g ↦
  (O.chosenGLRep π (Pi.mulSingle i g) u).val.val := by
  refine ⟨by simp, fun k g a b ↦ ?_⟩
  let chosen : ∀ j : O.ChosenIndex, GL r (ResField (O.chosenPlace j)) := Pi.mulSingle i g
  let blocks : ∀ j, GL r (ResField (O.placeAt j)) := Sum.rec chosen 1
  let reduced : ∀ j, GL n (ResField (O.placeAt j)) := Pi.mulSingle (Sum.inl i) (reduceGL k)
  have reduction :=
    reduceFamily_atSplit (w := O.placeAt) (h := O.apart) (.inl i) k
  have preserve (j : O.ChosenIndex ⊕ O.TwistIndex) :
      (bif j.isLeft then (reduced j).val else (reduced j).valᵀ) * inclMatrix _ O.incl =
        inclMatrix _ O.incl * (bif j.isLeft then (blocks j).val else (blocks j).valᵀ) := by
    cases j with
    | inl j =>
      by_cases eq : j = i
      · subst j
        simp only [Sum.isLeft_inl, Bool.cond_true, blocks, chosen, reduced, Pi.mulSingle_eq_same]
        erw [← b, mul_inclMatrix, eq_inclMatrix_mul_iff]
        aesop
      · have other : Sum.inl j ≠ (Sum.inl i : O.ChosenIndex ⊕ O.TwistIndex) :=
          Sum.inl_injective.ne eq
        have left : reduced (.inl j) = 1 :=
          Pi.mulSingle_eq_of_ne (M := fun x ↦ GL n (ResField (O.placeAt x))) other (reduceGL k)
        have right : chosen j = 1 :=
          Pi.mulSingle_eq_of_ne (M := fun x ↦ GL r (ResField (O.chosenPlace x))) eq g
        simp only [Sum.isLeft_inl, blocks, left, right, Units.val_one]
        change (1 : Matrix n n _) * inclMatrix _ O.incl = inclMatrix _ O.incl * (1 : Matrix r r _)
        erw [Matrix.one_mul, Matrix.mul_one]
    | inr j =>
      have left : reduced (.inr j) = 1 :=
        Pi.mulSingle_eq_of_ne (M := fun x ↦ GL n (ResField (O.placeAt x)))
          Sum.inr_ne_inl (reduceGL k)
      simp only [Sum.isLeft_inr, blocks, left, Units.val_one]
      change (1 : Matrix n n _)ᵀ * inclMatrix _ O.incl =
        inclMatrix _ O.incl * (1 : Matrix r r _)ᵀ
      rw [Matrix.transpose_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have action := congrArg Subtype.val (O.smul_chosenGLRep_eq u blocks reduction preserve)
  rw [← e]
  refine action.symm.trans ?_
  have chars : (∏ j : O.ChosenIndex, (O.ψ (O.placeAt (.inl j)))⁻¹
      (chosen j).val.det) = (O.ψ (O.placeAt (.inl i)))⁻¹ g.val.det := by
    unfold chosen
    rw [Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ different
      rw [Pi.mulSingle_eq_of_ne different]
      rw [Units.val_one, Matrix.det_one]
      exact map_one ((O.ψ (O.placeAt (.inl j)))⁻¹ : MulChar _ ℂ)
    · simp
  have twistProduct : (∏ j : O.TwistIndex, (O.ψ (O.twistPlace j))⁻¹
      ((1 : Matrix r r (ResField (O.twistPlace j))).det)) = 1 := by
    rw [Finset.prod_eq_one]
    intro j _
    rw [Matrix.det_one]
    exact map_one ((O.ψ (O.twistPlace j))⁻¹ : MulChar _ ℂ)
  have product : (∏ j, (O.ψ (O.placeAt j))⁻¹ (blocks j).val.det) =
      (O.ψ (O.placeAt (.inl i)))⁻¹ g.val.det := by
    rw [Fintype.prod_sum_type]
    change ((∏ j : O.ChosenIndex, (O.ψ (O.placeAt (.inl j)))⁻¹ (chosen j).val.det) *
      (∏ j : O.TwistIndex, (O.ψ (O.twistPlace j))⁻¹
        ((1 : Matrix r r (ResField (O.twistPlace j))).det))) = _
    rw [chars, twistProduct, mul_one]
  rw [product]
  simp only [Pi.one_apply, MulChar.one_apply_coe, Finset.prod_const_one, one_smul]
  rfl

/-- For every eigensystem p and every chosen place x over g, at most one primitive label occurs
at x in the p-part of the forms on V (`Data.occurringLabels`). -/
abbrev Data.HasRigidLabels {P} (D : Data P) {s} (V : Space D.E D.RowIndex s) := ∀ p x,
  (D.occurringLabels V p x).Subsingleton

/-- For 1 ≤ j ≤ m, the space W_j satisfies `Data.HasRigidLabels`: at each chosen place over g, at
most one primitive label of degree r occurs in each p-part of the forms on W_j. -/
lemma Data.hasRigidLabels_spaceW {P} (D : Data P) (j : D.LiftIndex) : D.HasRigidLabels (D.spaceW
  j) := fun p x ↦ D.occurringLabels_subsingleton _ (D.auxLift_injective .one) (fun _ h _ a ↦
  D.lifts_auxLift _ h _ a.1 (by simp_all [auxPair, levelPlaces, IsSplitOffLevel]; tauto)) x 1 _
  (fun _ ↦ by simpa [auxLift_principalRep] using! D.hasParahoricType_chosenGLRep fun _ ↦ rfl)
  (fun _ ↦ by lia) (by
    change (D.liftTamePart .one j (D.chosen x))⁻¹ ^ P.Mω D.s = 1
    have root : D.liftTamePart .one j (D.chosen x) ^ P.Mω D.s = 1 :=
      D.omega_zpow_mul_pow_eq_one (j.val : ℤ)
        (rfl : (Data.TameChar.one (D := D)).ψ (D.chosen x) = 1)
    rw [inv_pow, root, inv_one]) (by simp)

/-- Y₀ satisfies `Data.HasRigidLabels`: for each eigensystem p and chosen place above g, the
idempotent e_c kills the p-part for all but at most one primitive label c of degree r. -/
lemma Data.hasRigidLabels_spaceY_zero {P} (D : Data P) : D.HasRigidLabels (D.spaceY 0) :=
  fun p x ↦ by
  let twist : D.MFoldTwist := 1
  let char (l : Fin D.m) := D.liftTame twist.toTwist.toTameChar l.val (D.chosen x)
  refine D.occurringLabels_subsingleton _ (v := BlockIndex.firstBlock D.m) (b := blockNumber D.m)
    (D.iotaAtLevel_injective twist) (D.exists_isSphericalWith_iota p).choose_spec x char 1
    (fun y ↦ ⟨blockNumber_eq_zero _, fun k g h e ↦ ?_⟩)
    (fun a b h ↦ by_contra fun e ↦ ((D.omega_zpow_ne_one (a - b)) _).2 x.2.property.1 ?_)
    (by simp) fun l ↦ ?_
  · let places := D.levelPlaces twist.toTwist.toTameChar
    let reduced : ∀ j, GL (D.Y D.m) (ResField (places.placeAt j)) :=
      Pi.mulSingle (Sum.inl x) (reduceGL k)
    let first : ∀ j : places.ChosenIndex, GL D.RowIndex (ResField (places.chosenPlace j)) :=
      Pi.mulSingle x g
    have fixed : reduced (.inl x) = reduceGL k := Pi.mulSingle_eq_same ..
    have firstFixed : first x = g := Pi.mulSingle_eq_same ..
    have other (j : places.ChosenIndex ⊕ places.TwistIndex) (different : j ≠ .inl x) :
        reduced j = 1 := by
      unfold reduced
      exact Pi.mulSingle_eq_of_ne (M := fun i ↦ GL (D.Y D.m) (ResField (places.placeAt i)))
        different (reduceGL k)
    have triangular (j : _) : (reduced j).val.BlockTriangular (blockNumber D.m) := by
      by_cases equal : j = .inl x
      · subst j
        rw [fixed]
        exact h
      · rw [other j equal]
        simp
    have block (j : _) : (reduced (.inl j)).val.submatrix
        (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) = (first j).val := by
      by_cases equal : j = x
      · subst j
        rw [fixed, firstFixed]
        exact e
      · have firstOther : first j = 1 :=
          Pi.mulSingle_eq_of_ne (M := fun i ↦ GL D.RowIndex (ResField (places.chosenPlace i)))
            equal g
        rw [other _ (Sum.inl_injective.ne equal), firstOther]
        exact Matrix.submatrix_one_embedding (BlockIndex.firstBlock D.m)
    let adelic : Kf D.E (D.Y D.m) := ⟨atSplit (D.isConjApart_chosen.star_ne x x) k,
      (atSplit_mem_Kf _ k.val).2 k.property⟩
    have reduction : Kf.reduceFamily places.placeAt adelic = reduced :=
      reduceFamily_atSplit (w := places.placeAt) (h := places.apart) (.inl x) k
    have action := D.algFormRep_iota twist.toTwist.toTameChar first y adelic reduced
      reduction triangular block
    refine congr($(action).val).trans ?_
    rw [Finset.prod_eq_single (.inl x)]
    · rw [fixed, MulChar.one_apply_coe, one_smul]
      rfl
    · intro j _ different
      rw [other j different, Finset.prod_eq_one]
      intro l _
      let identity : Matrix (D.Y D.m) (D.Y D.m) (ResField (places.placeAt j)) := 1
      have oneBlock : identity.toSquareBlock (blockNumber D.m) l.succ = 1 :=
        Matrix.submatrix_one_embedding ⟨Subtype.val, Subtype.val_injective⟩
      rw [Units.val_one]
      change (D.liftTame twist.toTwist.toTameChar l.val (places.placeAt j))
        (identity.toSquareBlock (blockNumber D.m) l.succ).det = 1
      rw [oneBlock, Matrix.det_one, map_one]
    · simp
  · have trivial : twist.toTwist.toTameChar.ψ (D.chosen x) = 1 := rfl
    have same : (D.ω (D.chosen x)) ^ (a.val + 1 : ℤ) =
        (D.ω (D.chosen x)) ^ (b.val + 1 : ℤ) := by
      simpa [char, liftTamePart, TameChar.pow, trivial] using h
    change (D.ω (D.chosen x)) ^ ((a.val : ℤ) - b.val) = 1
    rw [_root_.zpow_sub, mul_inv_eq_one]
    simpa only [_root_.zpow_add, zpow_one, mul_right_cancel_iff] using same
  · apply D.omega_zpow_mul_pow_eq_one (l.val + 1)
    change (1 : MulChar (ResField (D.chosen x)) ℂ) ^ (l.val + 1) = 1
    exact one_pow _

end GRH
