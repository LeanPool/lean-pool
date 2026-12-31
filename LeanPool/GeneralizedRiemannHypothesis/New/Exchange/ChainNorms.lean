/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.TriangleArrows

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Injectivity and norm of a chain of theta lifts (see New.Exchange.TriangleArrows).

This file: Chain of theta lifts is injective; its inner product and level index count. -/

@[expose] public section

namespace GRH

namespace Data

open Finset Fintype Subgroup LevelPlaces
variable {P} (D : Data P) (ϑ : D.MFoldTwist)
seal dsKernel U

attribute [-simp] Bool.cond_eq_ite
attribute [local simp] Bool.cond_true Bool.cond_false

/-- There are a number C and an integer k such that, for all m-fold twists ϑ of modulus Q, [K₀ :
J_m] = C·N(Q)^k·δ^m·N_m/(N₀N₁^m). Here J_m is the level of `Data.lastResLevel`, δ =
`AuxPair.gramFactor` of the first auxiliary pair, N_n = `Data.triangleOrder` false ϑ n. -/
lemma stdLevelIndex_lastResLevel_eq : ∃ C : ℂ, ∃ k : ℤ, ∀ ϑ : D.MFoldTwist,
    let w := triangleOrder false ϑ
    (stdLevelIndex (levelOf _ (D.lastResLevel ϑ)) : ℂ) =
      C * (card (D.𝔪 ϑ 0).ResRing : ℂ) ^ k * (D.auxPair ϑ 1).gramFactor ^ D.m * w D.m /
        (w 0 * (w 1 : ℂ) ^ D.m) := by
  let := Prop.linearOrder
  choose k cardParabolic using card_parabolic_blockNumber D.RowIndex (Fin D.t)
  let X (ϑ : D.MFoldTwist) := D.levelPlaces ϑ
  let A (j : ℕ) : ℂ :=
    ∏ i : (X 1).ChosenIndex, (Nat.card (GL (D.Y j) (ResField ((X 1).chosenPlace i))) : ℂ)
  let C : ℂ := ∏ i : (X 1).ChosenIndex,
    ((MulAction.stabilizer (GL (D.Y 1) (ResField ((X 1).chosenPlace i)))
      (inclMatrix (ResField ((X 1).chosenPlace i)) (.inl : D.RowIndex ↪ D.Y 1)).col).index : ℂ)
  refine ⟨A 0 * (A 1 * A 0 / C) ^ D.m,
    (k 1 - D.t * card D.RowIndex) * D.m - k D.m, fun ϑ ↦ ?_⟩
  dsimp only
  let S := X ϑ
  let B (j : ℕ) : ℂ :=
    ∏ i : S.TwistIndex, (Nat.card (GL (D.Y j) (ResField (S.twistPlace i))) : ℂ)
  let T : ℂ := ∏ i : S.TwistIndex, (Nat.card (GL (Fin D.t) (ResField (S.twistPlace i))) : ℂ)
  let P (j : ℕ) : ℂ := ∏ i : S.TwistIndex,
    ((parabolic (R := ResField (S.twistPlace i)) (@blockNumber D.RowIndex (Fin D.t) j)).index : ℂ)
  let Q : ℂ := ∏ i : S.TwistIndex, ((S.twistPlace i).q : ℂ)
  have modulus : (card (D.𝔪 ϑ 0).ResRing : ℂ) = Q := by
    rw [LevelPlaces.card_levelModulus_resRing, pow_zero, one_mul, Nat.cast_prod]
  have levelIndex {n : Type} [Fintype n]
      (H : Subgroup (∀ i, GL n (ResField (S.placeAt i)))) :
      stdLevelIndex (levelOf S.placeAt H) = H.index :=
    relIndex_levelOf (w := S.placeAt) (H := H)
  have fullIndex (j : ℕ) :
      (card (GL (D.Y j) (S.levelModulus 1).ResRing) : ℂ) = A j * B j := by
    rw [S.card_GL_levelModulus (N := D.Y j), levelIndex, index_bot, Nat.card_pi, prod_sum_type]
    push_cast
    rfl
  have triangle (j : ℕ) : (D.triangleOrder false ϑ j : ℂ) = A j * B j := fullIndex j
  have last : (stdLevelIndex (levelOf S.placeAt (D.lastResLevel ϑ)) : ℂ) = A D.m * P D.m := by
    rw [levelIndex, lastResLevel, index_pi_univ, prod_sum_type]
    push_cast
    congr 1
    · unfold A
      apply Finset.prod_congr rfl
      intro i _
      let H := parabolic (R := ResField (S.chosenPlace i))
        (@blockNumber D.RowIndex (Fin D.t) D.m)
      have level : H ⊓ ⊥ = ⊥ := inf_bot_eq _
      change (↑((H ⊓ ⊥).index) : ℂ) = _
      rw [level, index_bot]
      rfl
    · unfold P
      apply Finset.prod_congr rfl
      intro i _
      let H := parabolic (R := ResField (S.twistPlace i))
        (@blockNumber D.RowIndex (Fin D.t) D.m)
      have level : H ⊓ ⊤ = H := inf_top_eq _
      change (↑((H ⊓ ⊤).index) : ℂ) = _
      rw [level]
  have parabolicRange (R : Type) [CommRing R] :
      parabolic (R := R) (· ∉ Set.range (.inl : D.RowIndex ↪ D.Y 1)) =
        parabolic (blockNumber 1) := by
    exact ext fun _ ↦ forall₂_congr (by simp! [lt_iff_le_and_ne])
  have auxIndex : (stdLevelIndex (D.auxPair ϑ 1).levelGroup : ℂ) = C * P 1 := by
    change (stdLevelIndex (levelOf S.placeAt (auxLevel S (.inl : D.RowIndex ↪ D.Y 1))) : ℂ) = _
    rw [levelIndex, auxLevel, index_pi_univ, prod_sum_type]
    push_cast
    congr 1
    unfold P
    apply Finset.prod_congr rfl
    intro i _
    change (↑((rangeParabolic (R := ResField (S.twistPlace i)) (.inl : D.RowIndex ↪ D.Y 1)).index) :
      ℂ) = _
    rw [index_rangeParabolic, parabolicRange]
  have auxOrder : (Nat.card ((D.auxPair ϑ 1).TwistGL D.RowIndex) : ℂ) = B 0 := by
    rw [Nat.card_pi, Nat.cast_prod]
    rfl
  have gram : (D.auxPair ϑ 1).gramFactor =
      (C * P 1) * B 0 ^ 2 * Q ^ (D.t * card D.RowIndex) / (A 0 * B 0) := by
    unfold AuxPair.gramFactor
    rw [auxIndex, auxOrder]
    have rank : (D.auxPair ϑ 1).rankDiff = D.t := by simp [AuxPair.rankDiff]
    rw [rank]
    rw [Nat.cast_prod]
    change _ * Q ^ _ / (card (GL (D.Y 0) (S.levelModulus 1).ResRing) : ℂ) = _
    rw [fullIndex]
  have localOrder (j : ℕ) (i : S.TwistIndex) :
      ((parabolic (R := ResField (S.twistPlace i))
        (@blockNumber D.RowIndex (Fin D.t) j)).index : ℂ) *
        (Nat.card (GL D.RowIndex (ResField (S.twistPlace i))) *
          (Nat.card (GL (Fin D.t) (ResField (S.twistPlace i))) : ℂ) ^ j *
          ((S.twistPlace i).q : ℂ) ^ k j) =
        (Nat.card (GL (D.Y j) (ResField (S.twistPlace i))) : ℂ) := by
    exact_mod_cast (card_ResField (S.twistPlace i)) ▸
      ((cardParabolic j (ResField (S.twistPlace i))) ▸ index_mul_card _)
  have order (j : ℕ) : P j * (B 0 * T ^ j * Q ^ k j) = B j := by
    unfold P B T Q
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ localOrder j i
  rw [modulus, last, gram, triangle, triangle, triangle, ← order D.m, ← order 1]
  have qNe : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
    Nat.cast_ne_zero.2 ((card_ResField (S.twistPlace i)) ▸ Nat.card_pos.ne')
  have tNe : T ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ ↦ Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have aNe j : A j ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ ↦ Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have bNe j : B j ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ ↦ Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have pNe j : P j ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ ↦
    Nat.cast_ne_zero.2 index_ne_zero_of_finite
  have cNe : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ ↦
    Nat.cast_ne_zero.2 index_ne_zero_of_finite
  simp only [← Int.natCast_mul, zpow_sub₀ qNe, zpow_mul, zpow_natCast, div_pow, mul_pow, pow_one]
  field_simp [qNe, tNe, aNe, bNe, pNe, cNe]
  ring

/-- For forms x, y of level g on U(Y₀), ⟨ι_ϑx, ι_ϑy⟩ = [K₀ : J_m]·d·⟨ux, uy⟩, where J_m = the level
of `Data.lastResLevel` ϑ, d the dimension of the weight on Y_m, u the chain of m weighted lifts
Y₀ → Y_m of the triangle. -/
lemma inner_iotaAtLevel x y : let u := weightedChain (D.triangleOrder false) (D.triLift _) ϑ 0 D.m;
    inner ℂ (D.iotaAtLevel ϑ x) (D.iotaAtLevel ϑ y) = stdLevelIndex (levelOf _ (D.lastResLevel ϑ)) *
    card (WeylIndex (D.Y D.m) D.columnsY) * inner ℂ (u x.val) (u y.val) := by
  rw [LevelForm.inner_eq_petersson (D.spaceY _) D.isHCParam_Y]
  congr <;> simpa [weightedChain, triangleOrder, triangleModulus,
    LevelPlaces.card_GL_levelModulus] using! (D.spaceY _).ofAlgForm_toAlgForm D.isHCParam_Y _

/-- For every twist ϑ whose first m powers are twists, the composite ι_ϑ of the m theta lifts from
U(Y₀) to the definite U(Y_m) is injective on forms of principal level g on U(Y₀).

Proved from the norm formula `inner_iotaAtLevel`. -/
@[simp] lemma iotaAtLevel_injective : Function.Injective (D.iotaAtLevel ϑ) := .of_ker _ fun y e ↦
  (D.exists_isTriangle _).choose_spec.eq_zero_of_weightedChain D.m 0 (by simp) _
  (by simpa [e, -Fintype.card_pi] using! D.inner_iotaAtLevel ϑ y y)

end Data

end GRH
