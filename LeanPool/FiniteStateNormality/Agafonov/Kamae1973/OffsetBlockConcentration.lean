/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.OffsetBlockExpectation

/-!
# Concentration for random macroblock offsets

The selected-block empirical law is an average of independent contributions,
one from each macroblock. Its coordinate variance is therefore at most
`1 / (4H)`. Finite Chebyshev and a union bound then give one offset choice
whose full finite `L¹` error is small. These are the concentration estimates
in the finite painting proof of Kamae (1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- Variance under the uniform distribution on all offset choices. -/
noncomputable def offsetVariance {H L : ℕ}
    (F : (Fin H → Fin L) → ℝ) : ℝ :=
  offsetAverage (fun offset => (F offset - offsetAverage F) ^ 2)

private def selectedBlockEquiv (H Q : ℕ) :
    SelectedBlock H Q ≃ Fin H × Fin (Q - 1) where
  toFun j := (j.macroIdx, j.slot)
  invFun z := ⟨z.1, z.2⟩
  left_inv j := by cases j; rfl
  right_inv z := by cases z; rfl

private theorem cast_card_filter_eq_sum_ite
    {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    (((Finset.univ.filter p).card : ℕ) : ℝ) =
      ∑ i : I, if p i then (1 : ℝ) else 0 := by
  classical
  calc
    (((Finset.univ.filter p).card : ℕ) : ℝ) =
        ∑ i ∈ Finset.univ.filter p, (1 : ℝ) := by simp
    _ = ∑ i : I, if p i then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]

private noncomputable def macroHitFraction
    {B : Type*} [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ)
    (i : Fin H) (r : Fin L) (v : Fin L → B) : ℝ :=
  (∑ s : Fin (Q - 1),
      if blockAt t
          (a + (i : ℕ) * (Q * L) + (r : ℕ) + (s : ℕ) * L) L = v
      then (1 : ℝ) else 0) /
    ((Q - 1 : ℕ) : ℝ)

private theorem macroHitFraction_nonneg
    {B : Type*} [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ)
    (i : Fin H) (r : Fin L) (v : Fin L → B) :
    0 ≤ macroHitFraction t a L Q H i r v := by
  classical
  unfold macroHitFraction
  exact div_nonneg
    (Finset.sum_nonneg fun s _ => by
      by_cases hs : blockAt t
          (a + (i : ℕ) * (Q * L) + (r : ℕ) + (s : ℕ) * L) L = v
      · simp [hs]
      · simp [hs])
    (Nat.cast_nonneg _)

private theorem macroHitFraction_le_one
    {B : Type*} [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (hQ : 2 ≤ Q)
    (i : Fin H) (r : Fin L) (v : Fin L → B) :
    macroHitFraction t a L Q H i r v ≤ 1 := by
  classical
  have hslots : 0 < Q - 1 := by omega
  have hnum :
      (∑ s : Fin (Q - 1),
        if blockAt t
            (a + (i : ℕ) * (Q * L) + (r : ℕ) + (s : ℕ) * L) L = v
        then (1 : ℝ) else 0) ≤ ((Q - 1 : ℕ) : ℝ) := by
    calc
      (∑ s : Fin (Q - 1),
        if blockAt t
            (a + (i : ℕ) * (Q * L) + (r : ℕ) + (s : ℕ) * L) L = v
        then (1 : ℝ) else 0) ≤ ∑ _s : Fin (Q - 1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro s _
          by_cases hs : blockAt t
              (a + (i : ℕ) * (Q * L) + (r : ℕ) + (s : ℕ) * L) L = v
          · simp [hs]
          · simp [hs]
      _ = ((Q - 1 : ℕ) : ℝ) := by simp
  unfold macroHitFraction
  exact (div_le_one (Nat.cast_pos.mpr hslots)).2 hnum

private theorem selectedSecondLaw_eq_macro_average
    {B : Type*} [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ)
    (hH : 0 < H) (hQ : 2 ≤ Q)
    (offset : Fin H → Fin L) (v : Fin L → B) :
    selectedSecondLaw t a L Q H offset v =
      (∑ i : Fin H, macroHitFraction t a L Q H i (offset i) v) /
        (H : ℝ) := by
  classical
  let e := selectedBlockEquiv H Q
  let G : Fin H × Fin (Q - 1) → ℝ := fun z =>
    if blockAt t
        (a + (z.1 : ℕ) * (Q * L) + (offset z.1 : ℕ) +
          (z.2 : ℕ) * L) L = v
    then 1 else 0
  have hreindex :
      (∑ j : SelectedBlock H Q,
        if blockAt t (selectedBlockStart a L Q offset j) L = v
        then (1 : ℝ) else 0) =
      ∑ z : Fin H × Fin (Q - 1), G z := by
    calc
      (∑ j : SelectedBlock H Q,
        if blockAt t (selectedBlockStart a L Q offset j) L = v
        then (1 : ℝ) else 0) =
          ∑ j : SelectedBlock H Q, G (e j) := by
            apply Finset.sum_congr rfl
            intro j _
            rfl
      _ = ∑ z : Fin H × Fin (Q - 1), G z := e.sum_comp G
  have hcard :
      Fintype.card (SelectedBlock H Q) = H * (Q - 1) := by
    calc
      Fintype.card (SelectedBlock H Q) =
          Fintype.card (Fin H × Fin (Q - 1)) := Fintype.card_congr e
      _ = H * (Q - 1) := by simp
  have hslots : 0 < Q - 1 := by omega
  have hHreal : (H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hH)
  have hslotsReal : ((Q - 1 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hslots)
  unfold selectedSecondLaw macroHitFraction
  rw [cast_card_filter_eq_sum_ite, hreindex, Fintype.sum_prod_type,
    hcard, Nat.cast_mul]
  simp only [G]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  field_simp [hHreal, hslotsReal]

private def functionAtEquiv {H L : ℕ} (i : Fin H) :
    (Fin H → Fin L) ≃
      Fin L × ({j : Fin H // j ≠ i} → Fin L) where
  toFun f := (f i, fun j => f j.val)
  invFun z j := if h : j = i then z.1 else z.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv z := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]

private def functionAtPairEquiv {H L : ℕ}
    (i j : Fin H) (hij : i ≠ j) :
    (Fin H → Fin L) ≃
      Fin L × (Fin L × ({k : Fin H // k ≠ i ∧ k ≠ j} → Fin L)) where
  toFun f := (f i, f j, fun k => f k.val)
  invFun z k :=
    if hki : k = i then z.1
    else if hkj : k = j then z.2.1
    else z.2.2 ⟨k, hki, hkj⟩
  left_inv f := by
    funext k
    by_cases hki : k = i
    · subst k
      simp
    · by_cases hkj : k = j
      · subst k
        simp [hki]
      · simp [hki, hkj]
  right_inv z := by
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp [Ne.symm hij]
      · funext k
        simp [k.property.1, k.property.2]

private theorem offsetAverage_sum {H L : ℕ} {I : Type*}
    [Fintype I] (F : I → (Fin H → Fin L) → ℝ) :
    offsetAverage (fun offset => ∑ i : I, F i offset) =
      ∑ i : I, offsetAverage (F i) := by
  classical
  unfold offsetAverage
  simp only [div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

private theorem offsetAverage_div {H L : ℕ}
    (F : (Fin H → Fin L) → ℝ) (c : ℝ) :
    offsetAverage (fun offset => F offset / c) =
      offsetAverage F / c := by
  classical
  unfold offsetAverage
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

private theorem offsetAverage_coordinate {H L : ℕ}
    (hL : 0 < L) (i : Fin H) (f : Fin L → ℝ) :
    offsetAverage (fun offset => f (offset i)) =
      (∑ r : Fin L, f r) / (L : ℝ) := by
  classical
  let Rest := {j : Fin H // j ≠ i} → Fin L
  let : Nonempty Rest := ⟨fun _ => ⟨0, hL⟩⟩
  have hrestNat : Fintype.card Rest ≠ 0 := Fintype.card_ne_zero
  have hrest : (Fintype.card Rest : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hrestNat
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hsum :
      (∑ offset : Fin H → Fin L, f (offset i)) =
        (Fintype.card Rest : ℝ) * ∑ r : Fin L, f r := by
    calc
      (∑ offset : Fin H → Fin L, f (offset i)) =
          ∑ z : Fin L × Rest,
            f (((functionAtEquiv (L := L) i).symm z) i) := by
        exact ((functionAtEquiv (L := L) i).symm.sum_comp
          (fun offset => f (offset i))).symm
      _ = ∑ z : Fin L × Rest, f z.1 := by
        apply Finset.sum_congr rfl
        intro z _
        simp [functionAtEquiv]
      _ = ∑ r : Fin L, ∑ _g : Rest, f r := by
        rw [Fintype.sum_prod_type]
      _ = ∑ r : Fin L, (Fintype.card Rest : ℝ) * f r := by
        apply Finset.sum_congr rfl
        intro r _
        simp
      _ = (Fintype.card Rest : ℝ) * ∑ r : Fin L, f r := by
        rw [Finset.mul_sum]
  have hcard :
      Fintype.card (Fin H → Fin L) =
        L * Fintype.card Rest := by
    calc
      Fintype.card (Fin H → Fin L) =
          Fintype.card (Fin L × Rest) :=
        Fintype.card_congr (functionAtEquiv (L := L) i)
      _ = L * Fintype.card Rest := by simp
  unfold offsetAverage
  rw [hsum, hcard, Nat.cast_mul]
  field_simp [hLreal, hrest]

private theorem offsetAverage_pair_coordinate {H L : ℕ}
    (hL : 0 < L) {i j : Fin H} (hij : i ≠ j)
    (f g : Fin L → ℝ) :
    offsetAverage (fun offset => f (offset i) * g (offset j)) =
      ((∑ r : Fin L, f r) / (L : ℝ)) *
        ((∑ r : Fin L, g r) / (L : ℝ)) := by
  classical
  let Rest := {k : Fin H // k ≠ i ∧ k ≠ j} → Fin L
  let : Nonempty Rest := ⟨fun _ => ⟨0, hL⟩⟩
  have hrestNat : Fintype.card Rest ≠ 0 := Fintype.card_ne_zero
  have hrest : (Fintype.card Rest : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hrestNat
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  let e := functionAtPairEquiv (L := L) i j hij
  have hsum :
      (∑ offset : Fin H → Fin L, f (offset i) * g (offset j)) =
        (Fintype.card Rest : ℝ) *
          (∑ r : Fin L, f r) * (∑ r : Fin L, g r) := by
    calc
      (∑ offset : Fin H → Fin L, f (offset i) * g (offset j)) =
          ∑ z : Fin L × (Fin L × Rest),
            f ((e.symm z) i) * g ((e.symm z) j) := by
        exact (e.symm.sum_comp
          (fun offset => f (offset i) * g (offset j))).symm
      _ = ∑ z : Fin L × (Fin L × Rest), f z.1 * g z.2.1 := by
        apply Finset.sum_congr rfl
        intro z _
        simp [e, functionAtPairEquiv, Ne.symm hij]
      _ = ∑ r : Fin L, ∑ s : Fin L, ∑ _u : Rest, f r * g s := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro r _
        rw [Fintype.sum_prod_type]
      _ = ∑ r : Fin L, ∑ s : Fin L,
          (Fintype.card Rest : ℝ) * (f r * g s) := by simp
      _ = (Fintype.card Rest : ℝ) *
          (∑ r : Fin L, f r) * (∑ r : Fin L, g r) := by
        calc
          (∑ r : Fin L, ∑ s : Fin L,
              (Fintype.card Rest : ℝ) * (f r * g s)) =
              ∑ r : Fin L,
                ((Fintype.card Rest : ℝ) * f r) *
                  (∑ s : Fin L, g s) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            ring
          _ = (∑ r : Fin L,
                (Fintype.card Rest : ℝ) * f r) *
                  (∑ s : Fin L, g s) := by
            rw [← Finset.sum_mul]
          _ = (Fintype.card Rest : ℝ) *
                (∑ r : Fin L, f r) * (∑ s : Fin L, g s) := by
            apply congrArg (fun x : ℝ => x * (∑ s : Fin L, g s))
            simpa using
              (Finset.mul_sum Finset.univ f
                (Fintype.card Rest : ℝ)).symm
  have hcard :
      Fintype.card (Fin H → Fin L) =
        L * (L * Fintype.card Rest) := by
    calc
      Fintype.card (Fin H → Fin L) =
          Fintype.card (Fin L × (Fin L × Rest)) := Fintype.card_congr e
      _ = L * (L * Fintype.card Rest) := by simp
  unfold offsetAverage
  rw [hsum, hcard, Nat.cast_mul, Nat.cast_mul]
  field_simp [hLreal, hrest]

private noncomputable def uniformMean {L : ℕ} (f : Fin L → ℝ) : ℝ :=
  (∑ r : Fin L, f r) / (L : ℝ)

private noncomputable def uniformVariance {L : ℕ} (f : Fin L → ℝ) : ℝ :=
  (∑ r : Fin L, (f r - uniformMean f) ^ 2) / (L : ℝ)

private theorem centered_sum_eq_zero {L : ℕ} (hL : 0 < L)
    (f : Fin L → ℝ) :
    ∑ r : Fin L, (f r - uniformMean f) = 0 := by
  classical
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  unfold uniformMean
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hLreal]
  ring

private theorem uniformVariance_le_quarter {L : ℕ} (hL : 0 < L)
    (f : Fin L → ℝ) (hf0 : ∀ r, 0 ≤ f r) (hf1 : ∀ r, f r ≤ 1) :
    uniformVariance f ≤ 1 / 4 := by
  classical
  let m : ℝ := uniformMean f
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLreal : (L : ℝ) ≠ 0 := hLpos.ne'
  have hsum :
      (∑ r : Fin L, (f r - m) ^ 2) =
        (∑ r : Fin L, (f r) ^ 2) -
          2 * m * (∑ r : Fin L, f r) + (L : ℝ) * m ^ 2 := by
    calc
      (∑ r : Fin L, (f r - m) ^ 2) =
          ∑ r : Fin L, ((f r) ^ 2 - 2 * m * f r + m ^ 2) := by
            apply Finset.sum_congr rfl
            intro r _
            ring
      _ = (∑ r : Fin L, (f r) ^ 2) -
          2 * m * (∑ r : Fin L, f r) + (L : ℝ) * m ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum]
            simp
  have hformula :
      uniformVariance f =
        (∑ r : Fin L, (f r) ^ 2) / (L : ℝ) - m ^ 2 := by
    unfold uniformVariance
    change (∑ r : Fin L, (f r - m) ^ 2) / (L : ℝ) = _
    rw [hsum]
    dsimp [m, uniformMean]
    field_simp [hLreal]
    ring
  have hpoint (r : Fin L) : (f r) ^ 2 ≤ f r := by
    nlinarith [hf0 r, hf1 r]
  have hsumSquares :
      (∑ r : Fin L, (f r) ^ 2) ≤ ∑ r : Fin L, f r :=
    Finset.sum_le_sum fun r _ => hpoint r
  have haverageSquares :
      (∑ r : Fin L, (f r) ^ 2) / (L : ℝ) ≤ m := by
    dsimp [m, uniformMean]
    exact (div_le_div_iff_of_pos_right hLpos).2 hsumSquares
  have hparabola : m - m ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (m - 1 / 2)]
  rw [hformula]
  linarith

private theorem offsetAverage_centered_mul_ne {H L : ℕ}
    (hL : 0 < L) {i j : Fin H} (hij : i ≠ j)
    (f g : Fin L → ℝ) :
    offsetAverage (fun offset =>
      (f (offset i) - uniformMean f) *
        (g (offset j) - uniformMean g)) = 0 := by
  rw [offsetAverage_pair_coordinate hL hij
    (fun r => f r - uniformMean f)
    (fun r => g r - uniformMean g)]
  rw [centered_sum_eq_zero hL, centered_sum_eq_zero hL]
  simp

private theorem offsetVariance_average_coordinates_le
    {H L : ℕ} (hH : 0 < H) (hL : 0 < L)
    (f : Fin H → Fin L → ℝ)
    (hf0 : ∀ i r, 0 ≤ f i r) (hf1 : ∀ i r, f i r ≤ 1) :
    offsetVariance
        (fun offset => (∑ i : Fin H, f i (offset i)) / (H : ℝ)) ≤
      1 / (4 * (H : ℝ)) := by
  classical
  let m : Fin H → ℝ := fun i => uniformMean (f i)
  let z : (Fin H → Fin L) → Fin H → ℝ := fun offset i =>
    f i (offset i) - m i
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hHreal : (H : ℝ) ≠ 0 := hHpos.ne'
  have haverage :
      offsetAverage
          (fun offset => (∑ i : Fin H, f i (offset i)) / (H : ℝ)) =
        (∑ i : Fin H, m i) / (H : ℝ) := by
    rw [offsetAverage_div, offsetAverage_sum]
    apply congrArg (fun x : ℝ => x / (H : ℝ))
    apply Finset.sum_congr rfl
    intro i _
    exact offsetAverage_coordinate hL i (f i)
  have hcenter (offset : Fin H → Fin L) :
      (∑ i : Fin H, f i (offset i)) / (H : ℝ) -
          (∑ i : Fin H, m i) / (H : ℝ) =
        (∑ i : Fin H, z offset i) / (H : ℝ) := by
    dsimp [z]
    rw [← sub_div, ← Finset.sum_sub_distrib]
  have hsquare :
      offsetAverage (fun offset => (∑ i : Fin H, z offset i) ^ 2) =
        ∑ i : Fin H, ∑ j : Fin H,
          offsetAverage (fun offset => z offset i * z offset j) := by
    calc
      offsetAverage (fun offset => (∑ i : Fin H, z offset i) ^ 2) =
          offsetAverage (fun offset => ∑ i : Fin H, ∑ j : Fin H,
            z offset i * z offset j) := by
        apply congrArg offsetAverage
        funext offset
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = ∑ i : Fin H, ∑ j : Fin H,
          offsetAverage (fun offset => z offset i * z offset j) := by
        rw [offsetAverage_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [offsetAverage_sum]
  have hdiag (i : Fin H) :
      offsetAverage (fun offset => z offset i * z offset i) =
        uniformVariance (f i) := by
    calc
      offsetAverage (fun offset => z offset i * z offset i) =
          offsetAverage
            (fun offset => (f i (offset i) - uniformMean (f i)) ^ 2) := by
        apply congrArg offsetAverage
        funext offset
        simp [z, m, pow_two]
      _ = uniformVariance (f i) := by
        simpa [uniformVariance] using
          offsetAverage_coordinate hL i
            (fun r => (f i r - uniformMean (f i)) ^ 2)
  have hoffdiag (i j : Fin H) (hij : i ≠ j) :
      offsetAverage (fun offset => z offset i * z offset j) = 0 := by
    simpa [z, m] using
      offsetAverage_centered_mul_ne hL hij (f i) (f j)
  have hdouble :
      (∑ i : Fin H, ∑ j : Fin H,
        offsetAverage (fun offset => z offset i * z offset j)) =
      ∑ i : Fin H, uniformVariance (f i) := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ j : Fin H,
        offsetAverage (fun offset => z offset i * z offset j)) =
          offsetAverage (fun offset => z offset i * z offset i) := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro j _ hji
          exact hoffdiag i j (Ne.symm hji)
        · simp
      _ = uniformVariance (f i) := hdiag i
  have hsumVariance :
      (∑ i : Fin H, uniformVariance (f i)) ≤
        (H : ℝ) * (1 / 4) := by
    calc
      (∑ i : Fin H, uniformVariance (f i)) ≤
          ∑ _i : Fin H, (1 / 4 : ℝ) := by
        exact Finset.sum_le_sum fun i _ =>
          uniformVariance_le_quarter hL (f i) (hf0 i) (hf1 i)
      _ = (H : ℝ) * (1 / 4) := by simp
  unfold offsetVariance
  rw [haverage]
  calc
    offsetAverage (fun offset =>
        ((∑ i : Fin H, f i (offset i)) / (H : ℝ) -
          (∑ i : Fin H, m i) / (H : ℝ)) ^ 2) =
        offsetAverage (fun offset =>
          ((∑ i : Fin H, z offset i) / (H : ℝ)) ^ 2) := by
      apply congrArg offsetAverage
      funext offset
      rw [hcenter]
    _ = offsetAverage (fun offset =>
          (∑ i : Fin H, z offset i) ^ 2) / (H : ℝ) ^ 2 := by
      rw [← offsetAverage_div]
      apply congrArg offsetAverage
      funext offset
      rw [div_pow]
    _ = (∑ i : Fin H, uniformVariance (f i)) / (H : ℝ) ^ 2 := by
      rw [hsquare, hdouble]
    _ ≤ ((H : ℝ) * (1 / 4)) / (H : ℝ) ^ 2 :=
      (div_le_div_iff_of_pos_right (pow_pos hHpos 2)).2 hsumVariance
    _ = 1 / (4 * (H : ℝ)) := by
      field_simp [hHreal]

/-- A single block coordinate of the selected empirical law has variance at
most `1/(4H)`. This is the coordinate variance estimate in the finite
painting proof of Kamae (1973), Theorem 3, p. 139. -/
theorem randomOffset_variance {B : Type*}
 [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ)
    (hL : 0 < L) (hQ : 2 ≤ Q) (hH : 0 < H)
    (v : Fin L → B) :
    offsetVariance
        (fun offset => selectedSecondLaw t a L Q H offset v) ≤
      1 / (4 * (H : ℝ)) := by
  have hfun :
      (fun offset => selectedSecondLaw t a L Q H offset v) =
        fun offset =>
          (∑ i : Fin H, macroHitFraction t a L Q H i (offset i) v) /
            (H : ℝ) := by
    funext offset
    exact selectedSecondLaw_eq_macro_average t a L Q H hH hQ offset v
  rw [hfun]
  exact offsetVariance_average_coordinates_le hH hL
    (fun i r => macroHitFraction t a L Q H i r v)
    (fun i r => macroHitFraction_nonneg t a L Q H i r v)
    (fun i r => macroHitFraction_le_one t a L Q H hQ i r v)

private noncomputable def uniformOffsetLaw {H L : ℕ} :
    (Fin H → Fin L) → ℝ :=
  fun _ => (Fintype.card (Fin H → Fin L) : ℝ)⁻¹

private theorem finiteExpectation_uniformOffsetLaw {H L : ℕ}
    (F : (Fin H → Fin L) → ℝ) :
    finiteExpectation (uniformOffsetLaw (H := H) (L := L)) F =
      offsetAverage F := by
  classical
  unfold finiteExpectation uniformOffsetLaw offsetAverage
  simp only [div_eq_mul_inv]
  calc
    (∑ offset : Fin H → Fin L,
      (Fintype.card (Fin H → Fin L) : ℝ)⁻¹ * F offset) =
        (Fintype.card (Fin H → Fin L) : ℝ)⁻¹ *
          ∑ offset : Fin H → Fin L, F offset := by
      rw [Finset.mul_sum]
    _ = (∑ offset : Fin H → Fin L, F offset) *
        (Fintype.card (Fin H → Fin L) : ℝ)⁻¹ := by ring

private theorem finiteVariance_uniformOffsetLaw {H L : ℕ}
    (F : (Fin H → Fin L) → ℝ) :
    finiteVariance (uniformOffsetLaw (H := H) (L := L)) F =
      offsetVariance F := by
  unfold finiteVariance offsetVariance
  rw [finiteExpectation_uniformOffsetLaw]
  rw [finiteExpectation_uniformOffsetLaw]

private theorem uniformOffsetLaw_nonneg {H L : ℕ}
    (offset : Fin H → Fin L) :
    0 ≤ uniformOffsetLaw (H := H) (L := L) offset := by
  unfold uniformOffsetLaw
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

private theorem uniformOffsetLaw_sum_eq_one {H L : ℕ} (hL : 0 < L) :
    ∑ offset : Fin H → Fin L,
      uniformOffsetLaw (H := H) (L := L) offset = 1 := by
  classical
  let : Nonempty (Fin H → Fin L) := ⟨fun _ => ⟨0, hL⟩⟩
  have hcardNat : Fintype.card (Fin H → Fin L) ≠ 0 := Fintype.card_ne_zero
  have hcard : (Fintype.card (Fin H → Fin L) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcardNat
  unfold uniformOffsetLaw
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

/-- There is a simultaneous offset choice whose selected second-coordinate law
is within `β` in finite `L¹` of the macroblock-core law. This is the finite
Chebyshev and union-bound step in Kamae (1973), Theorem 3, p. 139. -/
theorem randomOffsets_exist_lOne {B : Type*}
    [Fintype B] [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ)
    (hL : 0 < L) (hH : 0 < H) (hQ : 2 ≤ Q)
    {β : ℝ} (hβ : 0 < β)
    (hconcentration :
      (Fintype.card B : ℝ) ^ L * (Fintype.card B : ℝ) ^ (2 * L) <
        4 * (H : ℝ) * β ^ 2) :
    ∃ offset : Fin H → Fin L,
      finiteLOne
          (selectedSecondLaw t a L Q H offset)
          (macroCoreLaw t a L Q H) ≤ β := by
  classical
  cases isEmpty_or_nonempty B with
  | inl hB =>
      let : IsEmpty B := hB
      let : IsEmpty (Fin L → B) :=
        ⟨fun f => isEmptyElim (f ⟨0, hL⟩)⟩
      refine ⟨fun _ => ⟨0, hL⟩, ?_⟩
      simpa [finiteLOne] using hβ.le
  | inr hB =>
      let : Nonempty B := hB
      let C : ℝ := (Fintype.card B : ℝ) ^ L
      let ε : ℝ := β / C
      let E : (Fin L → B) → (Fin H → Fin L) → Prop := fun v offset =>
        ε ≤ |selectedSecondLaw t a L Q H offset v -
          macroCoreLaw t a L Q H v|
      have hcardB : 0 < Fintype.card B := Fintype.card_pos
      have hCpos : 0 < C := by
        dsimp [C]
        exact pow_pos (Nat.cast_pos.mpr hcardB) L
      have hε : 0 < ε := div_pos hβ hCpos
      have hp0 : ∀ offset : Fin H → Fin L,
          0 ≤ uniformOffsetLaw (H := H) (L := L) offset :=
        uniformOffsetLaw_nonneg
      have hp1 :
          ∑ offset : Fin H → Fin L,
            uniformOffsetLaw (H := H) (L := L) offset = 1 :=
        uniformOffsetLaw_sum_eq_one hL
      have hmean (v : Fin L → B) :
          offsetAverage
              (fun offset => selectedSecondLaw t a L Q H offset v) =
            macroCoreLaw t a L Q H v := by
        exact congrFun
          (offsetAverage_selectedSecondLaw t a L Q H hL hH hQ) v
      have hchebyshev (v : Fin L → B) :
          finiteEventMass (uniformOffsetLaw (H := H) (L := L)) (E v) ≤
            (1 / (4 * (H : ℝ))) / ε ^ 2 := by
        have hraw := finite_chebyshev
          (uniformOffsetLaw (H := H) (L := L))
          (fun offset => selectedSecondLaw t a L Q H offset v)
          hp0 hp1 hε
        have hvar := randomOffset_variance t a L Q H hL hQ hH v
        have hvarEq := finiteVariance_uniformOffsetLaw
          (fun offset => selectedSecondLaw t a L Q H offset v)
        calc
          finiteEventMass (uniformOffsetLaw (H := H) (L := L)) (E v) =
              finiteEventMass (uniformOffsetLaw (H := H) (L := L))
                (fun offset => ε ≤
                  |selectedSecondLaw t a L Q H offset v -
                    finiteExpectation (uniformOffsetLaw (H := H) (L := L))
                      (fun offset => selectedSecondLaw t a L Q H offset v)|) := by
            unfold finiteEventMass
            apply Finset.sum_congr rfl
            intro offset _
            dsimp [E]
            rw [finiteExpectation_uniformOffsetLaw, hmean]
          _ ≤ finiteVariance (uniformOffsetLaw (H := H) (L := L))
                (fun offset => selectedSecondLaw t a L Q H offset v) /
              ε ^ 2 := hraw
          _ = offsetVariance
                (fun offset => selectedSecondLaw t a L Q H offset v) /
              ε ^ 2 := by rw [hvarEq]
          _ ≤ (1 / (4 * (H : ℝ))) / ε ^ 2 :=
            (div_le_div_iff_of_pos_right (pow_pos hε 2)).2 hvar
      have hunionBound :
          finiteEventMass (uniformOffsetLaw (H := H) (L := L))
              (fun offset => ∃ v, E v offset) ≤
            ∑ v : Fin L → B,
              (1 / (4 * (H : ℝ))) / ε ^ 2 := by
        calc
          finiteEventMass (uniformOffsetLaw (H := H) (L := L))
              (fun offset => ∃ v, E v offset) ≤
              ∑ v : Fin L → B,
                finiteEventMass (uniformOffsetLaw (H := H) (L := L)) (E v) :=
            finiteEventMass_iUnion_le
              (uniformOffsetLaw (H := H) (L := L)) hp0 E
          _ ≤ ∑ v : Fin L → B,
              (1 / (4 * (H : ℝ))) / ε ^ 2 :=
            Finset.sum_le_sum fun v _ => hchebyshev v
      have hcardWords :
          (Fintype.card (Fin L → B) : ℝ) = C := by
        simp [C]
      have hlarge' :
          C * C ^ 2 < 4 * (H : ℝ) * β ^ 2 := by
        simpa [C, two_mul, pow_add, pow_two, mul_assoc] using hconcentration
      have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
      have hdenpos : 0 < 4 * (H : ℝ) * β ^ 2 := by positivity
      have hmassLt :
          finiteEventMass (uniformOffsetLaw (H := H) (L := L))
              (fun offset => ∃ v, E v offset) < 1 := by
        apply lt_of_le_of_lt hunionBound
        calc
          (∑ _v : Fin L → B,
              (1 / (4 * (H : ℝ))) / ε ^ 2) =
              C * ((1 / (4 * (H : ℝ))) / ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardWords]
          _ = (C * C ^ 2) / (4 * (H : ℝ) * β ^ 2) := by
            dsimp [ε]
            field_simp [hCpos.ne', hβ.ne', hHpos.ne']
          _ < 1 := (div_lt_one hdenpos).2 hlarge'
      have hexists : ∃ offset : Fin H → Fin L, ∀ v, ¬ E v offset := by
        by_contra hnot
        have hall : ∀ offset : Fin H → Fin L, ∃ v, E v offset := by
          intro offset
          by_contra hnone
          apply hnot
          refine ⟨offset, ?_⟩
          intro v hv
          exact hnone ⟨v, hv⟩
        have hmassEq :
            finiteEventMass (uniformOffsetLaw (H := H) (L := L))
                (fun offset => ∃ v, E v offset) = 1 := by
          unfold finiteEventMass
          calc
            (∑ offset : Fin H → Fin L,
              if (∃ v, E v offset) then
                uniformOffsetLaw (H := H) (L := L) offset else 0) =
                ∑ offset : Fin H → Fin L,
                  uniformOffsetLaw (H := H) (L := L) offset := by
              apply Finset.sum_congr rfl
              intro offset _
              simp [hall offset]
            _ = 1 := hp1
        linarith
      obtain ⟨offset, hoffset⟩ := hexists
      refine ⟨offset, ?_⟩
      have hcoordinate (v : Fin L → B) :
          |selectedSecondLaw t a L Q H offset v -
            macroCoreLaw t a L Q H v| < ε := by
        exact lt_of_not_ge (hoffset v)
      unfold finiteLOne
      have hnonempty : (Finset.univ : Finset (Fin L → B)).Nonempty :=
        Finset.univ_nonempty
      have hsumLt :
          (∑ v : Fin L → B,
            |selectedSecondLaw t a L Q H offset v -
              macroCoreLaw t a L Q H v|) <
            ∑ _v : Fin L → B, ε := by
        exact Finset.sum_lt_sum_of_nonempty hnonempty
          (fun v _ => hcoordinate v)
      apply le_of_lt
      calc
        (∑ v : Fin L → B,
          |selectedSecondLaw t a L Q H offset v -
            macroCoreLaw t a L Q H v|) <
            ∑ _v : Fin L → B, ε := hsumLt
        _ = C * ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardWords]
        _ = β := by
          dsimp [ε]
          field_simp [hCpos.ne']

end

end Agafonov.Kamae1973
