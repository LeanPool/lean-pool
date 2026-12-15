/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteEmpiricalIntervals
public import Mathlib.Logic.Equiv.Prod

/-!
# Selected-block geometry and empirical laws

Macroblocks are divided into separated length-`L` slots, with one offset chosen
inside each macroblock. The resulting finite empirical laws and their coordinate
marginals are the geometric input to the offset-averaging argument in Kamae
(1973), Theorem 3, p. 139, finite painting lemmas 8–10.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- A selected block is specified by its macroblock and one of the first
`Q - 1` slots. This is the selected-block index in Kamae (1973), Theorem 3,
finite painting lemmas 8–10. -/
structure SelectedBlock (H Q : ℕ) where
  /-- Index of the macroblock containing the selected block. -/
  macroIdx : Fin H
  /-- Index of the selected block within its macroblock. -/
  slot : Fin (Q - 1)
deriving DecidableEq, Fintype

/-- The length-`L` block of a sequence beginning at `start`. -/
def blockAt {C : Type*} (x : ℕ → C) (start L : ℕ) : Fin L → C :=
  fun i => x (start + i)

/-- Physical start of a selected block in the macroblock geometry of Kamae
(1973), Theorem 3, finite painting lemmas 8–10. -/
def selectedBlockStart (a L Q : ℕ) {H : ℕ}
    (offset : Fin H → Fin L) (j : SelectedBlock H Q) : ℕ :=
  a + j.macroIdx * (Q * L) + offset j.macroIdx + j.slot * L

/-- Coordinate words are equivalent to words over the product alphabet. -/
def wordPairEquiv {A B : Type*} (L : ℕ) :
    ((Fin L → A) × (Fin L → B)) ≃ (Fin L → A × B) where
  toFun z i := (z.1 i, z.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv z := by ext i <;> rfl
  right_inv z := by funext i; exact Prod.eta (z i)

/-- Empirical law of the observed second-coordinate blocks at the selected
starts. -/
noncomputable def selectedSecondLaw {B : Type*} [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L) :
    (Fin L → B) → ℝ :=
  fun v =>
    (((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
      blockAt t (selectedBlockStart a L Q offset j) L = v).card : ℝ) /
      (Fintype.card (SelectedBlock H Q) : ℝ)

/-- Joint empirical law of assigned first-coordinate labels and observed
second-coordinate blocks. -/
noncomputable def selectedCoordinateLaw
    {A B : Type*} [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    ((Fin L → A) × (Fin L → B)) → ℝ :=
  fun z =>
    (((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
      label j = z.1 ∧
        blockAt t (selectedBlockStart a L Q offset j) L = z.2).card : ℝ) /
      (Fintype.card (SelectedBlock H Q) : ℝ)

/-- The same selected joint law, reindexed as words over the product alphabet. -/
noncomputable def selectedPairLaw
    {A B : Type*} [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    (Fin L → A × B) → ℝ :=
  reindexLaw (wordPairEquiv L)
    (selectedCoordinateLaw t a L Q H offset label)

/-- Empirical second-coordinate law over all admissible starts in the complete
macroblock cores. -/
noncomputable def macroCoreLaw {B : Type*} [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) : (Fin L → B) → ℝ :=
  fun v =>
    ((((Finset.univ : Finset (Fin H × Fin ((Q - 1) * L))).filter fun z =>
      blockAt t (a + z.1 * (Q * L) + z.2) L = v).card : ℕ) : ℝ) /
      ((H * ((Q - 1) * L) : ℕ) : ℝ)

private theorem selectedRemainder_lt
    (L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (offset : Fin H → Fin L) (j : SelectedBlock H Q) :
    (offset j.macroIdx : ℕ) + (j.slot : ℕ) * L < Q * L := by
  calc
    (offset j.macroIdx : ℕ) + (j.slot : ℕ) * L <
        L + (j.slot : ℕ) * L :=
      Nat.add_lt_add_right (offset j.macroIdx).isLt _
    _ = (j.slot : ℕ) * L + L := Nat.add_comm _ _
    _ = ((j.slot : ℕ) + 1) * L := by
      rw [Nat.add_mul, one_mul]
    _ ≤ (Q - 1) * L :=
      Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.slot.isLt)
    _ < Q * L :=
      Nat.mul_lt_mul_of_pos_right (by omega) hL

/-- Distinct selected-block indices give distinct physical starts. This is the
separation statement in Kamae (1973), Theorem 3, finite painting lemma 8. -/
theorem selectedBlockStart_injective
    (a L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (offset : Fin H → Fin L) :
    Function.Injective (selectedBlockStart a L Q offset) := by
  intro j k hstart
  rcases j with ⟨jm, js⟩
  rcases k with ⟨km, ks⟩
  let M : ℕ := Q * L
  let rj : ℕ := (offset jm : ℕ) + (js : ℕ) * L
  let rk : ℕ := (offset km : ℕ) + (ks : ℕ) * L
  have hM : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (by omega) hL
  have hrj : rj < M := by
    dsimp [rj, M]
    exact selectedRemainder_lt L Q H hL hQ offset ⟨jm, js⟩
  have hrk : rk < M := by
    dsimp [rk, M]
    exact selectedRemainder_lt L Q H hL hQ offset ⟨km, ks⟩
  have hbase : (jm : ℕ) * M + rj = (km : ℕ) * M + rk := by
    have hfull :
        a + ((jm : ℕ) * M + rj) =
          a + ((km : ℕ) * M + rk) := by
      simpa [selectedBlockStart, M, rj, rk, Nat.add_assoc] using hstart
    exact Nat.add_left_cancel hfull
  have quotient_eq (m r : ℕ) (hr : r < M) :
      (m * M + r) / M = m := by
    calc
      (m * M + r) / M = (r + M * m) / M := by
        rw [Nat.add_comm, Nat.mul_comm m M]
      _ = r / M + m := Nat.add_mul_div_left r m hM
      _ = m := by rw [Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmval : (jm : ℕ) = (km : ℕ) := by
    calc
      (jm : ℕ) = ((jm : ℕ) * M + rj) / M :=
        (quotient_eq (jm : ℕ) rj hrj).symm
      _ = ((km : ℕ) * M + rk) / M :=
        congrArg (fun n => n / M) hbase
      _ = (km : ℕ) := quotient_eq (km : ℕ) rk hrk
  have hm : jm = km := Fin.ext hmval
  subst km
  have hrem : rj = rk := Nat.add_left_cancel hbase
  have hmul : (js : ℕ) * L = (ks : ℕ) * L := by
    dsimp [rj, rk] at hrem
    exact Nat.add_left_cancel hrem
  have hsval : (js : ℕ) = (ks : ℕ) :=
    Nat.mul_right_cancel hL hmul
  have hs : js = ks := Fin.ext hsval
  subst ks
  rfl

private theorem sum_card_fibers
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (f : I → V) :
    ∑ v : V, ((Finset.univ : Finset I).filter fun i => f i = v).card =
      Fintype.card I := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem selectedBlock_card_ne_zero
    (H Q : ℕ) (hH : 0 < H) (hQ : 2 ≤ Q) :
    Fintype.card (SelectedBlock H Q) ≠ 0 := by
  let : Nonempty (SelectedBlock H Q) :=
    ⟨⟨⟨0, hH⟩, ⟨0, by omega⟩⟩⟩
  exact Fintype.card_ne_zero

/-- The empirical second-coordinate masses at selected starts sum to one. This
is the normalization statement in Kamae (1973), Theorem 3, finite painting
lemma 8. -/
theorem selectedSecondLaw_sum_eq_one {B : Type*}
    [Fintype B] [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (hH : 0 < H) (hQ : 2 ≤ Q)
    (offset : Fin H → Fin L) :
    ∑ v, selectedSecondLaw t a L Q H offset v = 1 := by
  classical
  have hcountNat :=
    sum_card_fibers
      (fun j : SelectedBlock H Q =>
        blockAt t (selectedBlockStart a L Q offset j) L)
  have hcountReal :
      (∑ v : Fin L → B,
        (((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
          blockAt t (selectedBlockStart a L Q offset j) L = v).card : ℝ)) =
        (Fintype.card (SelectedBlock H Q) : ℝ) := by
    rw [← Nat.cast_sum, hcountNat]
  have hcard : (Fintype.card (SelectedBlock H Q) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (selectedBlock_card_ne_zero H Q hH hQ)
  unfold selectedSecondLaw
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, hcountReal, mul_inv_cancel₀ hcard]

private theorem sum_labeled_fiber_card
    {I U V : Type*} [Fintype I] [Fintype U]
    [DecidableEq U] [DecidableEq V]
    (label : I → U) (observed : I → V) (v : V) :
    ∑ u : U,
        ((Finset.univ : Finset I).filter fun i =>
          label i = u ∧ observed i = v).card =
      ((Finset.univ : Finset I).filter fun i => observed i = v).card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hv : observed i = v
  · simp [hv]
  · simp [hv]

/-- The second marginal of the selected coordinate law is exactly the empirical
law of the observed blocks. This is the marginal identity in Kamae (1973),
Theorem 3, finite painting lemma 8. -/
theorem selectedCoordinateLaw_snd {A B : Type*}
    [Fintype A] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (_hH : 0 < H) (_hQ : 2 ≤ Q)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    finiteSndMarginal
        (selectedCoordinateLaw t a L Q H offset label) =
      selectedSecondLaw t a L Q H offset := by
  classical
  funext v
  have hcountNat :=
    sum_labeled_fiber_card label
      (fun j : SelectedBlock H Q =>
        blockAt t (selectedBlockStart a L Q offset j) L) v
  have hcountReal :
      (∑ u : Fin L → A,
        (((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
          label j = u ∧
            blockAt t (selectedBlockStart a L Q offset j) L = v).card : ℝ)) =
        (((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
          blockAt t (selectedBlockStart a L Q offset j) L = v).card : ℝ) := by
    rw [← Nat.cast_sum, hcountNat]
  unfold finiteSndMarginal selectedCoordinateLaw selectedSecondLaw
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, hcountReal]

/-- The selected pair law over product-alphabet words is normalized. This is
the joint-law normalization in Kamae (1973), Theorem 3, finite painting lemma
8. -/
theorem selectedPairLaw_sum_eq_one {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (hH : 0 < H) (hQ : 2 ≤ Q)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    ∑ z, selectedPairLaw t a L Q H offset label z = 1 := by
  classical
  calc
    (∑ z, selectedPairLaw t a L Q H offset label z) =
        ∑ uv,
          selectedCoordinateLaw t a L Q H offset label uv := by
      unfold selectedPairLaw reindexLaw
      exact (wordPairEquiv L).symm.sum_comp
        (selectedCoordinateLaw t a L Q H offset label)
    _ = ∑ v : Fin L → B,
        finiteSndMarginal
          (selectedCoordinateLaw t a L Q H offset label) v := by
      simp only [finiteSndMarginal, Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = ∑ v : Fin L → B, selectedSecondLaw t a L Q H offset v := by
      rw [selectedCoordinateLaw_snd t a L Q H hH hQ offset label]
    _ = 1 := selectedSecondLaw_sum_eq_one t a L Q H hH hQ offset

/-- Reindexing the coordinate-pair form of a block-family law recovers its law
on words over the product alphabet. -/
theorem reindex_pairLaw_eq_law {A B : Type*}
    [Fintype A] [Fintype B]
    (ν : BlockFamily (A × B)) (L : ℕ) :
    reindexLaw (wordPairEquiv L) (ν.pairLaw L) = ν.law L := by
  funext z
  change ν.law L (fun i => ((z i).1, (z i).2)) = ν.law L z
  apply congrArg (ν.law L)
  funext i
  exact Prod.eta (z i)

end

end Agafonov.Kamae1973
