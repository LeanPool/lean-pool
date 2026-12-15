/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call41PaddedReadback

/-! Close Call 35's per-row premise with a single constructive
classification for both physical graphs. -/

@[expose] public section
namespace C173.Call41

open Call05 (rookAdj shrikhandeAdj goodAdj spectral_inputs)
open Call32 (Pattern picksK4 fullMask selectedWeights)
open Call35 (Row classReadback staticWickNative identityPairs)
/-- Use zero for a quotient loop, otherwise the actual padded four-seat mask.
Even a smaller quotient can use the four-seat table; unused seats are isolated. -/
noncomputable def literalClass {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4) : Pattern := by
  classical
  exact if hasLoop r hn then .zero else .four (rowMask r hn)

/-- Reciprocal of the positive isolated-seat count, restoring the original
unpadded count even at original order zero, one or two. -/
noncomputable def literalScale {R : Type} [Lean.Grind.Field R] {n : Nat}
    (r : Row (Fin n)) (hn : n ≤ 4) : R :=
  (OfNat.ofNat (α := R) (padding r hn).length)⁻¹

/-- Exact Call 35 classReadback for every arbitrary repeated-occurrence row.
The character-zero field is the coefficient field, not a graph premise. -/
theorem literal_classReadback {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 0]
    {n : Nat} (adj : Nat → Nat → Bool) (good : goodAdj adj = true)
    (r : Row (Fin n)) (hn : n ≤ 4) :
    classReadback adj (Call35.nativeSites n) adj r (literalClass r hn) (literalScale (R:=R) r hn) := by
  classical
  unfold classReadback literalClass literalScale
  by_cases hl : hasLoop r hn
  · rw [ite_eq_left hl, literal_count_of_loop adj good r hn hl]
    change (0 : R) = 0 * _
    exact (Lean.Grind.Semiring.zero_mul _).symm
  · rw [ite_eq_right hl]
    change _ = OfNat.ofNat (α := R) (Call32.homFour adj (rowMask r hn)) * _
    rw [homFour_eq_literal_mul_padding adj good r hn hl, Lean.Grind.Semiring.ofNat_mul]
    have hp : (OfNat.ofNat (α := R) (padding r hn).length) ≠ 0 := by
      intro hz
      have hz' := (Lean.Grind.IsCharP.ofNat_eq_zero_iff (α := R) 0 _).1 hz
      rw [Nat.mod_zero] at hz'
      exact Nat.ne_of_gt (padding_length_pos r hn) hz'
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel hp, Lean.Grind.Semiring.mul_one]

/-- When all seats are live, each original label survives the quotient and
occupies its original coordinate, regardless of the representative choice. -/
theorem seat_identity_of_all_live {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4)
    (h : ∀ k, live r hn k) (i : Fin n) :
    seat r hn i = Fin.castLE hn i := by
  obtain ⟨j,hj⟩ := h (Fin.castLE hn i)
  have he : representative r (Quot.mk _ j) = i :=
    Fin.ext (congrArg (fun k : Fin 4 ↦ k.val) hj)
  have hq : Quot.mk (identityPairs r) i = Quot.mk _ j := by
    rw [← he]
    exact Classical.choose_spec (Quot.exists_rep (Quot.mk _ j))
  exact (seat_eq_iff r hn i j).2 hq |>.trans hj

/-- No strictly lower-order literal row can select the K4 flag pattern. -/
theorem lower_order_no_literalK4 {n : Nat} (r : Row (Fin n)) (hn : n < 4) :
    picksK4 (literalClass r (by omega)) = false := by
  classical
  unfold literalClass
  by_cases hl : hasLoop r (show n ≤ 4 by omega)
  · rw [ite_eq_left hl]
    rfl
  · rw [ite_eq_right hl]
    change decide (rowMask r (show n ≤ 4 by omega) = fullMask) = false
    apply decide_eq_false
    intro h
    have hall := fullMask_all_live r (show n ≤ 4 by omega) h
    obtain ⟨i,hi⟩ := hall ⟨n,hn⟩
    rw [seat_identity_of_all_live r (show n ≤ 4 by omega) hall i] at hi
    have hv := congrArg (fun k : Fin 4 ↦ k.val) hi
    have hb := i.isLt
    change i.val = n at hv
    omega

/-- A complete row has no padding multiplicity; every compared seat is live. -/
theorem fullMask_padding_one {n : Nat} (r : Row (Fin n)) (hn : n ≤ 4)
    (h : rowMask r hn = fullMask) : (padding r hn).length = 1 := by
  classical
  rw [padding, boxes_length]
  have hm : (fun k : Fin 4 ↦ (if live r hn k then [0] else Call05.verts).length) =
    (fun _ ↦ (1 : Nat)) := by
    funext k
    simp [fullMask_all_live r hn h k]
  rw [hm]
  decide

/-- Actual static native Wick contrast through quartic order with no
per-row classReadback hypotheses. This is before the physical Gibbs
normalizer and before identifying the selected literal row multiplicities. -/
theorem staticWickNative_literal_selection {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 0]
    (n : Nat) (hn : n ≤ 4) (m u b c : R) :
    staticWickNative rookAdj n m u b c - staticWickNative shrikhandeAdj n m u b c =
      192 * selectedWeights
        ((Call35.coloredRows (Call35.quarticCenters n).length (Call35.quarticCenters n)).map
          fun r ↦ (literalClass r hn, literalScale r hn *
            Call35.rowValue (fun _ ↦ m) (Call35.scalarCov u b c) r)) :=
  Call35.staticWickNative_contrast n m u b c
    (fun r ↦ literalClass r hn) (fun r ↦ literalScale r hn)
    (fun r _ ↦ literal_classReadback rookAdj spectral_inputs.1 r hn)
    (fun r _ ↦ literal_classReadback shrikhandeAdj spectral_inputs.2 r hn)

private theorem lower_weights_zero {R : Type} [Lean.Grind.Field R]
    (n : Nat) (hn : n < 4) (m u b c : R) (rs : List (Row (Fin n))) :
    selectedWeights (rs.map fun r ↦ (literalClass r (by omega), literalScale r (by omega) *
      Call35.rowValue (fun _ ↦ m) (Call35.scalarCov u b c) r)) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [selectedWeights, List.map_cons, List.sum_cons, lower_order_no_literalK4 r hn,
      Bool.false_eq_true, ↓reduceIte] at ih ⊢
    rw [ih]
    exact Lean.Grind.Semiring.add_zero 0

/-- The actual order-zero through order-three native static Wick contrasts
are equal, not merely equal for a supplied list of graph counts. -/
theorem staticWickNative_lower_equal {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 0]
    (n : Nat) (hn : n < 4) (m u b c : R) :
    staticWickNative rookAdj n m u b c = staticWickNative shrikhandeAdj n m u b c := by
  have he := staticWickNative_literal_selection n (by omega) m u b c
  rw [lower_weights_zero n hn, Lean.Grind.Semiring.mul_zero] at he
  grind

end C173.Call41
