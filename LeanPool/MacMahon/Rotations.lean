/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
-- Modified for Lean Pool integration.
module

public import LeanPool.MacMahon.Definitions

/-!
# Proper rotations and cube varieties
-/

@[expose] public section
namespace MacMahon

/-- Faces are +x, -x, +y, -y, +z, -z. -/
theorem faceOne_bound : 1 < 6 := by decide

/-- The face in the opposite coordinate direction. -/
def opposite (f : Fin 6) : Fin 6 :=
  if f.val % 2 = 0 then f + ⟨1, faceOne_bound⟩ else f - ⟨1, faceOne_bound⟩
/-- The face map determined by the images of the three positive coordinate axes. -/
def fromAxes (a b c : Fin 6) : Fin 6 → Fin 6 :=
  ![a, opposite a, b, opposite b, c, opposite c]

/-- Distinct coordinate axes and determinant +1. -/
def ValidAxes (a b c : Fin 6) : Prop :=
  a.val / 2 ≠ b.val / 2 ∧ a.val / 2 ≠ c.val / 2 ∧ b.val / 2 ≠ c.val / 2 ∧
  (a.val % 2 + b.val % 2 + c.val % 2) % 2 =
    ((if a.val / 2 > b.val / 2 then 1 else 0) +
     (if a.val / 2 > c.val / 2 then 1 else 0) +
     (if b.val / 2 > c.val / 2 then 1 else 0)) % 2
instance (a b c : Fin 6) : Decidable (ValidAxes a b c) := by
  unfold ValidAxes; infer_instance

/-- A face map induced by a determinant-positive signed-axis permutation. -/
def ProperRotation (r : Fin 6 → Fin 6) : Prop :=
  ∃ a b c, ValidAxes a b c ∧ r = fromAxes a b c

theorem rotation_table_valid : ∀ n : Fin 24,
    ValidAxes (rotations n 0) (rotations n 2) (rotations n 4) ∧
    rotations n = fromAxes (rotations n 0) (rotations n 2) (rotations n 4) := by
  decide +kernel

theorem rotation_table_complete : ∀ a b c : Fin 6, ValidAxes a b c →
    ∃ n : Fin 24, fromAxes a b c = rotations n := by decide +kernel

theorem proper_rotation_iff (r : Fin 6 → Fin 6) :
    ProperRotation r ↔ ∃ n : Fin 24, r = rotations n := by
  constructor
  · rintro ⟨a, b, c, h, rfl⟩
    exact rotation_table_complete a b c h
  · rintro ⟨n, rfl⟩
    exact ⟨_, _, _, rotation_table_valid n⟩

theorem rotations_bijective : ∀ n : Fin 24, Function.Bijective (rotations n) := by
  decide +kernel

theorem rotations_distinct : Function.Injective rotations := by decide +kernel

theorem face_colours_valid : ∀ i j : Label, i ≠ j →
    Function.Injective (faceColours i j) ∧ ∀ f : Fin 6, faceColours i j f ≠ 0 := by
  decide +kernel

/-- Read a successful Boolean check at any index of a finite range. -/
private theorem fin_range_all {n : ℕ} {check : Fin n → Bool}
    (i : Fin n) (h : (List.finRange n).all check = true) : check i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private theorem first_face_colour : ∀ i j : Label, i ≠ j → faceColours i j 0 = 1 := by
  decide +kernel

private theorem fixes_first_face : ∀ r : Fin 24, rotations r 0 = 0 → r.val < 4 := by
  decide +kernel

private def same_colours (i j u v : Label) (r : Fin 4) : Bool :=
  (List.finRange 6).all fun f =>
    faceColours i j (rotations (r.castLE (by decide)) f) == faceColours u v f

private theorem distinct_varieties_check :
    (List.finRange 6).all (fun i => (List.finRange 6).all fun j =>
      (List.finRange 6).all fun u => (List.finRange 6).all fun v =>
      (List.finRange 4).all fun r =>
        decide (i ≠ j ∧ u ≠ v ∧ same_colours i j u v r → i = u ∧ j = v)) = true := by
  decide +kernel

/-- Different Conway labels represent different rotation classes. -/
theorem varieties_distinct : ∀ i j : Label, i ≠ j → ∀ u v : Label, u ≠ v →
    ∀ r : Fin 24, (∀ f : Fin 6, faceColours i j (rotations r f) = faceColours u v f) →
    i = u ∧ j = v := by
  as_aux_lemma =>
    intro i j hij u v huv r h
    -- Both representatives place colour 1 at face 0, so the matching rotation fixes that face.
    have first_fixed : rotations r 0 = 0 :=
      (face_colours_valid i j hij).1 ((h 0).trans
        ((first_face_colour u v huv).trans (first_face_colour i j hij).symm))
    let index : Fin 4 := ⟨r.val, fixes_first_face r first_fixed⟩
    have checked := distinct_varieties_check |> fin_range_all i |> fin_range_all j |>
      fin_range_all u |> fin_range_all v |> fin_range_all index
    have same : same_colours i j u v index = true :=
      List.all_eq_true.mpr fun f _ => beq_iff_eq.mpr (h f)
    exact of_decide_eq_true checked ⟨hij, huv, same⟩

/-- The table groups rows by the first signed axis. In each group, the second signed axis
runs in order through the four directions outside the first coordinate axis. -/
private def rotation_index (first second : Fin 6) : Fin 24 :=
  let offset := if second.val / 2 < first.val / 2 then second.val else second.val - 2
  Fin.ofNat 24 (4 * first.val + offset)

private def preimage_face (r : Fin 24) (f : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun g => rotations r g == f).getD 0

private def inverse_index (r : Fin 24) : Fin 24 :=
  rotation_index (preimage_face r 0) (preimage_face r 2)

private theorem inverse_check :
    (List.finRange 24).all (fun r => (List.finRange 6).all fun f =>
      rotations r (rotations (inverse_index r) f) == f) = true := by
  decide +kernel

theorem rotation_inverse : ∀ r : Fin 24, ∃ s : Fin 24,
    ∀ f : Fin 6, rotations r (rotations s f) = f := by
  as_aux_lemma =>
    intro r
    refine ⟨inverse_index r, fun f => ?_⟩
    have checked := inverse_check |> fin_range_all r |> fin_range_all f
    exact beq_iff_eq.mp checked

private def composition_index (r s : Fin 24) : Fin 24 :=
  rotation_index (rotations r (rotations s 0)) (rotations r (rotations s 2))

/-- Decode the signed axes from the rotation index. The first two axes give the row
index and the orientation determines the sign of the remaining axis. -/
private def rotationFormula (r : Fin 24) (f : Fin 6) : Fin 6 :=
  let first := r.val / 4
  let offset := r.val % 4
  let second := if offset / 2 < first / 2 then offset else offset + 2
  let thirdAxis := 3 - (first / 2 + second / 2)
  let oddOrder := if (first / 2 + 1) % 3 = second / 2 then 0 else 1
  let third := 2 * thirdAxis + (first + second + oddOrder) % 2
  let positive := if f.val < 2 then first else if f.val < 4 then second else third
  Fin.ofNat 6 (positive ^^^ (f.val % 2))

private theorem rotationFormula_eq : ∀ r f, rotationFormula r f = rotations r f := by
  decide +kernel

/-- Replay composition using the arithmetic decoder, avoiding nested tuple lookups. -/
private theorem rotationFormula_composition_check :
    (List.finRange 24).all (fun r => (List.finRange 24).all fun s =>
      (List.finRange 6).all fun f =>
        rotationFormula
          (rotation_index (rotationFormula r (rotationFormula s 0))
            (rotationFormula r (rotationFormula s 2))) f ==
          rotationFormula r (rotationFormula s f)) = true := by
  decide +kernel

private theorem rotationFormula_composition_eq (r s : Fin 24) (f : Fin 6) :
    rotations (composition_index r s) f = rotations r (rotations s f) := by
  have checked := rotationFormula_composition_check |> fin_range_all r |>
    fin_range_all s |> fin_range_all f
  change rotations (rotation_index (rotations r (rotations s 0))
    (rotations r (rotations s 2))) f = _
  simpa only [rotationFormula_eq] using (beq_iff_eq.mp checked)

private theorem composition_check :
    (List.finRange 24).all (fun r => (List.finRange 24).all fun s =>
      (List.finRange 6).all fun f =>
        rotations (composition_index r s) f == rotations r (rotations s f)) = true := by
  as_aux_lemma =>
    exact List.all_eq_true.mpr fun r _ => List.all_eq_true.mpr fun s _ =>
      List.all_eq_true.mpr fun f _ => beq_iff_eq.mpr (rotationFormula_composition_eq r s f)

theorem rotation_composition : ∀ r s : Fin 24, ∃ t : Fin 24,
    ∀ f : Fin 6, rotations t f = rotations r (rotations s f) := by
  as_aux_lemma =>
    exact fun r s => ⟨composition_index r s, fun f =>
      beq_iff_eq.mp (composition_check |> fin_range_all r |> fin_range_all s |> fin_range_all f)⟩

private theorem exposed_faces_check :
    (List.finRange 8).all (fun k => (List.finRange 3).all fun d =>
      (exposedFaces k d).val == 2 * d.val + (k.val / 2^(2-d.val)) % 2) = true := by
  decide +kernel

/-- The three outward faces at each of the eight binary cube positions. -/
theorem exposed_face_rule : ∀ k : Slot, ∀ d : Fin 3,
    (exposedFaces k d).val = 2 * d.val + (k.val / 2^(2-d.val)) % 2 := by
  as_aux_lemma =>
    exact fun k d => beq_iff_eq.mp (exposed_faces_check |> fin_range_all k |> fin_range_all d)

end MacMahon
