/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import Mathlib.Tactic.Ring

/-! Translating modified fields and admissible option kinds (pl:3482–3489, pl:4652). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem options_shift_inLayer (L : ℕ) (hL : 1 ≤ L) (i k s : ℤ) (e : Edge 1) :
    InLayer L (i + k) (edgeShift (vtx (k * L) s) e) ↔ InLayer L i e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change (¬ (x.1 + k * L = y.1 + k * L ∧ (L : ℤ) ∣ min (x.1 + k * L) (y.1 + k * L)) ∧
        min (x.1 + k * L) (y.1 + k * L) / (L : ℤ) = i + k) ↔
      (¬ (x.1 = y.1 ∧ (L : ℤ) ∣ min x.1 y.1) ∧ min x.1 y.1 / (L : ℤ) = i)
    have hne : (L : ℤ) ≠ 0 := by omega
    have hmin : min (x.1 + k * L) (y.1 + k * L) = min x.1 y.1 + k * L := by omega
    rw [hmin, Int.add_mul_ediv_right _ _ hne, dvd_add_left (dvd_mul_left (L : ℤ) k)]
    simp only [add_left_inj]

private theorem options_shift_midpoint (a b : ℤ) (e : Edge 1) :
    edgeMidpoint (edgeShift (vtx a b) e) =
      ((edgeMidpoint e).1 + (a : ℝ), (edgeMidpoint e).2 + (b : ℝ)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change ((((x.1 + a + (y.1 + a) : ℤ) : ℝ) / 2),
        (((x.2 0 + b + (y.2 0 + b) : ℤ) : ℝ) / 2)) =
      ((((x.1 + y.1 : ℤ) : ℝ) / 2) + a, (((x.2 0 + y.2 0 : ℤ) : ℝ) / 2) + b)
    apply Prod.ext <;> push_cast <;> ring

private theorem options_shift_cutoff (L : ℕ) (t : ℝ) (i k s : ℤ) (z : EReal) (e : Edge 1) :
    BelowCutoff L t (i + k) (z + ((s : ℝ) : EReal)) (edgeShift (vtx (k * L) s) e) ↔
      BelowCutoff L t i z e := by
  unfold BelowCutoff
  rw [options_shift_midpoint]
  have h : (edgeMidpoint e).2 + (s : ℝ) -
        t * ((edgeMidpoint e).1 + ((k * (L : ℤ) : ℤ) : ℝ) - ((i + k : ℤ) : ℝ) * L) =
      (edgeMidpoint e).2 - t * ((edgeMidpoint e).1 - (i : ℝ) * L) + s := by
    push_cast
    ring
  rw [h, EReal.coe_add, add_right_comm z]
  exact (EReal.addLECancellable_coe (s : ℝ)).add_le_add_iff_right

private theorem options_edgeShift_comp (a b c d : ℤ) (e : Edge 1) :
    edgeShift (vtx a b) (edgeShift (vtx c d) e) = edgeShift (vtx (c + a) (d + b)) e := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    apply Subtype.ext
    change s((x + vtx c d) + vtx a b, (y + vtx c d) + vtx a b) =
      s(x + vtx (c + a) (d + b), y + vtx (c + a) (d + b))
    simp only [add_assoc]
    rfl

/-- (CG-OPTIONS) Modified layers commute with translations by `(kL, s)`. -/
theorem modLayer_edgeShift (L : ℕ) (hL : 1 ≤ L) (t : ℝ) (d : ℕ) (i k s : ℤ) (z : EReal) (ω aux :
  Config 1)
    (e : Edge 1) :
    modLayer L t d (i + k) (z + ((s : ℝ) : EReal)) (fun f => ω (edgeShift (vtx (-(k * L)) (-s)) f))
        (fun f => aux (edgeShift (vtx (-(k * L)) (-s)) f)) (edgeShift (vtx (k * L) s) e) =
      modLayer L t d i z ω aux e := by
  have hcomm : edgeShift (vtx 0 d) (edgeShift (vtx (k * L) s) e) =
      edgeShift (vtx (k * L) s) (edgeShift (vtx 0 d) e) := by
    rw [options_edgeShift_comp, options_edgeShift_comp, add_zero, zero_add, add_comm s]
  have hinv (f : Edge 1) : edgeShift (vtx (-(k * L)) (-s)) (edgeShift (vtx (k * L) s) f) = f := by
    rw [options_edgeShift_comp, add_neg_cancel, add_neg_cancel]
    obtain ⟨f, hf⟩ := f
    induction f using Sym2.ind with
    | mk x y =>
      apply Subtype.ext
      change s(x + vtx 0 0, y + vtx 0 0) = s(x, y)
      have hzero : vtx 0 0 = 0 := rfl
      simp only [hzero, add_zero]
  classical
  have hl := options_shift_inLayer L hL i k s e
  have hc := options_shift_cutoff L t i k s z e
  have hd := options_shift_cutoff L t i k s z (edgeShift (vtx 0 d) e)
  rw [← hcomm] at hd
  unfold modLayer
  by_cases he : InLayer L i e
  · rw [ite_eq_left he, ite_eq_left (hl.mpr he)]
    by_cases hde : BelowCutoff L t i z (edgeShift (vtx 0 d) e)
    · rw [ite_eq_left hde, ite_eq_left (hd.mpr hde), hcomm]
      simp only [hinv]
    · rw [ite_eq_right hde, ite_eq_right (mt hd.mp hde)]
      by_cases hce : BelowCutoff L t i z e
      · simp only [ite_eq_left hce, ite_eq_left (hc.mpr hce), hinv]
      · simp only [ite_eq_right hce, ite_eq_right (mt hc.mp hce), hinv]
  · simp only [ite_eq_right he, ite_eq_right (mt hl.mp he), hinv]

/-- (CG-OPTIONS) Admissible kinds translate with the cell. -/
theorem OptionKind.isAdmissible_shift (d : ℕ) (j j' : ℤ) (κ : OptionKind)
    (hκ : κ.IsAdmissible (siteCell d j)) : (κ.shift ((j' - j) * d)).IsAdmissible (siteCell d j') :=
      by
  rcases hκ with ⟨hcut, hdisp⟩ | ⟨z, hz, hcut, hdisp⟩
  · exact Or.inl ⟨by simp only [OptionKind.shift, hcut, Option.map_none], hdisp⟩
  · refine Or.inr ⟨z + (j' - j) * d, ?_, ?_, hdisp⟩
    · simp only [siteCell, Finset.mem_Ico] at hz ⊢
      rw [add_mul] at hz ⊢
      simp only [one_mul, sub_mul]
      omega
    · simp only [OptionKind.shift, hcut, Option.map_some, Int.cast_add, EReal.coe_add]

end FPPCurvature
