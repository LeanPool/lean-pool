/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568GeoFit
public import LeanPool.SunFourSquareCubic.A273568Labels

/-! # Normalize -/

@[expose] public section

namespace Sun273568.Geo

lemma unit (m : ℕ) (hm : m % 11 ≠ 0) : (2 * (m : ℤ) ^ 3) ^ 10 ≡ 1 [ZMOD 11] := by
  have h := List.all_eq_true.mp units (m % 11) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
  have eq := (h.resolve_left hm).2
  have p : ((2 * ((m % 11 : ℕ):ℤ) ^ 3) ^ 10) % 11 = (1 : ℤ) := by exact_mod_cast eq
  have hx : (m : ℤ) ≡ ((m % 11 : ℕ) : ℤ) [ZMOD 11] := by unfold Int.ModEq; omega
  exact (((Int.ModEq.refl 2).mul (hx.pow 3)).pow 10).trans (by unfold Int.ModEq; omega)

lemma normalize (u : Vec) (t : ℤ) (h : t ^ 10 ≡ 1 [ZMOD 11]) (hu : (dot u u + t ^ 2) % 11 = 0) :
    ∃ x v : Vec, x ∈ labels ∧ dot v v = dot u u ∧ Aligned x v t := by
  let w := scale (t ^ 9) u
  have h1 : dot u u ≡ -(t ^ 2) [ZMOD 11] := by unfold Int.ModEq; omega
  have h2 : dot w w ≡ -1 [ZMOD 11] := by
    unfold w
    rw [dot_scale,scale_dot]
    calc
      _ ≡ t ^ 9 * (t ^ 9 * (-(t ^ 2))) [ZMOD 11] :=
        (Int.ModEq.refl _).mul ((Int.ModEq.refl _).mul h1)
      _ = -(t ^ 10) ^ 2 := by ring
      _ ≡ -(1 : ℤ) ^ 2 [ZMOD 11] := (h.pow 2).neg
      _ = -1 := by norm_num
  have hp := List.all_eq_true.mp picked (pack 11 w) (List.mem_range.mpr (pack11 w).1)
  rw [pick,(pack11 w).2,Bool.or_eq_true] at hp
  have hh := (cut_dot 11 w w).trans h2
  have he : dot (cut 11 w) (cut 11 w) % 11 = 10 := by unfold Int.ModEq at hh; omega
  simp only [he,bne_self_eq_false,Bool.false_eq_true,false_or,List.any_eq_true,
    List.contains_iff_mem] at hp
  obtain ⟨P,hP,hx⟩ := hp
  have ho := orth_ok (List.all_eq_true.mp good_syms P hP)
  refine ⟨_,act P u,hx,RotationStep.norm (by decide : (1 : ℤ) ≠ 0) ho (by simp [scale]),?_⟩
  intro f
  have ha := cut_right 11 f (act P (cut 11 w))
  rw [← right_dot] at ha
  have hb := ha.trans (cut_right 11 (right f P) w)
  unfold w at hb
  rw [scale_dot,right_dot] at hb
  apply Int.ModEq.symm
  calc
    _ ≡ t * (t ^ 9 * dot f (act P u)) [ZMOD 11] := (Int.ModEq.refl _).mul hb
    _ = t ^ 10 * dot f (act P u) := by ring
    _ ≡ 1 * dot f (act P u) [ZMOD 11] := h.mul (Int.ModEq.refl _)
    _ = _ := one_mul _

end Sun273568.Geo
