/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Shooting.Chunks
public import LeanPool.FigureEight.Soundness.KrawczykData
import LeanPool.FigureEight.Shooting.CenterOfMass

/-!
# Map

(section `Main4` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8 Metric

namespace Fig8C

/-- the shooting map -/
noncomputable def Gs (x : PS) : Fin 4 → ℝ :=
  ![(x.1 0 - x.1 1).re, (x.1 0 + x.1 1).im, (x.2 0 + x.2 1).re, (x.2 0 - x.2 1).im]
/-- The shooting map: the symmetry defect at `τ0` of the solution with parameter `z`. -/
noncomputable def Fz (z : Fin 4 → ℝ) : Fin 4 → ℝ := Gs (αz z τ0)

lemma tk10 : tk 10 = τ0 := by unfold tk; rw [← τ0_eq]; push_cast; ring

lemma Row.mem_iff_sum {x : ℝ} {R : Row} {w : Fin 4 → ℝ} (h : Row.mem x R w) :
    ∃ m : Fin 4 → ℝ, (∀ j, IV.mem (m j) (R.get j)) ∧ x = ∑ j, m j * w j := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := h
  refine ⟨![m0, m1, m2, m3], fun j => ?_, by simp [Fin.sum_univ_four]⟩
  fin_cases j <;> assumption

lemma Fz_diff (hc : Cert) {z z' : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr)
    (hz' : z' ∈ closedBall zc rr) (hw : z - z' ≠ 0) :
    ∀ k, Row.mem (Fz z k - Fz z' k) (Mrow k) (z - z') := by
  have h := sec_chain hc hz hz' hw (N0_mem z z') 10 le_rfl
  rw [tk10] at h
  obtain ⟨m0, m1, -, m3, m4, -⟩ := h
  intro k
  fin_cases k
  · have := Row.sub_mem m0.1 m1.1
    convert this using 1
    · simp [Fz, Gs]; ring
    · rfl
  · have := Row.add_mem m0.2 m1.2
    convert this using 1
    · simp [Fz, Gs]; ring
    · rfl
  · have := Row.add_mem m3.1 m4.1
    convert this using 1
    · simp [Fz, Gs]; ring
    · rfl
  · have := Row.sub_mem m3.2 m4.2
    convert this using 1
    · simp [Fz, Gs]; ring
    · rfl

lemma Fz_pt (hc : Cert) : ∀ k, IV.mem (Fz zc k) (Fpt k) := by
  have hdom1 : Icc 0 (0 + (200 : ℕ) * hh) ⊆ Ioo (-(3 / 4) : ℝ) (3 / 4) := fun s hs => by
    have : (200 : ℕ) * hh ≤ τ0 := by rw [← τ0_eq]; push_cast; nlinarith [hh_pos]
    constructor <;> linarith [hs.1, hs.2, τ0_lt]
  have h1 := (run_sound (αzD zc) hh_pos hdOK 200 hdom1 hc.pt1 (by rw [αz0]; exact Xpt_mem)).1
  have hdom2 : Icc (0 + (200 : ℕ) * hh) (0 + (200 : ℕ) * hh + (200 : ℕ) * hh) ⊆
      Ioo (-(3 / 4) : ℝ) (3 / 4) := fun s hs => by
    have : (200 : ℕ) * hh + (200 : ℕ) * hh = τ0 := by rw [← τ0_eq]; push_cast; ring
    constructor <;> nlinarith [hs.1, hs.2, τ0_lt, hh_pos]
  have h2 := (run_sound (αzD zc) hh_pos hdOK 200 hdom2 hc.pt2 h1).1
  have e : 0 + ((200 : ℕ) : ℝ) * hh + ((200 : ℕ) : ℝ) * hh = τ0 := by rw [← τ0_eq]; push_cast; ring
  rw [e] at h2
  obtain ⟨m0, m1, -, m3, m4, -⟩ := h2
  intro k
  fin_cases k
  · have := IV.sub_mem m0.1 m1.1; convert this using 1
    · simp [Fz, Gs]
    · rfl
  · have := IV.add_mem m0.2 m1.2; convert this using 1
    · simp [Fz, Gs]
    · rfl
  · have := IV.add_mem m3.1 m4.1; convert this using 1
    · simp [Fz, Gs]
    · rfl
  · have := IV.sub_mem m3.2 m4.2; convert this using 1
    · simp [Fz, Gs]
    · rfl

end Fig8C
