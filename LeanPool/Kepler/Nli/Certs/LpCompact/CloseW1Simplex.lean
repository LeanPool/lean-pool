/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Shared
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1SimplexB0
public import LeanPool.Kepler.Nli.Certs.LpCompact.W1.CertW1SimplexB1

/-!
# Close W1Simplex

Kepler.Nli.LpCompact.CloseW1Simplex — Wave W1 Simplex & Shared-C1 Closures (`7761782916`,
`1395142356`).

- `lpW1_7761782916` (`lpIneqStatement_063`): `C1_std6_c171` + `simplex_dir_conc` (3 shards) + 4
faces.
- `lpW1_1395142356` (`lpIneqStatement_085`): `C1_std6_c171` + 3 faces + 0-leaf face-L0 `HHH ←
7761782916@HHH`.

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_063 lpIneqStatement_085)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open scoped BigOperators


/-! ## 2. Certified `HHH` Face of `7761782916` (also reused 0-leaf by `1395142356`) -/

private theorem eval_7761782916_face {b : CBox6} {t : LpTreeL2Plus} {sp : List (Fin 6 × Fin 6)}
    (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
    (hc : checkLpTreeAnalytic [.eulerTaum0 ⟨3669, 1999⟩
      (vec6 ⟨-137, 999⟩ ⟨-137, 999⟩ ⟨-137, 999⟩ ⟨-17, 99⟩ ⟨-17, 99⟩ ⟨-17, 99⟩)] none sp b t = true)
    {a1 a2 a3 a4 a5 a6 : ℝ} (hm : (tBox b).mem (vec6 a1 a2 a3 a4 a5 a6))
    (hsp : ∀ p ∈ sp, vec6 a1 a2 a3 a4 a5 a6 p.1 ≤ vec6 a1 a2 a3 a4 a5 a6 p.2) :
    0 < taum a1 a2 a3 a4 a5 a6 + -(17 / 100 : ℝ) * a4 + -(17 / 100 : ℝ) * a5 + -(17 / 100 : ℝ) * a6
      +
      (3669 / 2000 - 137 / 1000 * a1 - 137 / 1000 * a2 - 137 / 1000 * a3) := by
  have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
  simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp
  norm_num at hp; linarith

theorem face_7761782916_HHH {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) :
    0 < taum y1 y2 y3 (63 / 25) (63 / 25) (63 / 25) +
      -(17 / 100 : ℝ) * (63 / 25) + -(17 / 100 : ℝ) * (63 / 25) + -(17 / 100 : ℝ) * (63 / 25) +
      (3669 / 2000 - 137 / 1000 * y1 - 137 / 1000 * y2 - 137 / 1000 * y3) := by
  have hsub : ∀ x, (tBox box_nliLp_7761782916_face_3d_HHH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 /
    25 := by
    intro x hx i; have hi := hx i
    fin_cases i <;>
      (dsimp [box_nliLp_7761782916_face_3d_HHH, tBox, vec6] at hi ⊢; simp only [qrToQ_def] at hi ⊢;
        norm_num at hi; exact ⟨by linarith, by linarith⟩)
  refine s3_sort_taum (P := fun a1 a2 a3 a4 a5 a6 =>
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      a4 = 63 / 25 → a5 = 63 / 25 → a6 = 63 / 25 →
      0 < taum a1 a2 a3 a4 a5 a6 + -(17 / 100 : ℝ) * a4 + -(17 / 100 : ℝ) * a5 + -(17 / 100 : ℝ) *
        a6 +
        (3669 / 2000 - 137 / 1000 * a1 - 137 / 1000 * a2 - 137 / 1000 * a3))
    (fun a1 a2 a3 a4 a5 a6 h b1 b2 b3 e4 e5 e6 => by
      rw [taum_swap12]
      have := h b2 b1 b3 e5 e4 e6
      linarith)
    (fun a1 a2 a3 a4 a5 a6 h b1 b2 b3 e4 e5 e6 => by
      rw [taum_swap23]
      have := h b1 b3 b2 e4 e6 e5
      linarith)
    (fun a1 a2 a3 a4 a5 a6 h12 h23 b1 b2 b3 e4 e5 e6 => by
      subst e4; subst e5; subst e6
      exact eval_7761782916_face hsub cert_nliLp_7761782916_face_3d_HHH (fun i => by
        fin_cases i <;>
          (dsimp [box_nliLp_7761782916_face_3d_HHH, tBox, vec6]; simp only [qrToQ_def]; norm_num;
            first | done | exact b1 | exact b2 | exact b3))
        (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact h12
          · exact h23))
    y1 y2 y3 (63 / 25) (63 / 25) (63 / 25) h1 h2 h3 rfl rfl rfl

/-! ## 4. Closure of `nliLp_1395142356` (`lpIneqStatement_085`, 0-leaf Face-L0 `HHH`) -/

theorem lpW1_1395142356 : lpIneqStatement_085 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := by norm_num
  have hf2 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hf3 : (0.001 : ℝ) = 1 / 1000 := by norm_num
  have hf4 : (0.18 : ℝ) = 9 / 50 := by norm_num
  have hf5 : (0.125 : ℝ) = 1 / 8 := by norm_num
  have hf6 : (6.0 : ℝ) = 6 := by norm_num
  simp only [hf1, hf2] at hy1 hy2 hy3 hy4 hy5 hy6
  rw [hf3, hf4, hf5, hf6]
  have heval : ∀ {b t sp} (hsub : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63 / 25)
      (hc : checkLpTreeAnalytic [.eulerTaum0 ⟨1831, 999⟩
        (vec6 ⟨-9, 49⟩ ⟨-9, 49⟩ ⟨-9, 49⟩ ⟨-1, 7⟩ ⟨-1, 7⟩ ⟨-1, 7⟩)] none sp b t = true)
      {a1 a2 a3 a4 a5 a6 : ℝ}, (tBox b).mem (vec6 a1 a2 a3 a4 a5 a6) →
      (∀ p ∈ sp, vec6 a1 a2 a3 a4 a5 a6 p.1 ≤ vec6 a1 a2 a3 a4 a5 a6 p.2) →
      0 < taum a1 a2 a3 a4 a5 a6 + -(1 / 8 : ℝ) * a4 + -(1 / 8 : ℝ) * a5 + -(1 / 8 : ℝ) * a6 +
        (1831 / 1000 - 9 / 50 * a1 - 9 / 50 * a2 - 9 / 50 * a3) := by
    intro b t sp hsub hc a1 a2 a3 a4 a5 a6 hm hsp
    have hp := eulerTaum_pos_on_sub252 hsub hc hm hsp
    simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp
    norm_num at hp; linarith
  have hLLH : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63
    / 25) →
      0 < taum a1 a2 a3 (63 / 25) 2 2 + -(1 / 8 : ℝ) * (63 / 25) + -(1 / 8 : ℝ) * 2 + -(1 / 8 : ℝ) *
        2 +
        (1831 / 1000 - 9 / 50 * a1 - 9 / 50 * a2 - 9 / 50 * a3) := by
    intro a1 a2 a3 b1 b2 b3
    have hsub : ∀ x, (tBox box_nliLp_1395142356_face_3d_LLH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63
      / 25 := by
      intro x hx i; have hi := hx i
      fin_cases i <;>
        (dsimp [box_nliLp_1395142356_face_3d_LLH, tBox, vec6] at hi ⊢;
          simp only [qrToQ_def] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩)
    by_cases h23 : a2 ≤ a3
    · exact heval hsub cert_nliLp_1395142356_face_3d_LLH (fun i => by
        fin_cases i <;>
          (dsimp [box_nliLp_1395142356_face_3d_LLH, tBox, vec6]; simp only [qrToQ_def]; norm_num;
            first | done | exact b1 | exact b2 | exact b3))
        (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h23)
    · rw [taum_swap23]
      have := heval (a1 := a1) (a2 := a3) (a3 := a2) (a4 := 63 / 25) (a5 := 2) (a6 := 2)
        hsub cert_nliLp_1395142356_face_3d_LLH (fun i => by
          fin_cases i <;>
            (dsimp [box_nliLp_1395142356_face_3d_LLH, tBox, vec6]; simp only [qrToQ_def]; norm_num;
              first | done | exact b1 | exact b3 | exact b2))
        (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact le_of_not_ge h23)
      linarith
  have hLHH : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63
    / 25) →
      0 < taum a1 a2 a3 2 (63 / 25) (63 / 25) + -(1 / 8 : ℝ) * 2 + -(1 / 8 : ℝ) * (63 / 25) + -(1 /
        8 : ℝ) * (63 / 25) +
        (1831 / 1000 - 9 / 50 * a1 - 9 / 50 * a2 - 9 / 50 * a3) := by
    intro a1 a2 a3 b1 b2 b3
    have hsub : ∀ x, (tBox box_nliLp_1395142356_face_3d_LHH).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤ 63
      / 25 := by
      intro x hx i; have hi := hx i
      fin_cases i <;>
        (dsimp [box_nliLp_1395142356_face_3d_LHH, tBox, vec6] at hi ⊢;
          simp only [qrToQ_def] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩)
    by_cases h23 : a2 ≤ a3
    · exact heval hsub cert_nliLp_1395142356_face_3d_LHH (fun i => by
        fin_cases i <;>
          (dsimp [box_nliLp_1395142356_face_3d_LHH, tBox, vec6]; simp only [qrToQ_def]; norm_num;
            first | done | exact b1 | exact b2 | exact b3))
        (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact h23)
    · rw [taum_swap23]
      have := heval (a1 := a1) (a2 := a3) (a3 := a2) (a4 := 2) (a5 := 63 / 25) (a6 := 63 / 25)
        hsub cert_nliLp_1395142356_face_3d_LHH (fun i => by
          fin_cases i <;>
            (dsimp [box_nliLp_1395142356_face_3d_LHH, tBox, vec6]; simp only [qrToQ_def]; norm_num;
              first | done | exact b1 | exact b3 | exact b2))
        (fun p hp => by
          simp only [List.mem_singleton] at hp
          subst hp
          exact le_of_not_ge h23)
      linarith
  have hres := c1_std6_pos_of_corners
    (c4 := -(1 / 8 : ℝ)) (c5 := -(1 / 8 : ℝ)) (c6 := -(1 / 8 : ℝ))
    (K := 1831 / 1000 - 9 / 50 * y1 - 9 / 50 * y2 - 9 / 50 * y3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hy1 hy2 hy3 hy4 hy5 hy6 ?_
  · linarith
  · intro a4 ha4 a5 ha5 a6 ha6
    rcases ha4 with rfl | rfl <;> rcases ha5 with rfl | rfl <;> rcases ha6 with rfl | rfl
    · have hsub : ∀ x, (tBox box_nliLp_1395142356_face_3d_LLL).mem x → ∀ i : Fin 6, 2 ≤ x i ∧ x i ≤
      63 / 25 := by
        intro x hx i; have hi := hx i
        fin_cases i <;>
          (dsimp [box_nliLp_1395142356_face_3d_LLL, tBox, vec6] at hi ⊢;
            simp only [qrToQ_def] at hi ⊢; norm_num at hi; exact ⟨by linarith, by linarith⟩)
      exact s3_sort_taum (P := fun b1 b2 b3 b4 b5 b6 =>
          (2 ≤ b1 ∧ b1 ≤ 63 / 25) → (2 ≤ b2 ∧ b2 ≤ 63 / 25) → (2 ≤ b3 ∧ b3 ≤ 63 / 25) →
          b4 = 2 → b5 = 2 → b6 = 2 →
          0 < taum b1 b2 b3 b4 b5 b6 + -(1 / 8 : ℝ) * b4 + -(1 / 8 : ℝ) * b5 + -(1 / 8 : ℝ) * b6 +
            (1831 / 1000 - 9 / 50 * b1 - 9 / 50 * b2 - 9 / 50 * b3))
        (fun b1 b2 b3 b4 b5 b6 h c1 c2 c3 e4 e5 e6 => by
          rw [taum_swap12]
          have := h c2 c1 c3 e5 e4 e6
          linarith)
        (fun b1 b2 b3 b4 b5 b6 h c1 c2 c3 e4 e5 e6 => by
          rw [taum_swap23]
          have := h c1 c3 c2 e4 e6 e5
          linarith)
        (fun b1 b2 b3 b4 b5 b6 h12 h23 c1 c2 c3 e4 e5 e6 => by
          subst e4; subst e5; subst e6
          exact heval hsub cert_nliLp_1395142356_face_3d_LLL (fun i => by
            fin_cases i <;> dsimp [box_nliLp_1395142356_face_3d_LLL, tBox, vec6] <;>
              simp only [qrToQ_def] <;> norm_num <;>
              first | done | exact c1 | exact c2 | exact c3)
            (fun p hp => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exact h12
              · exact h23))
        y1 y2 y3 2 2 2 hy1 hy2 hy3 rfl rfl rfl
    · rw [taum_cyc2]; have := hLLH y3 y1 y2 hy3 hy1 hy2; linarith
    · rw [taum_cyc]; have := hLLH y2 y3 y1 hy2 hy3 hy1; linarith
    · exact hLHH y1 y2 y3 hy1 hy2 hy3
    · exact hLLH y1 y2 y3 hy1 hy2 hy3
    · rw [taum_cyc]; have := hLHH y2 y3 y1 hy2 hy3 hy1; linarith
    · rw [taum_cyc2]; have := hLHH y3 y1 y2 hy3 hy1 hy2; linarith
    · -- 0-leaf Face-L0: `1395142356@HHH` ≥ `7761782916@HHH` + 0.01162 > 0!
      have h77 := face_7761782916_HHH hy1 hy2 hy3
      linarith [hy1.2, hy2.2, hy3.2]

end Kepler.Nli.LpCompact.CloseW1
