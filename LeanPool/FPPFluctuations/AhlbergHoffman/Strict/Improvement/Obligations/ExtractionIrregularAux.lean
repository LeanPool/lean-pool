/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionIrregularAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceBand
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.HorizontalFace

/-!
# Pieces and terminal arcs of `extraction_irregular`

* `piece_apply`: `pieceBand` for the fine exit partition of a walk (`ι = fineIdx`, trace diameters
  `≤ 2 (ϱ + M / n)` from `FineData.diam_le`).
* `horizontal_apply`: `horizontal_face` for the same partition.
* `markFace_eq_plus`: a terminal arc whose first coordinate rises by `≥ H` has entry face `+ξ₁`.
* `piece_main`: band `≤ b/2`, drawdown `4ϱ` and progress `≥ K - 2 H_w` of a piece all of whose fine
intervals are good and
  whose polygon stays in the row `Y`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ExtractionIrregularAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

theorem stepConst_div_pos (g : RoadGeometry f) (n : ℕ+) : 0 < MarksOnPathAux.stepConst g / (n : ℝ)
  := by
  have := MarksOnPathAux.stepConst_pos g
  positivity

theorem piece_apply {ϱ κ b Y Dmin : ℝ} (hϱ : 0 < ϱ) {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf :
  ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hDmin : 12 * (ϱ + MarksOnPathAux.stepConst g / (n : ℝ)) < Dmin)
    {c c' : ℕ} (hcc : c ≤ c') (hc' : c' ≤ γ.length)
    (hgood : ∀ a, a ≤ rf → c ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ c' →
      0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0 ∧
      |xi g n γ (fineIdx γ rf mf (a + 1)) 1 - xi g n γ (fineIdx γ rf mf a) 1| ≤
        κ * (xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0) ∧
      |(xi g n γ (fineIdx γ rf mf a) 1 + (g.s : ℝ) * xi g n γ (fineIdx γ rf mf a) 0) - Y| ≤ b / 4 ∧
      |(xi g n γ (fineIdx γ rf mf (a + 1)) 1 + (g.s : ℝ) * xi g n γ (fineIdx γ rf mf (a + 1)) 0) -
        Y| ≤ b / 4)
    (hdisp : Dmin ≤ ‖xi g n γ c' - xi g n γ c‖) :
    (∀ k, c ≤ k → k ≤ c' → |(xi g n γ k 1 + (g.s : ℝ) * xi g n γ k 0) - Y| ≤
        b / 4 + 2 * (1 + (g.s : ℝ)) * (ϱ + MarksOnPathAux.stepConst g / (n : ℝ))) ∧
      Dmin ≤ xi g n γ c' 0 - xi g n γ c 0 := by
  have hs : 0 < (g.s : ℝ) := by exact_mod_cast g.s_pos
  have hM := stepConst_div_pos g n
  have hϱ' : 0 < ϱ + MarksOnPathAux.stepConst g / (n : ℝ) := by linarith
  have hT := fineT_le γ rf mf
  have hcover : fineIdx γ rf mf 0 ≤ c ∧ c' ≤ fineIdx γ rf mf (fineT γ rf mf) := by
    refine ⟨?_, ?_⟩
    · rw [hfd.fineIdx_zero]
      exact Nat.zero_le _
    · rw [fineIdx_fineT]
      exact hc'
  have hfine : ∀ a, a < fineT γ rf mf → c ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ c' →
      (∀ k k', fineIdx γ rf mf a ≤ k → k ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ k' →
        k' ≤ fineIdx γ rf mf (a + 1) →
        ‖xi g n γ k - xi g n γ k'‖ ≤ 2 * (ϱ + MarksOnPathAux.stepConst g / (n : ℝ))) ∧
      0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0 ∧
      |xi g n γ (fineIdx γ rf mf (a + 1)) 1 - xi g n γ (fineIdx γ rf mf a) 1| ≤
        κ * (xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0) ∧
      |(xi g n γ (fineIdx γ rf mf a) 1 + (g.s : ℝ) * xi g n γ (fineIdx γ rf mf a) 0) - Y| ≤ b / 4 ∧
      |(xi g n γ (fineIdx γ rf mf (a + 1)) 1 + (g.s : ℝ) * xi g n γ (fineIdx γ rf mf (a + 1)) 0) -
        Y| ≤ b / 4 := by
    intro a ha h1 h2
    have har : a ≤ rf := by omega
    exact ⟨fun k k' e1 e2 e3 e4 => hfd.diam_le hϱ har e1 e2 e3 e4, hgood a har h1 h2⟩
  obtain ⟨hb, -, hp⟩ := pieceBand (g.s : ℝ) (ϱ + MarksOnPathAux.stepConst g / (n : ℝ)) κ b Dmin Y hs
    (MarksOnPathAux.s_lt' g) hϱ' hκ0 hκ hDmin (xi g n γ) (fineT γ rf mf) (fineIdx γ rf mf)
    (fun a ha => hfd.fineIdx_strict ha) c c' hcc hcover hfine hdisp
  exact ⟨hb, hp⟩

theorem horizontal_apply {ϱ κ H : ℝ} (hϱ : 0 < ϱ) {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ} {mf : ℕ
  → ℕ}
    (hfd : FineData g n ϱ γ rf mf) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hH : 12 * (ϱ + MarksOnPathAux.stepConst g / (n : ℝ)) < H)
    {e m : ℕ} (hem : e ≤ m) (hm : m ≤ γ.length)
    (hgood : ∀ a, a ≤ rf → e ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ m →
      0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0 ∧
      |xi g n γ (fineIdx γ rf mf (a + 1)) 1 - xi g n γ (fineIdx γ rf mf a) 1| ≤
        κ * (xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0))
    (hmax : H ≤ ‖xi g n γ m - xi g n γ e‖) :
    xi g n γ m 0 - xi g n γ e 0 = ‖xi g n γ m - xi g n γ e‖ ∧
      |xi g n γ m 1 - xi g n γ e 1| < ‖xi g n γ m - xi g n γ e‖ := by
  have hM := stepConst_div_pos g n
  set ρ' := ϱ + MarksOnPathAux.stepConst g / (n : ℝ) with hρ'
  have hρ'0 : 0 < ρ' := by linarith
  have hT := fineT_le γ rf mf
  have hHpos : 0 < H := by linarith
  have hcover : fineIdx γ rf mf 0 ≤ e ∧ m ≤ fineIdx γ rf mf (fineT γ rf mf) := by
    refine ⟨?_, ?_⟩
    · rw [hfd.fineIdx_zero]
      exact Nat.zero_le _
    · rw [fineIdx_fineT]
      exact hm
  have hfine : ∀ a, a < fineT γ rf mf → e ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ m →
      (∀ k k', fineIdx γ rf mf a ≤ k → k ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ k' →
        k' ≤ fineIdx γ rf mf (a + 1) → ‖xi g n γ k - xi g n γ k'‖ ≤ 2 * ρ') ∧
      0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0 ∧
      |xi g n γ (fineIdx γ rf mf (a + 1)) 1 - xi g n γ (fineIdx γ rf mf a) 1| ≤
        κ * (xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0) := by
    intro a ha h1 h2
    have har : a ≤ rf := by omega
    exact ⟨fun k k' e1 e2 e3 e4 => hfd.diam_le hϱ har e1 e2 e3 e4, hgood a har h1 h2⟩
  have hHκ : 2 * (1 + κ) * (2 * ρ') < H * (1 - κ) := by
    have h1 : 2 * (1 + κ) * (2 * ρ') ≤ 6 * ρ' := by nlinarith
    have h2 : H / 2 ≤ H * (1 - κ) := by nlinarith
    linarith
  exact horizontal_face (xi g n γ) κ (2 * ρ') H hκ0 (by linarith) (by linarith) hHκ (fineIdx γ rf
    mf)
    (fineT γ rf mf) (fun a ha => hfd.fineIdx_strict ha) e m hem hcover hfine hmax

theorem markFace_eq_plus {H : ℝ} {z : ℤ × ℤ} (γ : grid.Walk 0 z) {t e : ℕ}
    (he : terminalArcStart g n H γ t = some e) (h : H ≤ xi g n γ t 0 - xi g n γ e 0) :
    markFace g n H γ t = some Face.plusXi₁ := by
  unfold markFace
  rw [he, Option.bind_some, List.find?_cons_of_pos]
  simpa [faceCoord, xi] using h

/-- A regular piece: band `b/2`, drawdown `4ϱ` and progress `K - 2 H_w`. -/
theorem piece_main {ϱ κ b Y : ℝ} {K Hw : ℕ} (hϱ : 0 < ϱ) {z : ℤ × ℤ} {γ : grid.Walk 0 z} {rf : ℕ}
  {mf : ℕ → ℕ}
    (hfd : FineData g n ϱ γ rf mf) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hK : 20 * Hw < K)
    (hδ : 12 * (MarksOnPathAux.stepConst g / (n : ℝ)) < (Hw : ℝ) - 12 * ϱ)
    (hb : 2 * (1 + (g.s : ℝ)) * ϱ < b / 10) (hδb : MarksOnPathAux.stepConst g / (n : ℝ) ≤ b / 25)
    {p r q : ℕ} (hpr : p ≤ r) (hrq : r ≤ q) (hq : q ≤ γ.length)
    (hgood : ∀ a, a ≤ rf → p ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ q →
      0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0 ∧
      |xi g n γ (fineIdx γ rf mf (a + 1)) 1 - xi g n γ (fineIdx γ rf mf a) 1| ≤
        κ * (xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0) ∧
      |(xi g n γ (fineIdx γ rf mf a) 1 + (g.s : ℝ) * xi g n γ (fineIdx γ rf mf a) 0) - Y| ≤ b / 4 ∧
      |(xi g n γ (fineIdx γ rf mf (a + 1)) 1 + (g.s : ℝ) * xi g n γ (fineIdx γ rf mf (a + 1)) 0) -
        Y| ≤ b / 4)
    (hd0 : (K : ℝ) / 2 ≤ ‖xi g n γ q - xi g n γ p‖)
    (hdr : (K : ℝ) - ((Hw : ℝ) + MarksOnPathAux.stepConst g / (n : ℝ)) ≤ ‖xi g n γ q - xi g n γ r‖)
      :
    (∀ k, p ≤ k → k ≤ q → |(xi g n γ k 1 + (g.s : ℝ) * xi g n γ k 0) - Y| ≤ b / 2) ∧
    (∀ k k', p ≤ k → k ≤ k' → k' ≤ q → xi g n γ k 0 - 4 * ϱ ≤ xi g n γ k' 0) ∧
    (K : ℝ) - 2 * (Hw : ℝ) ≤ xi g n γ q 0 - xi g n γ p 0 := by
  have hs : 0 < (g.s : ℝ) := by exact_mod_cast g.s_pos
  have hs4 : (g.s : ℝ) < 1 / 4 := MarksOnPathAux.s_lt' g
  have hδpos := stepConst_div_pos g n
  set δ := MarksOnPathAux.stepConst g / (n : ℝ) with hδdef
  have hKr : 20 * (Hw : ℝ) < K := by exact_mod_cast hK
  have hH : 12 * ϱ < (Hw : ℝ) := by linarith
  have hHpos : 0 < (Hw : ℝ) := by linarith
  have hbpos : 0 < b := by nlinarith
  -- band
  have hDmin1 : 12 * (ϱ + δ) < (K : ℝ) / 2 := by linarith
  obtain ⟨hband, -⟩ := piece_apply hϱ hfd hκ0 hκ hDmin1 (hpr.trans hrq) hq hgood hd0
  have hbandc : 2 * (1 + (g.s : ℝ)) * (ϱ + δ) ≤ b / 4 := by
    have h1 : 2 * (1 + (g.s : ℝ)) * δ ≤ b / 10 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 4 - (g.s : ℝ)) hδpos.le]
    nlinarith
  -- progress
  have hDmin2 : 12 * (ϱ + δ) < (K : ℝ) - ((Hw : ℝ) + δ) := by linarith
  obtain ⟨-, hprog⟩ := piece_apply hϱ hfd hκ0 hκ hDmin2 hrq hq
    (fun a ha h1 h2 => hgood a ha (hpr.trans h1) h2) hdr
  have hmono : ∀ a, a ≤ rf → p ≤ fineIdx γ rf mf (a + 1) → fineIdx γ rf mf a ≤ q →
      0 ≤ xi g n γ (fineIdx γ rf mf (a + 1)) 0 - xi g n γ (fineIdx γ rf mf a) 0 :=
    fun a ha h1 h2 => (hgood a ha h1 h2).1
  have hdd : ∀ k k', p ≤ k → k ≤ k' → k' ≤ q → xi g n γ k 0 - 2 * ϱ < xi g n γ k' 0 :=
    fun k k' h1 h2 h3 => drawdown hϱ hfd hmono h1 h2 h3 hq
  refine ⟨fun k h1 h2 => ?_, fun k k' h1 h2 h3 => ?_, ?_⟩
  · have := hband k h1 h2
    linarith
  · have := hdd k k' h1 h2 h3
    linarith
  · have h1 := hdd p r le_rfl hpr hrq
    linarith

end AhlbergHoffman.Strict.Improvement.ExtractionIrregularAux
