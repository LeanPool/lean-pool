/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkGeometryAuxColumn
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LongRoadExcessAgreeAux

/-!
# Helpers for `primaryBlockWalk_geometry`: assembly

Source: Part V, Sections 9.1 and 9.5.

The deterministic geometry of the primary chain (`primaryBlockWalk_det`: if `G` and the walls track
their nominal lines in
the primary completion, every primary chain stays in the band `|ξ₂| ≤ 3s/5`, has backward
displacement at most `2s/19 + 2‖frame‖/n`
and ends within `3 tol` of the selected abscissae) and the almost sure tracking of the prepared
copies in the primary completion
(`prepare_tracking` through `LongRoadExcessAgreeAux.copyWalk_tracking_ae`). The constant `C_b = 1`
suffices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkGeometryAux

open BlockWalkChainAux WallStripAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The geometry of every primary chain, in a world in which `G` and the walls track their lines
(`C_b = 1`).
-/
theorem primaryBlockWalk_det (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (x : World π.U BlockLabel)
    (hs1 : (g.s : ℝ) < 1 / 10) (hε : 2 * ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (n : ℝ) ≤
      (g.s : ℝ) / 2)
    (hG : LongOK π (completionWorld π L .primary x)) (hW : ∀ i : ℤ, WallOK π φ i (completionWorld π
      L .primary x))
    (m : ℤ) (w : AnyWalk) (hw : primaryBlockWalk π L φ m x = some w) :
    (∀ y ∈ Icc (0 : ℝ) (w.length : ℝ), |abCoord g ((1 / (n : ℝ)) • w.pos y) 1| ≤ 1 * (g.s : ℝ)) ∧
    (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ (w.length : ℝ) →
      abCoord g ((1 / (n : ℝ)) • w.pos y₁) 0 ≤ abCoord g ((1 / (n : ℝ)) • w.pos y₂) 0 + 1 * (g.s :
        ℝ)) ∧
    |abCoord g ((1 / (n : ℝ)) • w.pos 0) 0 - (selectedEnd π L φ m x : ℝ)| ≤ 1 * (g.s : ℝ) ∧
    |abCoord g ((1 / (n : ℝ)) • w.pos (w.length : ℝ)) 0 - (selectedEnd π L φ (m + 1) x : ℝ)| ≤
      1 * (g.s : ℝ) := by
  have hs0 := s_pos_real g
  have htl3 := tol3_le g
  unfold primaryBlockWalk at hw
  set t := selectedEnd π L φ m x with ht
  set t' := selectedEnd π L φ (m + 1) x with ht'
  have hk1 : 1 ≤ (t' - t).toNat := by
    rcases Nat.eq_zero_or_pos (t' - t).toNat with h0 | h0
    · rw [h0] at hw
      simp [chainWalk] at hw
    · exact h0
  have hk : (((t' - t).toNat : ℕ) : ℤ) = t' - t := Int.toNat_of_nonneg (by omega)
  have hkR : (((t' - t).toNat : ℕ) : ℝ) = (t' : ℝ) - t := by exact_mod_cast hk
  have hc := chain_good (g := g) (n := n) (fun i => columnWalk π L φ i x) t
    (fun j w' h' => columnWalk_colGood π L φ x j hs1 hG hW h') _ hk1 w hw
  have hε0 : 0 ≤ 2 * ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (n : ℝ) := by positivity
  obtain ⟨hband, hdraw⟩ := hc.good.real (by positivity) hε0 (fun i hi => vx_succ_sub_le g n hi)
  have hpos0 : abCoord g ((1 / (n : ℝ)) • w.pos 0) 0 = abCoord g ((1 / (n : ℝ)) • toPlane w.start)
    0 := by
    rw [abCoord_pos]
    simp [vx, AnyWalk.start]
  have hposL : abCoord g ((1 / (n : ℝ)) • w.pos (w.length : ℝ)) 0 =
      abCoord g ((1 / (n : ℝ)) • toPlane w.finish) 0 := by
    rw [abCoord_pos]
    simp [vx, AnyWalk.finish, AnyWalk.length]
  refine ⟨fun y hy => ?_, fun y₁ y₂ h₁ h₂ _ => ?_, ?_, ?_⟩
  · refine (hband y hy.1).trans ?_
    linarith
  · refine (hdraw y₁ y₂ h₁ h₂).trans ?_
    linarith
  · rw [hpos0]
    refine hc.start.trans ?_
    linarith
  · rw [hposL]
    have := hc.finish
    rw [hkR] at this
    have e : (t : ℝ) + ((t' : ℝ) - t) = t' := by ring
    rw [e] at this
    refine this.trans ?_
    linarith

/-- The geometry of the primary chain (Part V, Sections 9.1 and 9.5): the statement of
`primaryBlockWalk_geometry`.
-/
theorem primaryBlockWalk_geometry_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ C_b : ℝ, 1 ≤ C_b ∧
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          letI := worldMeasurableSpace π.U BlockLabel
          ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ m : ℤ, ∀ w : AnyWalk,
            primaryBlockWalk π L ((a : ℝ) * rowSpacing g) m x = some w →
            (∀ y ∈ Icc (0 : ℝ) (w.length : ℝ), |abCoord g ((1 / (n : ℝ)) • w.pos y) 1| ≤
              C_b * (g.s : ℝ)) ∧
            (∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ (w.length : ℝ) →
              abCoord g ((1 / (n : ℝ)) • w.pos y₁) 0 ≤ abCoord g ((1 / (n : ℝ)) • w.pos y₂) 0 + C_b
                * (g.s : ℝ)) ∧
            |abCoord g ((1 / (n : ℝ)) • w.pos 0) 0 - (selectedEnd π L ((a : ℝ) * rowSpacing g) m x
              : ℝ)| ≤ C_b * (g.s : ℝ) ∧
            |abCoord g ((1 / (n : ℝ)) • w.pos (w.length : ℝ)) 0 - (selectedEnd π L ((a : ℝ) *
              rowSpacing g) (m + 1) x : ℝ)| ≤ C_b * (g.s : ℝ) := by
  refine ⟨1, one_pos, 10, le_rfl, fun L _ => ⟨1, le_rfl, ?_⟩⟩
  intro q_s _ hq2 g hg _
  obtain ⟨M, hM⟩ := exists_nat_ge
    (4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ((g.s : ℝ) / 1000))
  refine ⟨⟨M + 1, Nat.succ_pos M⟩, 1, ?_⟩
  intro n hn _ π a _
  have hnM : M + 1 ≤ (n : ℕ) := hn
  have hs0 := s_pos_real g
  have hnbig : 4 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) / ((g.s : ℝ) / 1000) ≤ (n : ℝ) := by
    refine hM.trans ?_
    exact_mod_cast (Nat.le_succ M).trans hnM
  have hsmall : (g.s : ℝ) < 1 / 10 := by rw [hg]; exact hq2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hC0 : 0 ≤ ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ := norm_nonneg _
  have hε : 2 * ‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ / (n : ℝ) ≤ (g.s : ℝ) / 2 := by
    rw [div_le_iff₀ hnpos]
    rw [div_le_iff₀ (by positivity)] at hnbig
    nlinarith
  set φ : ℝ := (a : ℝ) * rowSpacing g with hφ
  let := worldMeasurableSpace π.U BlockLabel
  have htr : ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      LongOK π (completionWorld π L .primary x) ∧ ∀ j : ℤ, WallOK π φ j (completionWorld π L
        .primary x) := by
    have h1 := LongRoadExcessAgreeAux.copyWalk_tracking_ae F hPF p hp hMoment hAtom hμ g n π L
      .primary
      (longRoad g n)
    have h2 : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ j : ℤ, ∀ u : ℝ,
        ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (wall g n φ j) (completionWorld π L
          .primary x)) u -
          (1 / (n : ℝ)) • toPlane (wall g n φ j).shift -
          (copyWalk π (wall g n φ j) (completionWorld π L .primary x)).val.2 u • copyDirection g
            (wall g n φ j))‖ ≤
          (g.s : ℝ) / 1000 :=
      ae_all_iff.2 fun j =>
        LongRoadExcessAgreeAux.copyWalk_tracking_ae F hPF p hp hMoment hAtom hμ g n π L .primary
          (wall g n φ j)
    filter_upwards [h1, h2] with x hx1 hx2
    exact ⟨longOK_of_tracking π _ hx1, fun j => wallOK_of_tracking π φ j _ hnbig (hx2 j)⟩
  filter_upwards [htr] with x hx m w hw
  exact primaryBlockWalk_det π L φ x hsmall hε hx.1 hx.2 m w hw

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkGeometryAux
