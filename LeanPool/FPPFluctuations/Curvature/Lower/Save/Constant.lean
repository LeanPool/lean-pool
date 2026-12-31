/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Constant
import LeanPool.FPPFluctuations.Curvature.Lower.Save.Assembly
import LeanPool.FPPFluctuations.Curvature.Lower.Save.Setup
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Rare

/-! Saving at a switch for the constant movement schedule (pl:1420–1449, 1527–1529). -/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

/-- Saving at a switch (pl:1420–1449, 1527–1529), constant movement.
The deferred inputs are given in their published forms. -/
theorem move_save_constant_of_contactBound_of_inputs
    (h_transfer_loss_constant_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (κ : ℝ) (_hκ : 0 < κ),
        ∃ (K₀ : ℕ) (A : ℝ), 2 ≤ K₀ ∧ 0 < A ∧ ∃ η : ℝ, 0 < η ∧
        ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ContactBound P μ 200 →
          ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
          ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p : ℝ) (ψ : ℤ → ℝ),
          |p| ≤ μ.val (pt2 0 1) - 2 * κ →
          (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
          let f := fun y : ℤ => -p * y + ψ y
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          let L : ℝ × Config 1 → ℝ≥0∞ :=
            fun z => powLossCharge μ n m K₀ A 200 I₁ I₂ g₁ g₂ f Set.univ z.1 z.2
          Measurable L ∧
            (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal ε ∧
            (∀ᵐ lag : ℝ ∂volume,
              ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
                (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
                Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
                (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
                (∀ᵐ ω ∂P, ∀ ξ : Config 1,
                  ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
                    i ∈ (if move then I₁ else I₂) → IsStripWalk 0 n γ →
                    (∀ x : Vertex 1, γ.support.count x ≤ 2) →
                    (∀ x ∈ γ.support, if move then PowStrictFirst n I₁ I₂ g₁ g₂ lag ω x
                      else PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) →
                    (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
                      (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 →
                    (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
                      (γ.getVert j) (γ.getVert (j + 1))) ≤ L (lag, ω))))
    (h_detour_replacement_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw
    F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℕ) (A₀ a κ : ℝ) (_hA₀ : 0 < A₀) (_ha : 0 < a)
      (_hκ : 0 < κ),
        ∃ D cstar : ℝ, 1 ≤ D ∧ 0 < cstar ∧ ∃ η S₀ D₀ : ℝ, 0 < η ∧ 1 ≤ S₀ ∧ 1 ≤ D₀ ∧
        ∀ S : ℝ, S₀ ≤ S →
        ∀ (n : ℕ) (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p lag : ℝ) (ψ : ℤ → ℝ),
          2 ≤ n → |p| ≤ μ.val (pt2 0 1) - 2 * κ →
          (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
          let f := fun y : ℤ => -p * y + ψ y
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          ∀ (ω : Config 1) (i j y : ℤ) (Q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (r : ℕ)
            (γ : (latticeGraph 1).Walk (vtx 0 i) (Q.getVert (r + 1)))
            (γ' : (latticeGraph 1).Walk (Q.getVert (r + 1)) (vtx n y)),
          IsSwitchConfig n I₁ I₂ g₁ g₂ f lag ω i j y Q r γ γ' →
          let z := Q.getVert r
          let z' := Q.getVert (r + 1)
          D₀ * S ≤ (z.1 : ℝ) →
          (∀ x ∈ stripCompareBox z 1, PowRegularFrom μ n x K A₀ a (Real.sqrt S) ω) →
          ∃ (k₁ : ℕ) (u w : Vertex 1) (σ₁ : (latticeGraph 1).Walk (γ.getVert k₁) u)
            (σ₂ : (latticeGraph 1).Walk u w) (σ₃ : (latticeGraph 1).Walk w z'),
            k₁ ≤ γ.length ∧
            σ₁.IsPath ∧ σ₂.IsPath ∧ σ₃.IsPath ∧
            IsStripWalk 0 n σ₁ ∧ IsStripWalk 0 n σ₂ ∧ IsStripWalk 0 n σ₃ ∧
            (∀ x ∈ σ₁.support ++ σ₂.support ++ σ₃.support, ‖point x - point z‖ ≤ D * S) ∧
            (∀ x ∈ σ₂.support, PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) ∧
            ENNReal.ofReal ((walkCost ω σ₁ : ℝ) + (minWeight F : ℝ) * σ₂.length +
                (walkCost ω σ₃ : ℝ) + cstar * S) ≤
              stripTime 0 n ω (γ.getVert k₁) z')
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2),
        (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
          secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
        IsC1HolderOnCircle μ (1 / 2 - ε) ∧
        (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ContactBound P μ 200 →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p : ℝ) (ψ : ℤ → ℝ),
      |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
        (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ ∧
      ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
        (volume.prod P) B ≤ ENNReal.ofReal ε ∧
        (∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
            (∀ᵐ ω ∂P, (∀ ξ : Config 1,
              powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
                (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
              ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
                ENNReal.ofReal p₀ ≤ P {ξ |
                  powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                    (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))) := by
  classical
  by_cases hcb : ContactBound P μ 200
  · obtain ⟨Kt, At, _, _, ηt, hηt, htransfer⟩ :=
      h_transfer_loss_constant_of_useful F hU P hP μ hμ κ hκ
    obtain ⟨K, A, _, hA, hrare⟩ := rare_contact_of_useful F hU P hP μ hμ
    obtain ⟨D, cstar, _, hcstar, ηd, S₀, D₀, hηd, _, _, hpatch⟩ :=
      h_detour_replacement_of_useful F hU P hP μ hμ K A 200 κ hA (by norm_num) hκ
    have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
      simpa only [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] using
        (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
          (by norm_num) (by norm_num)).2.1
    obtain ⟨β, ηf, hβ, hηf, Mf, _, hf⟩ :=
      forwardAt_of_regularFrom μ hC1 (timeConstant_refl F P hP μ hμ) K A hA κ hκ
    let η := min ηt (min ηd ηf)
    refine ⟨η, lt_min hηt (lt_min hηd hηf), fun ε hε => ?_⟩
    obtain ⟨l, H, hl, hlocal⟩ := planarSave_local_cutoff P μ κ 200 K A ε hε
      (hrare κ 200 hκ (by norm_num) hcb)
    obtain ⟨S, hS, hls, hsaveS, N, hlenN, e, he, heN⟩ :=
      planarSave_detour_scale l S₀ cstar D hl hcstar
    obtain ⟨hp₀, hp₀eq⟩ := planarSave_probability_pos F e he N
    refine ⟨_, hp₀, fun δ hδ => ?_⟩
    obtain ⟨Mt, hMt, ht⟩ := htransfer δ hδ
    obtain ⟨M, hM⟩ := planarSave_movement_cutoff l D D₀ S β hβ
    let m₀ := max Mt (max Mf ⌈M⌉₊)
    have hle : Mt ≤ m₀ := le_max_left _ _
    refine ⟨m₀, hMt.trans hle, ?_⟩
    intro m hm _
    have hmf : Mf ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    have hmceil : ⌈M⌉₊ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    obtain ⟨hm₁, hml, hleft, hmR, hcol⟩ := hM m ((Nat.le_ceil M).trans (by exact_mod_cast hmceil))
    obtain ⟨Nt, hNt, htl⟩ := ht m (hle.trans hm) hcb
    obtain ⟨Nf, _, hfl⟩ := hf m hmf
    refine ⟨max Nt Nf, hNt.trans (le_max_left _ _), ?_⟩
    intro n hn I J g₁ g₂ p ψ hp hψ f hord
    have hnt : Nt ≤ n := (le_max_left _ _).trans hn
    have hn₂ : 2 ≤ n := hNt.trans hnt
    have hnf : Nf ≤ n := (le_max_right _ _).trans hn
    have hψ' (b : ℝ) (hb : η ≤ b) (x y : ℤ) : |ψ x - ψ y| ≤ b * |(x : ℝ) - y| :=
      (hψ x y).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    obtain ⟨hL, hLint, hcopyL⟩ := htl n hnt I J g₁ g₂ p ψ hp (hψ' ηt (min_le_left _ _)) hord
    let L : ℝ × Config 1 → ℝ≥0∞ :=
      fun z => powLossCharge μ n m Kt At 200 I J g₁ g₂ f univ z.1 z.2
    refine ⟨L, hL, hLint, ?_⟩
    simp only [hp₀eq]
    refine planarSave_at_fixed_scale F hU P hP μ hμ hκ
      (m := m) (K := K) (A := A) (a := 200)
      (l := l) (H := H) (S := S) (D := D) (D₀ := D₀) (cstar := cstar)
      (β := β) (ε := ε) (e := e) (N := N) (f := f) hn₂ hm₁ hβ.le hml hleft hmR hcol
      hls hlenN he.le heN hsaveS hord (G := univ) MeasurableSet.univ
      (by simp only [compl_univ, measure_empty, zero_le]) hε (hlocal n hn₂ I J g₁ g₂ f hord) ?_ ?_ L
      hcopyL
    · intro ω _ k _ y q hq j hj hreg
      exact hfl n hnf p hp ψ (hψ' ηf ((min_le_right _ _).trans (min_le_right _ _))) ω k y q hq j hj
        hreg
    · intro lag
      exact hpatch S hS n I J g₁ g₂ p lag ψ hn₂ hp
        (hψ' ηd ((min_le_right _ _).trans (min_le_left _ _))) hord
  · exact ⟨1, zero_lt_one, fun _ _ => ⟨1, zero_lt_one, fun _ _ =>
      ⟨1, le_rfl, fun _ _ h => (hcb h).elim⟩⟩⟩

end FPPCurvature
