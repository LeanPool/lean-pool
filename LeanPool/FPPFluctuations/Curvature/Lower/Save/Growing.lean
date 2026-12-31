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
import LeanPool.FPPFluctuations.Curvature.Lower.Save.Assembly
import LeanPool.FPPFluctuations.Curvature.Lower.Save.Setup
import LeanPool.FPPFluctuations.Curvature.Lower.Orient.Rare

/-! Saving at a switch for the growing movement schedule (pl:1420–1449, 1527–1529). -/

public section

open MeasureTheory ProbabilityTheory Filter Set SimpleGraph
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

/-- Saving at a switch (pl:1420–1449, 1527–1529), growing movement.
The deferred inputs are given in their published forms. -/
theorem move_save_growing_of_contactBound_of_inputs
    (h_transfer_loss_growing_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (κ C₀ : ℝ) (_hκ : 0 < κ) (_hC₀ : 0 < C₀),
        ∃ (K₀ : ℕ) (A : ℝ), 2 ≤ K₀ ∧ 0 < A ∧ ∃ η : ℝ, 0 < η ∧
        ∀ a : ℝ, 0 < a → ContactBound P μ a →
        ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
          let m := firstMove n
          ∃ G : Set (Config 1), MeasurableSet G ∧
          ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p : ℝ) (ψ : ℤ → ℝ),
          (∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ C₀ * n) →
          |p| ≤ μ.val (pt2 0 1) - 2 * κ →
          (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
          let f := fun y : ℤ => -p * y + ψ y
          PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
          let L : ℝ × Config 1 → ℝ≥0∞ :=
            fun z => powLossCharge μ n m K₀ A a I₁ I₂ g₁ g₂ f G z.1 z.2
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
    (h_exists_forwardAt_goodEvent_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (K : ℕ) (A : ℝ) (_hA : 0 < A) (κ C₀ : ℝ) (_hκ : 0 < κ) (_hC₀ : 0 < C₀),
        ∃ β η : ℝ, 0 < β ∧ 0 < η ∧ ∀ a : ℝ, 0 < a →
          ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
          ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
          ∀ p : ℝ, |p| ≤ μ.val (pt2 0 1) - 2 * κ →
          ∀ ψ : ℤ → ℝ, (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
          ∀ ω ∈ G, ∀ (k y : ℤ), |(k : ℝ)| ≤ C₀ * n →
          ∀ (γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)),
            PowNearTerminal n ω (fun a => -p * a + ψ a) k y γ 3 →
            ∀ j : ℕ, j ≤ γ.length →
              PowRegularFrom μ n (γ.getVert j) K A a ((firstMove n : ℝ) / 100) ω →
              ForwardAt γ j (firstMove n) β)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ C₀ : ℝ) (hκ : 0 < κ) (hC₀ : 0 < C₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ a : ℝ, 0 < a → ContactBound P μ a →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let m := firstMove n
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p : ℝ) (ψ : ℤ → ℝ),
      (∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ C₀ * n) →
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
  by_cases hcb : ∃ a₁ : ℝ, 0 < a₁ ∧ ContactBound P μ a₁
  · obtain ⟨a₁, ha₁, hcb₁⟩ := hcb
    obtain ⟨Kt, At, _, _, ηt, hηt, htransfer⟩ :=
      h_transfer_loss_growing_of_useful F hU P hP μ hμ κ C₀ hκ hC₀
    obtain ⟨K, A, _, hA, hrare⟩ := rare_contact_of_useful F hU P hP μ hμ
    obtain ⟨D, cstar, _, hcstar, ηd, S₀, D₀, hηd, _, _, hpatch⟩ :=
      h_detour_replacement_of_useful F hU P hP μ hμ K A a₁ κ hA ha₁ hκ
    obtain ⟨β, ηf, hβ, hηf, hforward⟩ :=
      h_exists_forwardAt_goodEvent_of_useful F hU P hP μ hμ K A hA κ C₀ hκ hC₀
    let η := min ηt (min ηd ηf)
    refine ⟨η, lt_min hηt (lt_min hηd hηf), fun ε hε => ?_⟩
    obtain ⟨l, H, hl, hlocal⟩ := planarSave_local_cutoff P μ κ a₁ K A ε hε
      (hrare κ a₁ hκ ha₁ hcb₁)
    obtain ⟨S, hS, hls, hsaveS, N, hlenN, e, he, heN⟩ :=
      planarSave_detour_scale l S₀ cstar D hl hcstar
    obtain ⟨hp₀, hp₀eq⟩ := planarSave_probability_pos F e he N
    refine ⟨_, hp₀, fun δ hδ _ _ _ => ?_⟩
    obtain ⟨Nt, hNt, ht⟩ := htransfer a₁ ha₁ hcb₁ δ hδ
    obtain ⟨Nf, _, hf⟩ := hforward a₁ ha₁ 1 zero_lt_one
    obtain ⟨M, hM⟩ := planarSave_movement_cutoff l D D₀ S β hβ
    obtain ⟨Nm, hm⟩ := eventually_atTop.mp (firstMove_asymptotics.1.eventually_ge_atTop M)
    have hdec : Tendsto (fun n : ℕ => (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
    obtain ⟨Nr, hr⟩ := eventually_atTop.mp
      (hdec.eventually (eventually_le_nhds (show 0 < ε / 2 by positivity)))
    let n₀ := max (max Nt Nf) (max Nm Nr)
    have hle : Nt ≤ n₀ := (le_max_left _ _).trans (le_max_left _ _)
    refine ⟨n₀, hNt.trans hle, ?_⟩
    intro n hn m I J g₁ g₂ p ψ hstarts hp hψ f hord
    have hnt : Nt ≤ n := hle.trans hn
    have hn₂ : 2 ≤ n := hNt.trans hnt
    have hnf : Nf ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hnm : Nm ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hnr : Nr ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    obtain ⟨hm₁, hml, hleft, hmR, hcol⟩ := hM m (hm n hnm)
    have hψ' (b : ℝ) (hb : η ≤ b) (x y : ℤ) : |ψ x - ψ y| ≤ b * |(x : ℝ) - y| :=
      (hψ x y).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    obtain ⟨Gt, _, htl⟩ := ht n hnt
    obtain ⟨hL, hLint, hcopyL⟩ := htl I J g₁ g₂ p ψ hstarts hp (hψ' ηt (min_le_left _ _)) hord
    obtain ⟨G, hG, hGprob, hGdir⟩ := hf n hnf
    have hGmass := hGprob.trans (ENNReal.ofReal_le_ofReal (hr n hnr))
    let L : ℝ × Config 1 → ℝ≥0∞ :=
      fun z => powLossCharge μ n m Kt At a₁ I J g₁ g₂ f Gt z.1 z.2
    refine ⟨L, hL, hLint, ?_⟩
    simp only [hp₀eq]
    refine planarSave_at_fixed_scale F hU P hP μ hμ hκ
      (m := m) (K := K) (A := A) (a := a₁)
      (l := l) (H := H) (S := S) (D := D) (D₀ := D₀) (cstar := cstar)
      (β := β) (ε := ε) (e := e) (N := N) (f := f) hn₂ hm₁ hβ.le hml hleft hmR hcol
      hls hlenN he.le heN hsaveS hord hG hGmass hε (hlocal n hn₂ I J g₁ g₂ f hord) ?_ ?_ L hcopyL
    · intro ω hω k hk y q hq j hj hreg
      exact hGdir p hp ψ (hψ' ηf ((min_le_right _ _).trans (min_le_right _ _))) ω hω k y
        (hstarts k hk) q hq j hj hreg
    · intro lag
      exact hpatch S hS n I J g₁ g₂ p lag ψ hn₂ hp
        (hψ' ηd ((min_le_right _ _).trans (min_le_left _ _))) hord
  · exact ⟨1, zero_lt_one, fun _ _ => ⟨1, zero_lt_one, fun _ _ a ha h => (hcb ⟨a, ha, h⟩).elim⟩⟩

end FPPCurvature
