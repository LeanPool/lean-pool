/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Costs
public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanPool.FPPFluctuations.Lattice.IntPinGain.Witness
import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Chart
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.PowGain.Costs
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The singleton movement theorem gives a uniform clipped gain in
`paper/lattice/intrinsic.tex`, lines 348–362. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- The clipped gain with the switch mass and movement estimates supplied explicitly. -/
theorem int_pin_clipped_gain_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.1 x ≤ 1})
    (h_secondDiff_le_rpow_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
        secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε))
    (h_slopeCost_deriv_holder_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
        (_hε' : ε < 1 / 2),
      (∀ t : ℝ, |t| ≤ 2 → DifferentiableAt ℝ (slopeCost μ) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
          |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (h_int_pin_switch_lag_mass :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
      ∀ (m : ℕ) (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
      ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
      ∀ r v₀ : ℝ, 0 < r → r < 1 →
      ∀ (H : ℕ → ℝ), Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        let N := intDuration h (n j)
        let q := scaleR μ (n j) (t j)
        let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
        let W := scaleR μ (n j) (t j) ^ 2
        ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
          -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
          let C := intPinCompetition μ N (t j) p lam i a
          let E := intPinSmallEvent μ N (t j) p lam (H j) i a ∩
            intPinSmallEvent μ N (t j) p lam (H j) 0 a
          (volume.prod P) {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
            ¬ PowSwitch N (4 * m : ℝ) s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1} ≤ ENNReal.ofReal ε)
    (h_pow_move_save_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
      (κ : ℝ) (_hκ : 0 < κ),
      ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
        ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ δ : ℝ, 0 < δ →
        ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
        ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
        |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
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
                      (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ m : ℕ, 0 < m ∧ ∃ bGain Λ : ℝ, 0 < bGain ∧ 0 < Λ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ Λ →
    ∀ (n : ℕ → ℕ) (t : ℕ → ℝ), Tendsto n atTop atTop → (∀ j, |t j| ≤ 1) →
    ∀ h : ℚ, 1 ≤ h → h ≤ 2 → ∀ γ : ℝ, |γ| ≤ 1 →
    ∀ r v₀ : ℝ, 0 < r → r < 1 →
    ∀ (H : ℕ → ℝ), Tendsto H atTop atTop →
    Tendsto (fun j => H j / scaleR μ (n j) (t j) ^ 2) atTop (𝓝 0) →
    (∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      ∀ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ →
        ENNReal.ofReal (0.95 : ℝ) ≤
          P {ω | Fpin i a ω ∈ Icc ((-(H j) / 4 : ℝ) : EReal) ((H j / 4 : ℝ) : EReal)}) →
    ∀ᶠ j in atTop,
      let N := intDuration h (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      let Fpin := fun i a ω => powPinCost μ N (t j) p lam i a ω
      let W := scaleR μ (n j) (t j) ^ 2
      ∀ i a : ℤ, |(a : ℝ) - t j * N - v₀ * W| ≤ r * W →
        -(r * W / 2) ≤ (i : ℝ) → (i : ℝ) ≤ -(r * W / 4) →
        (∫ ω, intLagCost (H j) (Fpin (i - (m : ℤ)) (a - (m : ℤ)) ω) (Fpin 0 a ω) ∂P) +
          bGain ≤ ∫ ω, intLagCost (H j) (Fpin i a ω) (Fpin 0 a ω) ∂P := by
  obtain ⟨A, _, hshape⟩ :=
    h_secondDiff_le_rpow_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by norm_num)
  have hshape' : ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ A * u ^ (5 / 4 : ℝ) := by
    simpa only [show (3 : ℝ) / 2 - 1 / 4 = 5 / 4 by norm_num] using hshape
  have hdiff := (h_slopeCost_deriv_holder_of_atom_lt_half F hexp hatom P hP μ hμ
      (1 / 4) (by norm_num) (by norm_num)).1
  obtain ⟨gap, hgap, hvertical⟩ := exists_abs_subgradient_le_of_strictConvex μ
    (h_strictConvex F hexp hatom P hP μ hμ) 1
  let κ := gap / 4
  have hκ : 0 < κ := by positivity
  obtain ⟨Λs, hΛs, hswitch⟩ := h_int_pin_switch_lag_mass F hexp hatom P hP μ hμ
  obtain ⟨η, hη, hηmove⟩ := h_pow_move_save_of_atom_lt_half F hexp hatom P hP μ hμ κ hκ
  obtain ⟨p₀, hp₀, hp₀move⟩ := hηmove (1 / 10) (by norm_num)
  let δ := p₀ / 20
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm, hmmove⟩ := hp₀move δ hδ
  obtain ⟨n₀, _, hmove⟩ := hmmove m le_rfl
  let Λ := min Λs (min κ η)
  have hΛ : 0 < Λ := lt_min hΛs (lt_min hκ hη)
  have hgain : 0 < p₀ - δ := by dsimp [δ]; linarith only [hp₀]
  refine ⟨m, hm, p₀ - δ, Λ, hgain, hΛ, ?_⟩
  intro lam hlam hlamΛ n t hn ht h hh₁ hh₂ γ hγ r v₀ hr hr₁ H hH hratio hpin
  have hlamS : lam ≤ Λs := hlamΛ.trans (min_le_left _ _)
  have hlamκ : lam ≤ κ := hlamΛ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlamη : lam ≤ η := hlamΛ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hswitch' := hswitch lam hlam hlamS m n t hn ht h hh₁ hh₂ γ hγ r v₀ hr hr₁ H
    hratio (1 / 10) (by norm_num)
  let q (j : ℕ) := scaleR μ (n j) (t j)
  have hqlower : ∀ᶠ j in atTop, (n j : ℝ) ^ (1 / 10 : ℝ) ≤ q j := by
    filter_upwards [hn.eventually (int_pin_eventually_q_lower μ hshape')] with j hj
    exact hj (t j) (ht j)
  have hq : Tendsto q atTop atTop :=
    tendsto_atTop_mono' atTop hqlower
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        (tendsto_natCast_atTop_atTop.comp hn))
  let ρ := min κ η
  have hρ : 0 < ρ := lt_min hκ hη
  filter_upwards [hswitch', hpin, hn.eventually_ge_atTop (max 1 n₀),
    hq.eventually_ge_atTop (max 1 (2 / ρ)), hH.eventually_ge_atTop 8] with
    j hsj hpj hnj hqj hHj
  let N := intDuration h (n j)
  let W := q j ^ 2
  let p := symmSecant μ (t j) (W / n j) + γ / q j
  have hn₁ : (1 : ℕ) ≤ n j := (le_max_left _ _).trans hnj
  have hN : n₀ ≤ N :=
    ((le_max_right _ _).trans hnj).trans (int_pin_duration_bounds hh₁ hh₂ (n j)).1
  have hq₀ : 0 < q j := zero_lt_one.trans_le ((le_max_left _ _).trans hqj)
  have hW : 0 < W := pow_pos hq₀ _
  have hn₀ : (0 : ℝ) < n j := by exact_mod_cast (zero_lt_one.trans_le hn₁)
  have hdt := hdiff (t j) ((ht j).trans (by norm_num))
  have hder := hvertical (t j) (ht j) _ (int_pin_deriv_support μ hdt)
  have htilt : |p - deriv (slopeCost μ) (t j)| ≤ ρ := by
    refine (int_pin_tilt_error μ hn₀ hγ hdt).trans ?_
    have hq' := (div_le_iff₀ hρ).mp ((le_max_right _ _).trans hqj)
    exact (div_le_iff₀ hq₀).mpr (by simpa only [mul_comm] using hq')
  have hp : |p| + |lam| ≤ μ.1 (pt2 0 1) - κ := by
    have hh := abs_sub_abs_le_abs_sub p (deriv (slopeCost μ) (t j))
    have hg : gap = 4 * κ := by dsimp [κ]; ring
    rw [hg] at hder
    rw [abs_of_pos hlam]
    have htiltκ := htilt.trans (min_le_left κ η)
    linarith only [hh, hder, htiltκ, hlamκ, hκ]
  dsimp only
  intro i a ha hi₁ hi₂
  have hWid : 0 < r * W := mul_pos hr hW
  have hiReal : (i : ℝ) < 0 := by linarith only [hi₂, hWid]
  have hi : i < 0 := by exact_mod_cast hiReal
  have hib : (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ := by
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, ha⟩
    · change -(r * W) ≤ (i : ℝ)
      linarith only [hi₁, hWid]
    · change (i : ℝ) ≤ r * W
      linarith only [hi₂, hWid]
  have h0b : (0, a) ∈ intPinBox (n j) N μ (t j) r v₀ := by
    refine ⟨?_, ha⟩
    simpa only [Int.cast_zero, abs_zero] using hWid.le
  let g := fun k : ℤ => p * k
  let b := -(N * slopeCost μ (t j)) + p * (t j * N)
  let ψ := fun y : ℤ => b + lam * |(y : ℝ) - a|
  let f := fun y : ℤ => -p * y + ψ y
  have hψ (x y : ℤ) : |ψ x - ψ y| ≤ η * |(x : ℝ) - y| := by
    change |b + lam * |(x : ℝ) - a| - (b + lam * |(y : ℝ) - a|)| ≤ _
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hlam]
    have hdiff := abs_abs_sub_abs_le_abs_sub ((x : ℝ) - a) ((y : ℝ) - a)
    rw [sub_sub_sub_cancel_right] at hdiff
    exact mul_le_mul hlamη hdiff (abs_nonneg _) hη.le
  have hord : PowOrderedOffers μ κ {i} {0} g g f :=
    ⟨fun x y => (pow_gain_termCost_lipschitz p lam b a x y).trans
      (mul_le_mul_of_nonneg_right hp (abs_nonneg _)), Or.inl ⟨i, 0, hi, rfl, rfl⟩⟩
  have hC : powCompetition N {i} {0} g g f = intPinCompetition μ N (t j) p lam i a := by
    have hf : f = fun y : ℤ => -(N * slopeCost μ (t j)) - p * ((y : ℝ) - t j * N) +
        lam * |(y : ℝ) - a| := by
      funext y
      dsimp only [f, ψ, b]
      ring
    rw [hf]
    rfl
  obtain ⟨L, hL, hbudget, B, hB, hBmass, hcopy⟩ := hmove N hN {i} {0} g g (t j) p ψ
    ((ht j).trans (by norm_num)) (htilt.trans (min_le_right _ _)) hψ hord
  refine int_pin_gain_of_copy P μ N m (t j) p lam (H j) p₀ δ i a hHj hp₀.le hδ.le
    (hpj i a hib) (hpj 0 a h0b) L hL hbudget B hB hBmass (hsj i a ha hi₁ hi₂) ?_
  filter_upwards [hcopy] with lag hl
  obtain ⟨copy, _, hm, hmap, hs⟩ := hl
  refine ⟨copy, hm, hmap, ?_⟩
  simpa only [← hC, powCompetition] using hs

end FPPLattice
