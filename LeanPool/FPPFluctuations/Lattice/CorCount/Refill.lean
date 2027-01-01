/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorCount.ActivatedMark
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
import LeanPool.FPPFluctuations.Lattice.CorChart.Refill
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorContact.Routes
import LeanPool.FPPFluctuations.Lattice.CorChart.Geodesic
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.MeasureTheory.Measure.Prod
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Counting activated contacts by integrating over each fixed refill center. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corCount_measure_le_of_refill (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {k : ℤ} {p : Vertex 1} {R : ℕ} {I : Finset ℕ} {E : ℕ → Set (Config 1)}
    (hE : ∀ m, MeasurableSet (E m)) {V : Set (Config 1)} (hV : MeasurableSet V)
    (A : Vertex 1 → Set (Edge 1)) (s : ℝ)
    (hgood : ∀ᵐ ω ∂P, ω ∈ V → ∃ x ∈ corBox k p (2 * R),
      ENNReal.ofReal (Real.exp (-s)) ≤ ∑ m ∈ I, P {ξ | corRefill (A x) ω ξ ∈ E m}) :
    P V ≤ ENNReal.ofReal (Real.exp s) * (((4 * R + 1)^2 : ℕ) : ℝ≥0∞) * ∑ m ∈ I, P (E m) := by
  classical
  let hb := corBox_finite k p (2 * R)
  let B := hb.toFinset
  let g (x : Vertex 1) (m : ℕ) (ω : Config 1) := P {ξ | corRefill (A x) ω ξ ∈ E m}
  have hg (x : Vertex 1) (m : ℕ) : Measurable (g x m) :=
    measurable_measure_prodMk_left ((hE m).preimage (measurable_corRefill (A x)))
  have hmean (x : Vertex 1) (m : ℕ) : ∫⁻ ω, g x m ω ∂P = P (E m) := by
    let W := (fun z : Config 1 × Config 1 => corRefill (A x) z.1 z.2) ⁻¹' E m
    have hW : MeasurableSet W := (hE m).preimage (measurable_corRefill (A x))
    calc
      _ = (P.prod P) W := (Measure.prod_apply hW).symm
      _ = _ := by
        rw [← Measure.map_apply (measurable_corRefill (A x)) (hE m), (corRefill_map_prod F P hP (A
          x)).2]
  let e := ENNReal.ofReal (Real.exp s)
  have he : e * ENNReal.ofReal (Real.exp (-s)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg s), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hpoint : ∀ᵐ ω ∂P, V.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      e * ∑ x ∈ B, ∑ m ∈ I, g x m ω := by
    filter_upwards [hgood] with ω hω
    by_cases hw : ω ∈ V
    · obtain ⟨x, hx, hp⟩ := hω hw
      rw [indicator_of_mem hw, ← he]
      exact mul_le_mul' le_rfl (hp.trans (Finset.single_le_sum (f := fun y => ∑ m ∈ I,
        g y m ω) (fun _ _ => bot_le)
        ((Set.Finite.mem_toFinset hb).mpr hx)))
    · rw [indicator_of_notMem hw]
      exact bot_le
  have hcard : B.card ≤ (4 * R + 1)^2 := by
    change hb.toFinset.card ≤ _
    rw [← Set.ncard_eq_toFinset_card _ hb]
    simpa only [← Nat.mul_assoc, show (2 : ℕ) * 2 = 4 by decide] using corBox_ncard_le k p (2 * R)
  calc
    _ = ∫⁻ ω, V.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      rw [lintegral_indicator_const hV, one_mul]
    _ ≤ _ := lintegral_mono_ae hpoint
    _ = e * (B.card : ℝ≥0∞) * ∑ m ∈ I, P (E m) := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ =>
        Finset.measurable_sum _ fun m _ => hg x m)]
      rw [lintegral_finsetSum B (fun x _ => Finset.measurable_sum _ fun m _ => hg x m)]
      simp_rw [lintegral_finsetSum I (fun m _ => hg _ m), hmean]
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl (Nat.cast_le.mpr hcard)) le_rfl

theorem corCount_lintegral_activated_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (ε C₀ a C C₂ : ℝ) (K₀ K C₃ : ℕ)
    (hK₀ : 2 ≤ K₀) (hC₀ : 0 ≤ C₀) (hε : 0 ≤ ε) (ha : 0 < a) (hεa : 2 * ε ≤ a / 2)
    (hμa : ∀ k : ℤ, |k| ≤ 1 → ∀ z : Vertex 1, a * corRadius k z ≤ μ.val (point z))
    (hC : 2 ≤ C) (hC₂ : C + 1 + 10 * (2 * C + 2) ≤ C₂) (hC₃ : 1 ≤ C₃)
    (hbox : C₂ + C ≤ a / 2 * C₃) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
      ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ), corOrderedOffers S T G H (corVertical μ k - κ) →
      (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
      ∀ (h s : ℝ) (ℓ R : ℕ), 1 ≤ h → h ≤ ℓ → ℓ ≤ R →
      ∀ (V : Vertex 1 → Set (ℝ × Config 1)), (∀ p, MeasurableSet (V p)) →
      (∀ᵐ ω ∂P, ∀ c p, (c, ω) ∈ V p →
        corContact k N S T G H f h c ω p ∧ corRegularAbove μ k N ε C₀ K₀ ω p R ∧
        ∃ x ∈ corBox k p (2 * R), ∃ saving : ℝ, 0 < saving ∧
          ENNReal.ofReal (Real.exp (-s)) ≤
            P {ξ | corActivated k N S T G H f h c saving (C * ℓ) (C * h) (C * R) p ω
              (corRefill (corFillEdges k N x (K * ℓ)) ω ξ)}) →
      (∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | (c, ω) ∈ V p}) ≤
        ENNReal.ofReal (B * (R : ℝ) ^ 6 * Real.exp s) := by
  classical
  obtain ⟨B, hB, hmark⟩ := cor_lintegral_marked_le F hexp hzero P hP μ hμ κ hκ
    (C + 1) C₂ (2 * C + 2) C₃ (by positivity) hC₂ hC₃ (by linarith only [hC])
  refine ⟨25 * B, by positivity, ?_⟩
  intro k N hk hN S T G H f hST hf h s ℓ R hh hhℓ hℓR V hV hact
  have hhR : h ≤ (R : ℝ) := hhℓ.trans (Nat.cast_le.mpr hℓR)
  let I := Finset.Icc ⌈h⌉₊ ⌊(2 * C + 2) * R⌋₊
  let A (x : Vertex 1) := corFillEdges k N x (K * ℓ)
  let E (c : ℝ) (p : Vertex 1) (m : ℕ) := {ω |
    corMarked k N S T G H f h c ω m R (C + 1) C₂ C₃ p}
  have hEx := ae_corContact_exits F hexp hzero P hP μ hμ κ hκ k N hk hN f hf
  have hBest := ae_corBest_eq_route_min F hexp hzero P hP μ hμ κ hκ k N hk hN
    S T (.inl (corOrderedOffers_nonempty hST).1) G H f hf
  have hGeo := ae_cor_cost_ball_finite_and_timeIn_attained F hzero P hP
  let Q (ζ : Config 1) : Prop :=
      (∀ c : ℝ, ∃ u : ℝ, corBest k N (↑S) (↑T) G H f c ζ = (u : EReal)) ∧
      (∀ u v : Vertex 1, corInStrip k 0 N u → corInStrip k 0 N v →
        ∃ γ : (latticeGraph 1).Walk u v, corWalkIn (corStripEdges k 0 N) γ ∧
          (walkCost ζ γ : ℝ≥0∞) = corTime k 0 N ζ u v) ∧
      (∀ z, corInStrip k 0 N z →
        ∃ (j : ℤ) (γ : (latticeGraph 1).Walk z (corVtx k N j)),
          corWalkIn (corStripEdges k 0 N) γ ∧
            corExit k N f ζ z = (((walkCost ζ γ : ℝ) + f j : ℝ) : EReal))
  have hfresh : ∀ᵐ ω ∂P, ∀ x : Vertex 1, ∀ᵐ ξ ∂P, Q (corRefill (A x) ω ξ) := by
    apply ae_all_iff.mpr
    intro x
    obtain ⟨hm, he⟩ := corRefill_map_prod F P hP (A x)
    refine Measure.ae_ae_of_ae_prod (p := fun z => Q (corRefill (A x) z.1 z.2)) ?_
    apply ae_of_ae_map hm.aemeasurable
    rw [he]
    filter_upwards [hBest, hGeo, hEx] with ζ hU hG hT
    refine ⟨fun c => ?_, fun u v hu hv => ?_, fun z hz => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, he⟩ := hU c
      exact ⟨_, he⟩
    · obtain ⟨γ, _, hs, hc⟩ := hG.2 (corStripEdges k 0 N) u v
        (corTime_lt_top hk (by simpa only [zero_add] using hN) ζ hu hv)
      exact ⟨γ, hs, hc⟩
    · obtain ⟨j, γ, _, hg, he⟩ := hT z hz
      exact ⟨j, γ, hg, he⟩
  have hmeasure (c : ℝ) (p : Vertex 1) : P {ω | (c, ω) ∈ V p} ≤
      ENNReal.ofReal (Real.exp s) * (((4 * R + 1)^2 : ℕ) : ℝ≥0∞) * ∑ m ∈ I, P (E c p m) := by
    refine corCount_measure_le_of_refill F P hP (k := k) (p := p) (fun m => ?_)
      (measurable_prodMk_left (hV p)) A s ?_
    · exact measurable_prodMk_left (measurableSet_corMarked k N S T G H f h m R (C + 1) C₂ C₃ p)
    filter_upwards [hact, hBest, hEx, hfresh] with ω hactω hUω hVω hfω hw
    obtain ⟨hp, hreg, x, hx, saving, hs, hpr⟩ := hactω c p hw
    refine ⟨x, hx, hpr.trans ((measure_mono_ae ?_).trans (measure_biUnion_finset_le I _))⟩
    filter_upwards [hfω x] with ξ hfresh hactξ
    obtain ⟨hUξ, hGξ, hTξ⟩ := hfresh
    have hVnonbot (z : Vertex 1) (hz : corInStrip k 0 N z) : corExit k N f ω z ≠ ⊥ := by
      obtain ⟨_, _, _, _, he⟩ := hVω z hz
      rw [he]
      exact EReal.coe_ne_bot _
    obtain ⟨m, hm, hmarked⟩ := corCount_exists_mark_of_activated hk hN hK₀ hC₀ hε ha hεa
      (hμa k hk) hC hh hhℓ hℓR hC₃ hbox hp hreg hs hactξ
      (by obtain ⟨_, _, _, _, _, _, _, he⟩ := hUω c; exact ⟨_, he⟩)
      (hUξ c) hVnonbot hGξ hTξ
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, hmarked⟩⟩
  have hmeas : Measurable (fun c : ℝ => ∑' p : Vertex 1, ∑ m ∈ I, P (E c p m)) :=
    Measurable.tsum fun p => Finset.measurable_sum _ fun m _ =>
      measurable_measure_prodMk_left (measurableSet_corMarked k N S T G H f h m R (C + 1) C₂ C₃ p)
  let d := ENNReal.ofReal (Real.exp s) * (((4 * R + 1)^2 : ℕ) : ℝ≥0∞)
  calc
    _ ≤ ∫⁻ c : ℝ, d * ∑' p : Vertex 1, ∑ m ∈ I, P (E c p m) := by
      apply lintegral_mono
      intro c
      dsimp only
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum (hmeasure c)
    _ ≤ d * ENNReal.ofReal (B * (R : ℝ)^4) := by
      rw [lintegral_const_mul _ hmeas]
      exact mul_le_mul' le_rfl (hmark k N hk hN S T G H f hST hf h R hh hhR)
    _ ≤ _ := by
      dsimp only [d]
      rw [← ENNReal.ofReal_natCast ((4 * R + 1)^2),
        ← ENNReal.ofReal_mul (Real.exp_nonneg s), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hR : 1 ≤ (R : ℝ) := hh.trans hhR
      push_cast
      calc
        _ ≤ Real.exp s * (5 * (R : ℝ))^2 * (B * (R : ℝ)^4) := by
          gcongr
          linarith only [hR]
        _ = _ := by ring

end FPPLattice
