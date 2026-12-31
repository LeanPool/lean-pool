/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint losses in the integrated no-meeting comparison

The first family is translated by `m` while the second family stays in place.
The two affine changes cancel at the endpoints of the translated route.
The lag window converts the resulting physical cost into an integrated bound,
with the transfer loss carried by a nonnegative density.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

private theorem int_nomeet_scale_pos (μ : PtNorm 1) (n : ℕ+) (t : ℝ) :
    0 < scaleR μ (n : ℕ) t := by
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  exact (scaleR_spec μ hn t).1

private theorem int_nomeet_shifted_dist_cost_le {q M : ℝ} (hq : 0 < q)
    (hM : 0 ≤ M) (m : ℕ) (x : ℝ) (S : Set ℝ) :
    q * M * Metric.infDist (x / q ^ 2) S ≤
      q * M * Metric.infDist ((x + m) / q ^ 2) S + M * m / q := by
  have hdist : dist (x / q ^ 2) ((x + m) / q ^ 2) = (m : ℝ) / q ^ 2 := by
    rw [Real.dist_eq, ← sub_div, show x - (x + m) = -(m : ℝ) by ring,
      neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have h := Metric.infDist_le_infDist_add_dist
    (x := x / q ^ 2) (y := (x + m) / q ^ 2) (s := S)
  rw [hdist] at h
  have hscale : q * M * ((m : ℝ) / q ^ 2) = M * m / q := by
    field_simp [hq.ne']
  simpa only [mul_add, hscale] using mul_le_mul_of_nonneg_left h (mul_nonneg hq.le hM)

/-- Moving both endpoints by the same amount removes the tilt from the loss. -/
private theorem int_nomeet_endpoint_cost_le {q M : ℝ} (hq : 0 < q) (hM : 0 ≤ M)
    (ε : ℝ) (hε : 0 ≤ ε) (b a z x y : ℝ) (m : ℕ) (I Y : Set ℝ) :
    (b * x + q * M * Metric.infDist (x / q ^ 2) I + ε * x) +
        (a - b * (y - z) + q * M * Metric.infDist ((y - z) / q ^ 2) Y) ≤
      (b * (x + m) + q * M * Metric.infDist ((x + m) / q ^ 2) I + ε * (x + m)) +
        (a - b * ((y + m) - z) +
          q * M * Metric.infDist (((y + m) - z) / q ^ 2) Y) +
        (2 * M * m / q + m * ε) := by
  have hI := int_nomeet_shifted_dist_cost_le hq hM m x I
  have hY := int_nomeet_shifted_dist_cost_le hq hM m (y - z) Y
  rw [show y - z + m = y + m - z by ring] at hY
  have hshift : 0 ≤ (m : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hbudget : 2 * M * (m : ℝ) / q = M * m / q + M * m / q := by ring
  rw [hbudget]
  linarith only [hI, hY, hshift]

/-- Compare family minima by testing every candidate at the same physical pair.
The passage time can be infinite. -/
private theorem int_nomeet_famMin_le_add (N : ℤ) (ω : Config 1)
    (D D' : Finset ℤ) (G G' F F' : ℤ → ℝ) (B : ℝ) (hsub : D ⊆ D')
    (hcost : ∀ i ∈ D, ∀ j, G' i + F' j ≤ G i + F j + B) :
    famMin N ω D' G' F' ≤ famMin N ω D G F + (B : EReal) := by
  rw [← famMin_add_lag N ω D G F B]
  unfold famMin
  refine le_iInf fun i => le_iInf fun hi => le_iInf fun j => ?_
  have htest := (iInf₂_le i (hsub hi) :
    (⨅ k ∈ D', ⨅ l : ℤ, (G' k : EReal) +
      (stripTime 0 N ω (vtx 0 k) (vtx N l) : EReal) + (F' l : EReal)) ≤ _)
  refine htest.trans ((iInf_le _ j).trans ?_)
  let d : EReal := (stripTime 0 N ω (vtx 0 i) (vtx N j) : EReal)
  calc
    (G' i : EReal) + d + (F' j : EReal) = ((G' i + F' j : ℝ) : EReal) + d := by
      rw [EReal.coe_add]
      ac_rfl
    _ ≤ ((G i + F j + B : ℝ) : EReal) + d :=
      add_le_add_left (EReal.coe_le_coe_iff.mpr (hcost i hi j)) _
    _ = ((G i + B : ℝ) : EReal) + d + (F j : EReal) := by
      simp only [EReal.coe_add]
      ac_rfl

private theorem int_nomeet_shifted_starts_subset (A m : ℕ) :
    (Finset.Icc (-(A : ℤ)) A).image (fun i => i - (m : ℤ)) ⊆
      Finset.Icc (-((A : ℤ) + (m : ℤ))) ((A : ℤ) + (m : ℤ)) := by
  intro i hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem int_nomeet_starts_subset (A m : ℕ) :
    Finset.Icc (-(A : ℤ)) A ⊆
      Finset.Icc (-((A : ℤ) + (m : ℤ))) ((A : ℤ) + (m : ℤ)) := by
  intro i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem int_nomeet_min_add (a b : EReal) (B : ℝ) :
    min a b + (B : EReal) = min (a + (B : EReal)) (b + (B : EReal)) :=
  (show Monotone (fun x : EReal => x + (B : EReal)) from
    fun _ _ hab => add_le_add_left hab _).map_min

/-- Widening the starts absorbs the translated first family at the price of
the two distance penalties and the entrance perturbation. -/
theorem int_nomeet_widened_le_shifted_add (μ : PtNorm 1) (n : ℕ+)
    (t γ h ξ M : ℝ) (hM : 0 ≤ M) (m : ℕ) (I J Y : Set ℝ)
    (ω : Config 1) (c : ℝ) :
    let q := scaleR μ (n : ℕ) t
    let N := intNomeetLength n h
    let K := intNomeetCompetition μ n t γ h ξ M 0 I J Y
    let K' := intNomeetCompetition μ n t γ h ξ M m I J Y
    K'.U ω c ≤ powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c +
      ((2 * M * (m : ℝ) / q + m * intNomeetPerturbation n : ℝ) : EReal) := by
  let q := scaleR μ (n : ℕ) t
  let N := intNomeetLength n h
  let K := intNomeetCompetition μ n t γ h ξ M 0 I J Y
  let K' := intNomeetCompetition μ n t γ h ξ M m I J Y
  let B := 2 * M * (m : ℝ) / q + m * intNomeetPerturbation n
  have hq : 0 < q := int_nomeet_scale_pos μ n t
  have hε : 0 ≤ intNomeetPerturbation n := by unfold intNomeetPerturbation; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hfirst :
      famMin N ω K'.I₁ K'.G₁ K'.F ≤
        famMin N ω (K.I₁.image (fun i => i - (m : ℤ)))
          (fun i => K.G₁ (i + m)) (fun j => K.F (j + m)) + (B : EReal) := by
    apply int_nomeet_famMin_le_add
    · simpa only [K, K', intNomeetCompetition, powCompetition, Int.natCast_zero, add_zero]
        using int_nomeet_shifted_starts_subset (intNomeetCutoff n ξ) m
    · intro i _ j
      dsimp only [K, K', intNomeetCompetition, powCompetition]
      push_cast
      exact int_nomeet_endpoint_cost_le hq hM _ hε (intNomeetTilt μ n t γ)
        (-(N : ℝ) * slopeCost μ t) (t * N) i j m I Y
  have hsecond : famMin N ω K'.I₂ K'.G₂ K'.F ≤ famMin N ω K.I₂ K.G₂ K.F := by
    have hsub : K.I₂ ⊆ K'.I₂ := by
      simpa only [K, K', intNomeetCompetition, powCompetition, Int.natCast_zero, add_zero]
        using int_nomeet_starts_subset (intNomeetCutoff n ξ) m
    have hle := int_nomeet_famMin_le_add N ω K.I₂ K'.I₂ K.G₂ K'.G₂ K.F K'.F 0 hsub
      (fun i _ j => by
        change K.G₂ i + K.F j ≤ K.G₂ i + K.F j + 0
        rw [add_zero])
    simpa only [EReal.coe_zero, add_zero] using hle
  change K'.U ω c ≤ powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c + (B : EReal)
  rw [StripCompetition.U, famMin_add_lag, powShiftedTwoMin, int_nomeet_min_add]
  refine min_le_min hfirst ?_
  exact (add_le_add_left hsecond _).trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr hB))

/-- If two extended costs are almost surely real, a pointwise additive comparison
passes to their means with the same additive constant under a probability law. -/
private theorem int_nomeet_integral_le_add (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (f g : Config 1 → EReal) (B : ℝ)
    (hf : Integrable (fun ω => (f ω).toReal) P)
    (hg : Integrable (fun ω => (g ω).toReal) P)
    (hreal : ∀ᵐ ω ∂P, ((f ω).toReal : EReal) = f ω ∧ ((g ω).toReal : EReal) = g ω)
    (hbound : ∀ ω, f ω ≤ g ω + (B : EReal)) :
    (∫ ω, (f ω).toReal ∂P) ≤ (∫ ω, (g ω).toReal ∂P) + B := by
  have hcompare : ∀ᵐ ω ∂P, (f ω).toReal ≤ (g ω).toReal + B := by
    filter_upwards [hreal] with ω hω
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, hω.1, hω.2]
    exact hbound ω
  have hconst : Integrable (fun _ : Config 1 => B) P := integrable_const B
  calc
    (∫ ω, (f ω).toReal ∂P) ≤ ∫ ω, (g ω).toReal + B ∂P :=
      integral_mono_ae hf (hg.add hconst) hcompare
    _ = (∫ ω, (g ω).toReal ∂P) + B := by
      rw [integral_add hg hconst, integral_const, probReal_univ, one_smul]

private theorem int_nomeet_lag_min_le_add (a b : EReal) (c d : ℝ) :
    min a (b + (c : EReal)) ≤ min a (b + (d : EReal)) + (dist c d : EReal) := by
  rw [int_nomeet_min_add]
  apply min_le_min
  · exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr dist_nonneg)
  · rw [add_assoc, ← EReal.coe_add]
    apply add_le_add_right
    apply EReal.coe_le_coe_iff.mpr
    rw [Real.dist_eq]
    linarith only [le_abs_self (c - d)]

/-- A minimum of two extended costs with one lagged branch has a 1-Lipschitz mean
when the minimum is almost surely real and integrable at every lag. -/
private theorem int_nomeet_lipschitz_lag_mean (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (a b : Config 1 → EReal)
    (hreal : ∀ c : ℝ, ∀ᵐ ω ∂P,
      ((min (a ω) (b ω + (c : EReal))).toReal : EReal) = min (a ω) (b ω + (c : EReal)))
    (hint : ∀ c : ℝ, Integrable (fun ω => (min (a ω) (b ω + (c : EReal))).toReal) P) :
    LipschitzWith 1 (fun c : ℝ => ∫ ω, (min (a ω) (b ω + (c : EReal))).toReal ∂P) := by
  refine LipschitzWith.of_le_add fun c d => ?_
  exact int_nomeet_integral_le_add P _ _ (dist c d) (hint c) (hint d)
    ((hreal c).and (hreal d)) fun ω => int_nomeet_lag_min_le_add (a ω) (b ω) c d

private theorem int_nomeet_lipschitz_mean (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (K : StripCompetition)
    (hreal : ∀ c : ℝ, ∀ᵐ ω ∂P, ((K.U ω c).toReal : EReal) = K.U ω c)
    (hint : ∀ c : ℝ, Integrable (fun ω => (K.U ω c).toReal) P) :
    LipschitzWith 1 (intNomeetMean P K) := by
  simp only [StripCompetition.U, famMin_add_lag] at hreal hint
  have hform : intNomeetMean P K = fun c : ℝ =>
      ∫ ω, (min (famMin K.N ω K.I₁ K.G₁ K.F)
        (famMin K.N ω K.I₂ K.G₂ K.F + (c : EReal))).toReal ∂P := by
    funext c
    simp only [intNomeetMean, StripCompetition.U, famMin_add_lag]
  rw [hform]
  exact int_nomeet_lipschitz_lag_mean P
    (fun ω => famMin K.N ω K.I₁ K.G₁ K.F)
    (fun ω => famMin K.N ω K.I₂ K.G₂ K.F) hreal hint

private theorem int_nomeet_lipschitz_shifted_mean (P : Measure (Config 1))
    [IsProbabilityMeasure P] (N m : ℕ) (K : StripCompetition)
    (hreal : ∀ c : ℝ, ∀ᵐ ω ∂P,
      ((powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c).toReal : EReal) =
        powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c)
    (hint : ∀ c : ℝ,
      Integrable (fun ω => (powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c).toReal) P) :
    LipschitzWith 1 (intNomeetShiftedMean P N m K) := by
  exact int_nomeet_lipschitz_lag_mean P
    (fun ω => famMin N ω (K.I₁.image (fun i => i - (m : ℤ)))
      (fun i => K.G₁ (i + m)) (fun j => K.F (j + m)))
    (fun ω => famMin N ω K.I₂ K.G₂ K.F) hreal hint

private theorem int_nomeet_window_integral_const {q δ : ℝ} (hq : 0 < q)
    (hδ : 0 ≤ δ) (B : ℝ) :
    (∫ _ in intNomeetLagWindow q δ, B) = 6 * δ * q * B := by
  have hlen : 3 * δ * q - (-3 * δ * q) = 6 * δ * q := by ring
  have hnonneg : 0 ≤ 6 * δ * q := by positivity
  rw [intNomeetLagWindow, integral_const, measureReal_def, Measure.restrict_apply_univ,
    Real.volume_Icc, hlen, ENNReal.toReal_ofReal hnonneg, smul_eq_mul]

/-- A real integrable difference bounded by a constant is charged at most that
constant times the window length. The transfer density is charged on the full line. -/
private theorem int_nomeet_integral_window_le {q δ B : ℝ} (hq : 0 < q) (hδ : 0 ≤ δ)
    (D : ℝ → ℝ) (hD : IntegrableOn D (intNomeetLagWindow q δ)) (hle : ∀ c, D c ≤ B)
    (ℓ : ℝ → ℝ≥0∞) (hℓ : Measurable ℓ) (hfinite : (∫⁻ c, ℓ c) < ⊤) :
    (∫ c in intNomeetLagWindow q δ, (ℓ c).toReal + D c) ≤
      (∫⁻ c, ℓ c).toReal + 6 * δ * q * B := by
  let L := intNomeetLagWindow q δ
  have hℓint : Integrable (fun c => (ℓ c).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hℓ.aemeasurable hfinite.ne
  have hℓle : (∫ c in L, (ℓ c).toReal) ≤ (∫⁻ c, ℓ c).toReal := by
    rw [← integral_toReal hℓ.aemeasurable (ae_lt_top hℓ hfinite.ne)]
    exact setIntegral_le_integral hℓint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  have hconst : IntegrableOn (fun _ : ℝ => B) L :=
    continuous_const.integrableOn_Icc
  have hDle : (∫ c in L, D c) ≤ 6 * δ * q * B := by
    rw [← int_nomeet_window_integral_const hq hδ B]
    exact integral_mono hD hconst hle
  change (∫ c in L, (ℓ c).toReal + D c) ≤ _
  rw [integral_add hℓint.integrableOn hD]
  exact add_le_add hℓle hDle

/-- Integrated endpoint loss with the domain finiteness and integrability theorem
supplied as the conditional packet input. -/
theorem int_nomeet_integrated_loss_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_nomeet_minima_integrable :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (n : ℕ+) (t γ h ξ M : ℝ) (m : ℕ) (I J Y : Set ℝ)
        (_hN : 2 ≤ intNomeetLength n h) (_hM : 0 ≤ M)
        (_hb : |intNomeetTilt μ n t γ| < μ.val (pt2 0 1)),
        let N := intNomeetLength n h
        let K := intNomeetCompetition μ n t γ h ξ M 0 I J Y
        let K' := intNomeetCompetition μ n t γ h ξ M m I J Y
        let V := fun (c : ℝ) (ω : Config 1) => powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c
        ∀ c : ℝ,
          (∀ᵐ ω ∂P, ((K.U ω c).toReal : EReal) = K.U ω c ∧
            ((K'.U ω c).toReal : EReal) = K'.U ω c ∧ ((V c ω).toReal : EReal) = V c ω) ∧
          Integrable (fun ω => (K.U ω c).toReal) P ∧
          Integrable (fun ω => (K'.U ω c).toReal) P ∧
          Integrable (fun ω => (V c ω).toReal) P)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ+) (t γ h ξ M δ : ℝ) (m : ℕ) (I J Y : Set ℝ)
    (hN : 2 ≤ intNomeetLength n h) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hb : |intNomeetTilt μ n t γ| < μ.val (pt2 0 1))
    (ℓ : ℝ → ℝ≥0∞) (hℓ : Measurable ℓ) (hfinite : (∫⁻ c, ℓ c) < ⊤) :
    let q := scaleR μ (n : ℕ) t
    let N := intNomeetLength n h
    let K := intNomeetCompetition μ n t γ h ξ M 0 I J Y
    let K' := intNomeetCompetition μ n t γ h ξ M m I J Y
    let L := intNomeetLagWindow q δ
    let D := fun c => intNomeetMean P K' c - intNomeetShiftedMean P N m K c
    IntegrableOn D L ∧
      (∫ c in L, (ℓ c).toReal + D c) ≤ (∫⁻ c, ℓ c).toReal +
        12 * M * m * δ + 6 * δ * q * m * intNomeetPerturbation n := by
  let q := scaleR μ (n : ℕ) t
  let N := intNomeetLength n h
  let K := intNomeetCompetition μ n t γ h ξ M 0 I J Y
  let K' := intNomeetCompetition μ n t γ h ξ M m I J Y
  let L := intNomeetLagWindow q δ
  let D := fun c => intNomeetMean P K' c - intNomeetShiftedMean P N m K c
  let V := fun (c : ℝ) (ω : Config 1) => powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c
  let B := 2 * M * (m : ℝ) / q + m * intNomeetPerturbation n
  have hq : 0 < q := int_nomeet_scale_pos μ n t
  have hdom := h_int_nomeet_minima_integrable F hexp hatom P hP μ hμ n t γ h ξ M
    m I J Y hN hM hb
  have hreals (c : ℝ) :
      ∀ᵐ ω ∂P, ((K'.U ω c).toReal : EReal) = K'.U ω c ∧
        ((V c ω).toReal : EReal) = V c ω :=
    (hdom c).1.mono fun _ hω => hω.2
  have hK'int (c : ℝ) : Integrable (fun ω => (K'.U ω c).toReal) P := (hdom c).2.2.1
  have hVint (c : ℝ) : Integrable (fun ω => (V c ω).toReal) P := (hdom c).2.2.2
  have hK'lip := int_nomeet_lipschitz_mean P K'
    (fun c => (hreals c).mono fun _ hω => hω.1) hK'int
  have hVlip := int_nomeet_lipschitz_shifted_mean P N m K
    (fun c => (hreals c).mono fun _ hω => hω.2) hVint
  have hDcont : Continuous D := hK'lip.continuous.sub hVlip.continuous
  have hDint : IntegrableOn D L := hDcont.integrableOn_Icc
  have hDle (c : ℝ) : D c ≤ B := by
    have hmean : intNomeetMean P K' c ≤ intNomeetShiftedMean P N m K c + B :=
      int_nomeet_integral_le_add P (fun ω => K'.U ω c) (V c) B
        (hK'int c) (hVint c) (hreals c)
        (fun ω => int_nomeet_widened_le_shifted_add μ n t γ h ξ M hM m I J Y ω c)
    exact sub_le_iff_le_add'.mpr hmean
  change IntegrableOn D L ∧ _
  refine ⟨hDint, ?_⟩
  have hint := int_nomeet_integral_window_le hq hδ D hDint hDle ℓ hℓ hfinite
  have hscale : 6 * δ * q * B =
      12 * M * m * δ + 6 * δ * q * m * intNomeetPerturbation n := by
    dsimp only [B]
    field_simp [hq.ne']
    ring
  rw [hscale, ← add_assoc] at hint
  exact hint

end FPPLattice
