/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated saving on the meeting event

The unit lag witness supplies the mass on which the switch saves two units
with positive conditional probability. The transfer charge is integrated in
the original field and then in lag, as in intrinsic.tex, lines 283–292 and
319–325.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

/-- Average a two-unit improvement with respect to the fresh probability law. -/
private theorem int_nomeet_save_fresh {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → EReal) (C p₀ : ℝ)
    (hp₀ : 0 < p₀) (hZ : Measurable fun x => (Z x).toReal)
    (hZi : Integrable (fun x => (Z x).toReal) P)
    (hZfin : ∀ᵐ x ∂P, ((Z x).toReal : EReal) = Z x)
    (hupper : ∀ x, Z x ≤ (C : EReal)) {D : Prop} [Decidable D]
    (hsave : D → ENNReal.ofReal p₀ ≤ P {x | Z x + 2 ≤ (C : EReal)}) :
    (∫ x, (Z x).toReal ∂P) ≤ C - if D then 2 * p₀ else 0 := by
  let A := {x | (Z x).toReal + 2 ≤ C}
  have hA : MeasurableSet A := measurableSet_le (hZ.add_const 2) measurable_const
  have hbound : ∀ᵐ x ∂P, (Z x).toReal ≤ C - A.indicator (fun _ => (2 : ℝ)) x := by
    filter_upwards [hZfin] with x hx
    by_cases hmem : x ∈ A
    · rw [indicator_of_mem hmem]
      exact le_sub_iff_add_le.mpr hmem
    · rw [indicator_of_notMem hmem, sub_zero]
      exact EReal.coe_le_coe_iff.mp (hx.trans_le (hupper x))
  have hind : Integrable (A.indicator (fun _ => (2 : ℝ))) P :=
    (integrable_const 2).indicator hA
  calc
    (∫ x, (Z x).toReal ∂P) ≤ ∫ x, C - A.indicator (fun _ => (2 : ℝ)) x ∂P :=
      integral_mono_ae hZi ((integrable_const C).sub hind) hbound
    _ = C - (P A).toReal * 2 := by
      rw [integral_sub (integrable_const C) hind, integral_indicator_const 2 hA]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
    _ ≤ C - if D then 2 * p₀ else 0 := by
      apply sub_le_sub_left
      split_ifs with hD
      · have hmeasure : P {x | Z x + 2 ≤ (C : EReal)} ≤ P A := by
          apply measure_mono_ae
          filter_upwards [hZfin] with x hx hsaveX
          change (Z x).toReal + 2 ≤ C
          apply EReal.coe_le_coe_iff.mp
          rw [EReal.coe_add, hx]
          exact hsaveX
        have hprob : p₀ ≤ (P A).toReal := by
          rw [← ENNReal.toReal_ofReal hp₀.le]
          exact ENNReal.toReal_mono (measure_ne_top P A) ((hsave hD).trans hmeasure)
        linarith only [hprob]
      · exact mul_nonneg ENNReal.toReal_nonneg (by norm_num)

/-- At a fixed lag, pull the translated minimum back through the copied-field
law, integrate first over the fresh field, and then over the original field. -/
private theorem int_nomeet_save_at_lag
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (K : StripCompetition) (N m : ℕ) (c p₀ : ℝ) (hp₀ : 0 < p₀)
    (V : Config 1 → EReal)
    (hV : V = fun ω => powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c)
    (cost : Config 1 → ℝ≥0∞) (hcost : Measurable cost) (hcostFin : (∫⁻ ω, cost ω ∂P) ≠ ∞)
    (D : Set (Config 1)) (hD : MeasurableSet D)
    (fill : Config 1 × Config 1 → Config 1) (hfill : Measurable fill)
    (hlaw : (P.prod P).map fill = P)
    (hfin : ∀ᵐ ω ∂P, ((K.U ω c).toReal : EReal) = K.U ω c ∧
      ((V ω).toReal : EReal) = V ω)
    (hiU : Integrable (fun ω => (K.U ω c).toReal) P)
    (hiV : Integrable (fun ω => (V ω).toReal) P)
    (hcomp : ∀ᵐ ω ∂P, (∀ fresh, V (fill (ω, fresh)) ≤ K.U ω c + (cost ω : EReal)) ∧
      (ω ∈ D → ENNReal.ofReal p₀ ≤
        P {fresh | V (fill (ω, fresh)) + 2 ≤ K.U ω c + (cost ω : EReal)})) :
    intNomeetShiftedMean P N m K c - intNomeetMean P K c + 2 * p₀ * (P D).toReal ≤
      (∫⁻ ω, cost ω ∂P).toReal := by
  classical
  have hmV : Measurable fun ω => (V ω).toReal := by
    rw [hV]
    exact measurable_int_nomeet_shifted_mean_integrand N m K c
  have hiMap : Integrable (fun ω => (V ω).toReal) ((P.prod P).map fill) := by
    rw [hlaw]
    exact hiV
  let Z : Config 1 × Config 1 → ℝ := fun z => (V (fill z)).toReal
  have hiZ : Integrable Z (P.prod P) := hiMap.comp_measurable hfill
  have hfinMap : ∀ᵐ ω ∂(P.prod P).map fill, ((V ω).toReal : EReal) = V ω := by
    rw [hlaw]
    exact hfin.mono fun _ hw => hw.2
  have hfinZ : ∀ᵐ ω ∂P, ∀ᵐ fresh ∂P, ((V (fill (ω, fresh))).toReal : EReal) =
      V (fill (ω, fresh)) :=
    Measure.ae_ae_of_ae_prod (ae_of_ae_map hfill.aemeasurable hfinMap)
  have heq : intNomeetShiftedMean P N m K c = ∫ ω, ∫ fresh, Z (ω, fresh) ∂P ∂P := by
    calc
      intNomeetShiftedMean P N m K c = ∫ ω, (V ω).toReal ∂(P.prod P).map fill := by
        rw [hlaw, hV]
        rfl
      _ = ∫ z, Z z ∂P.prod P := integral_map hfill.aemeasurable hmV.aestronglyMeasurable
      _ = _ := integral_prod Z hiZ
  let saving := D.indicator (fun _ => 2 * p₀)
  have hiCost := integrable_toReal_of_lintegral_ne_top hcost.aemeasurable hcostFin
  have hiSaving : Integrable saving P := (integrable_const _).indicator hD
  have hcostAE := ae_lt_top hcost hcostFin
  have hae : ∀ᵐ ω ∂P,
      (∫ fresh, Z (ω, fresh) ∂P) ≤ (K.U ω c).toReal + (cost ω).toReal - saving ω := by
    filter_upwards [hiZ.prod_right_ae, hfinZ, hfin, hcostAE, hcomp] with ω hi hf hu hlt hc
    have hC : (((K.U ω c).toReal + (cost ω).toReal : ℝ) : EReal) =
        K.U ω c + (cost ω : EReal) := by
      rw [EReal.coe_add, hu.1, EReal.coe_ennreal_toReal hlt.ne]
    have h := int_nomeet_save_fresh P (fun fresh => V (fill (ω, fresh)))
      ((K.U ω c).toReal + (cost ω).toReal) p₀ hp₀
      (hmV.comp (hfill.comp (measurable_const.prodMk measurable_id)))
      hi hf (fun fresh => by rw [hC]; exact hc.1 fresh)
      (D := ω ∈ D) (fun hw => by simpa only [hC] using hc.2 hw)
    change (∫ fresh, Z (ω, fresh) ∂P) ≤ (K.U ω c).toReal + (cost ω).toReal - saving ω at h
    exact h
  have hmean := integral_mono_ae hiZ.integral_prod_left
    ((hiU.add hiCost).sub hiSaving) hae
  change (∫ ω, ∫ fresh, Z (ω, fresh) ∂P ∂P) ≤
    ∫ ω, (K.U ω c).toReal + (cost ω).toReal - saving ω ∂P at hmean
  have hsubtract := integral_sub (hiU.add hiCost) hiSaving
  simp only [Pi.add_apply] at hsubtract
  rw [← heq, hsubtract, integral_add hiU hiCost,
    integral_toReal hcost.aemeasurable hcostAE] at hmean
  have hsaving : (∫ ω, saving ω ∂P) = 2 * p₀ * (P D).toReal := by
    rw [integral_indicator_const _ hD, smul_eq_mul, measureReal_def, mul_comm]
  rw [hsaving] at hmean
  unfold intNomeetMean
  linarith only [hmean]

/-- Integrating the real section probabilities of a set supported on the lag
band gives its product mass. -/
private theorem int_nomeet_save_integral_sections
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {J : Set ℝ} (hJ : MeasurableSet J) {G : Set (ℝ × Config 1)}
    (hG : MeasurableSet G) (hsub : G ⊆ J ×ˢ (univ : Set (Config 1))) :
    (∫ c in J, (P {ω | (c, ω) ∈ G}).toReal) = ((volume.prod P) G).toReal := by
  let f : ℝ → ℝ≥0∞ := fun c => P (Prod.mk c ⁻¹' G)
  have hf : Measurable f := measurable_measure_prodMk_left hG
  have hfinite : ∀ᵐ c ∂volume.restrict J, f c < ∞ :=
    ae_of_all _ fun c => measure_lt_top P _
  change (∫ c in J, (f c).toReal) = ((volume.prod P) G).toReal
  rw [integral_toReal hf.aemeasurable hfinite, Measure.prod_apply hG,
    ← lintegral_indicator hJ]
  congr 1
  apply lintegral_congr
  intro c
  by_cases hc : c ∈ J
  · rw [indicator_of_mem hc]
  · have hempty : Prod.mk c ⁻¹' G = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hw => hc (hsub hw).1
    simp only [indicator_of_notMem hc, f, hempty, measure_empty]

/-- Deleting two exceptional sets costs at most the sum of their budgets. -/
private theorem int_nomeet_save_mass_sdiff
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) {W B H : Set Ω}
    (hB : MeasurableSet B) (hH : MeasurableSet H) (hWfin : Q W ≠ ∞)
    {ε : ℝ} (hε : 0 < ε)
    (hBm : Q B ≤ ENNReal.ofReal (ε / 2)) (hHm : Q H ≤ ENNReal.ofReal (ε / 2)) :
    (Q W).toReal - ε ≤ (Q (W \ (B ∪ H))).toReal := by
  have hUnion : Q (B ∪ H) ≤ ENNReal.ofReal ε := calc
    Q (B ∪ H) ≤ Q B + Q H := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hBm hHm
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
  have hInter : Q (W ∩ (B ∪ H)) ≤ ENNReal.ofReal ε :=
    (measure_mono inter_subset_right).trans hUnion
  have hInterReal : (Q (W ∩ (B ∪ H))).toReal ≤ ε := by
    simpa only [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hInter
  have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff (μ := Q) W (hB.union hH))
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hWfin (measure_mono inter_subset_left))
    (ne_top_of_le_ne_top hWfin (measure_mono sdiff_subset))] at hsum
  linarith only [hInterReal, hsum]

/-- A fixed positive strip-length coefficient eventually reaches every cutoff. -/
private theorem int_nomeet_save_eventually_length (h : ℝ) (hh : 0 < h) (N₀ : ℕ) :
    ∀ᶠ n : ℕ+ in atTop, N₀ ≤ intNomeetLength n h := by
  let n₀ : ℕ+ := ⟨⌈(N₀ : ℝ) / h⌉₊ + 1, Nat.succ_pos _⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hceil : ⌈(N₀ : ℝ) / h⌉₊ ≤ (n : ℕ) :=
    (Nat.le_succ _).trans (show (n₀ : ℕ) ≤ (n : ℕ) from hn)
  have hcast : ((⌈(N₀ : ℝ) / h⌉₊ : ℕ) : ℝ) ≤ (n : ℕ) := Nat.cast_le.mpr hceil
  apply Nat.le_floor
  rw [mul_comm h]
  exact (div_le_iff₀ hh).mp ((Nat.le_ceil _).trans hcast)

/-- The unit witness yields a positive integrated saving after the two exceptional
sets have been removed. The four upstream estimates enter as explicit premises. -/
theorem int_nomeet_integrated_saving_of_atom_lt_half_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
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
    (h_int_nomeet_ordered_offers_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η →
          ∀ (h M : ℝ), 0 < h → 10 ≤ M →
          ∀ᶠ n : ℕ+ in atTop, ∀ (t γ ξ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
          ∀ (Y : Set ℝ) (a b d e : ℝ), a ≤ b → b < d → d ≤ e →
            let N := intNomeetLength n h
            let p := intNomeetTilt μ n t γ
            let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
            2 ≤ N ∧ |p| ≤ μ.val (pt2 0 1) - 4 * κ ∧
            |p - deriv (slopeCost μ) t| ≤ η ∧
            (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
            PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F)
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
    (h_int_nomeet_switch_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (ξ h M a b d e u v : ℝ) (_hξ : 0 < ξ) (_hh : 0 < h) (_hM : 10 ≤ M)
        (hab : a ≤ b) (_hbd : b < d) (hde : d ≤ e) (huv : u ≤ v),
        ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
          ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
          ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
            let q := scaleR μ (n : ℕ) t
            let N := intNomeetLength n h
            let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
            let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
            let W := intNomeetLagWitness K E
            W ⊆ intNomeetLagWindow q δ ×ˢ (univ : Set (Config 1)) ∧
            ∃ H : Set (ℝ × Config 1), MeasurableSet H ∧ (volume.prod P) H ≤ ENNReal.ofReal ε ∧
              ∀ z ∈ W \ H, PowSwitch N (4 * m : ℝ) z.2 K.I₁ K.I₂ K.G₁ K.G₂ K.F z.1)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (ξ h M a b d e u v : ℝ) (hξ : 0 < ξ) (hh : 0 < h) (hM : 10 ≤ M)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (huv : u ≤ v) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ s : ℝ, 0 < s ∧ ∀ τ : ℝ, 0 < τ → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∀ᶠ n : ℕ+ in atTop, ∀ (t γ : ℝ), |t| ≤ 1 → |γ| ≤ 1 →
        let q := scaleR μ (n : ℕ) t
        let N := intNomeetLength n h
        let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) (Icc u v)
        let E := intNomeetMeet μ n t γ h ξ M δ a b d e u v hab hde huv
        let L := intNomeetLagWindow q δ
        ∃ (ℓ : ℝ → ℝ≥0∞) (G : Set (ℝ × Config 1)),
          Measurable ℓ ∧ (∫⁻ c, ℓ c) ≤ ENNReal.ofReal τ ∧
          MeasurableSet G ∧ G ⊆ intNomeetLagWitness K E ∧
          s * ((P E).toReal - ε) ≤ ∫ c in L, s * (P {ω | (c, ω) ∈ G}).toReal ∧
          (∀ᵐ c ∂volume,
            intNomeetShiftedMean P N m K c - intNomeetMean P K c +
              s * (P {ω | (c, ω) ∈ G}).toReal ≤ (ℓ c).toReal) := by
  obtain ⟨κ, hκ, hoffers⟩ := h_int_nomeet_ordered_offers_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨η, hη, hmove⟩ := h_pow_move_save_of_atom_lt_half F hexp hatom P hP μ hμ κ hκ
  obtain ⟨δ₁, hδ₁, hδ₁le, hswitch⟩ :=
    h_int_nomeet_switch_of_atom_lt_half F hexp hatom P hP μ hμ ξ h M a b d e u v
      hξ hh hM hab hbd hde huv
  refine ⟨δ₁, hδ₁, hδ₁le, ?_⟩
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨p₀, hp₀, hmoveBudget⟩ := hmove (ε / 2) hhalf
  refine ⟨2 * p₀, mul_pos (by norm_num) hp₀, ?_⟩
  intro τ hτ
  obtain ⟨m₀, hm₀, hmoveM⟩ := hmoveBudget τ hτ
  refine ⟨m₀, hm₀, ?_⟩
  intro m hm δ hδ hδle
  obtain ⟨N₀, _, hmoveN⟩ := hmoveM m hm
  filter_upwards [hoffers η hη h M hh hM, hswitch (ε / 2) hhalf m δ hδ hδle,
    int_nomeet_save_eventually_length h hh N₀] with n hoffersN hswitchN hlength
  intro t γ ht hγ q N K E J
  let p := intNomeetTilt μ n t γ
  let ψ : ℤ → ℝ := fun i => K.F i + p * i
  have hterminal : (fun y : ℤ => -p * y + ψ y) = K.F := by
    funext y
    dsimp only [ψ]
    ring
  obtain ⟨hN, htilt, hp, hψ, hordered⟩ := hoffersN t γ ξ ht hγ (Icc u v) a b d e hab hbd hde
  have ht' : |t| ≤ 3 / 2 := ht.trans (by norm_num)
  have hmoveK := hmoveN N hlength K.I₁ K.I₂ K.G₁ K.G₂ t p ψ ht' hp hψ
  dsimp only at hmoveK
  rw [hterminal] at hmoveK
  obtain ⟨charge, hcharge, hbudget, B, hB, hBm, hcopy⟩ := hmoveK hordered
  obtain ⟨hsub, H, hH, hHm, hswitchK⟩ := hswitchN t γ ht hγ
  obtain ⟨hW, hmass⟩ := int_nomeet_meet_lagWitness_measure P μ n t γ h ξ M δ a b d e u v
    hab hde huv
  let W := intNomeetLagWitness K E
  let G := W \ (B ∪ H)
  let ℓ : ℝ → ℝ≥0∞ := fun c => ∫⁻ ω, charge (c, ω) ∂P
  have hG : MeasurableSet G := hW.diff (hB.union hH)
  have hℓ : Measurable ℓ := hcharge.lintegral_prod_right'
  refine ⟨ℓ, G, hℓ, hbudget, hG, sdiff_subset, ?_, ?_⟩
  · have hmassLower : (P E).toReal - ε ≤ ((volume.prod P) G).toReal := by
      have hWfin : (volume.prod P) W ≠ ∞ := by
        change (volume.prod P) (intNomeetLagWitness K E) ≠ ∞
        rw [hmass]
        exact measure_ne_top P E
      have hlo := int_nomeet_save_mass_sdiff (volume.prod P) hB hH hWfin hε hBm hHm
      rwa [hmass] at hlo
    have hsections := int_nomeet_save_integral_sections P
      (show MeasurableSet J from measurableSet_Icc) hG (sdiff_subset.trans hsub)
    rw [integral_const_mul, hsections]
    exact mul_le_mul_of_nonneg_left hmassLower (mul_pos (by norm_num) hp₀).le
  · have hℓFin : ∀ᵐ c ∂volume, ℓ c < ∞ :=
      ae_lt_top hℓ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
    have htiltStrict : |p| < μ.val (pt2 0 1) := by linarith only [htilt, hκ]
    have hM₀ : 0 ≤ M := by linarith only [hM]
    have hdomain := h_int_nomeet_minima_integrable F hexp hatom P hP μ hμ n t γ h ξ M m
      (Icc a b) (Icc d e) (Icc u v) hN hM₀ htiltStrict
    filter_upwards [hℓFin, hcopy] with c hc hcopyC
    obtain ⟨copy, _, hfill, hlaw, hcomp⟩ := hcopyC
    let V := fun ω => powShiftedTwoMin N m ω K.I₁ K.I₂ K.G₁ K.G₂ K.F c
    let D := {ω | (c, ω) ∈ G}
    obtain ⟨hfin, hiU, _, hiV⟩ := hdomain c
    have hfin' : ∀ᵐ ω ∂P, ((K.U ω c).toReal : EReal) = K.U ω c ∧
        ((V ω).toReal : EReal) = V ω :=
      hfin.mono fun _ hw => ⟨hw.1, hw.2.2⟩
    refine int_nomeet_save_at_lag P K N m c p₀ hp₀ V rfl (fun ω => charge (c, ω))
      (hcharge.comp (measurable_const.prodMk measurable_id)) hc.ne D
      ((measurable_const.prodMk measurable_id) hG) _ hfill hlaw hfin' hiU hiV ?_
    filter_upwards [hcomp] with ω hw
    refine ⟨hw.1, fun hgood => ?_⟩
    have hz : (c, ω) ∈ W \ (B ∪ H) := hgood
    exact hw.2 (fun hb => hz.2 (Or.inl hb))
      (hswitchK (c, ω) ⟨hz.1, fun hh => hz.2 (Or.inr hh)⟩)

end FPPLattice
