/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Crude.Radius
import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import LeanPool.FPPFluctuations.Lattice.IntPinGain.Clipping
import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Vertical
import LeanPool.FPPFluctuations.Lattice.PowGain.LagSwitch
import LeanPool.FPPFluctuations.Lattice.PowGain.LagIntegral
import LeanPool.FPPFluctuations.Lattice.PowSave.Measurable
import LeanPool.FPPFluctuations.Lattice.Strip.Geodesic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The clipped gain at displaced pins (pl:1597–1614). The lag witness and comparison
follow the corresponding arguments in `Lattice/IntPinSwitch/Mass.lean` and
`Lattice/IntPinGain/Witness.lean`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

-- Put the common offset in the terminal offer to use the singleton switch lemma directly.
private noncomputable def penalty (n : ℕ) (b : ℝ) (a y : ℤ) : ℝ :=
  (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b

private noncomputable def terminal (n : ℕ) (p b : ℝ) (a y : ℤ) : ℝ :=
  -p * y + penalty n b a y

private noncomputable def pins (n : ℕ) (p b : ℝ) (i a : ℤ) : StripCompetition :=
  powCompetition n {i} {0} (fun k => p * k) (fun k => p * k) (terminal n p b a)

private def smallPin (n : ℕ) (p b H : ℝ) (k a : ℤ) : Set (Config 1) :=
  {ω | pinCost n p b k a ω ∈ Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}

private theorem pin_inf_add_real {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i + (a : EReal)) = (⨅ i, f i) + (a : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i => add_le_add_left (iInf_le f i) _)
  apply (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mp
  refine le_iInf fun i => ?_
  exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))).mpr (iInf_le _ i)

private theorem pin_route_price (n : ℕ) (p b : ℝ) (k a y : ℤ) :
    p * k + terminal n p b a y =
      -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b := by
  unfold terminal penalty
  ring

private theorem pin_fam_min (n : ℕ) (p b : ℝ) (k a : ℤ) (ω : Config 1) :
    famMin n ω {k} (fun k => p * k) (terminal n p b a) = pinCost n p b k a ω := by
  rw [pow_gain_famMin_singleton]
  unfold pinCost termCost
  rw [sub_eq_add_neg, ← EReal.coe_neg, ← pin_inf_add_real]
  refine iInf_congr fun y => ?_
  dsimp only
  rw [pin_route_price, sub_eq_add_neg, EReal.coe_add, add_assoc]

private theorem pin_shifted_min (n m : ℕ) (p b : ℝ) (k a : ℤ) (ω : Config 1) :
    famMin n ω (({k} : Finset ℤ).image (fun i => i - (m : ℤ))) (fun x => p * ((x + m : ℤ) : ℝ))
      (fun y => terminal n p b a (y + m)) = pinCost n p b (k - m) (a - m) ω := by
  rw [← pin_fam_min, Finset.image_singleton, pow_gain_famMin_singleton, pow_gain_famMin_singleton]
  congr 1
  funext y
  rw [pin_route_price, pin_route_price]
  push_cast
  ring_nf

private theorem pin_old_min (n : ℕ) (p b : ℝ) (i a : ℤ) (ω : Config 1) (c : ℝ) :
    (pins n p b i a).U ω c = min (pinCost n p b i a ω) (pinCost n p b 0 a ω + (c : EReal)) := by
  unfold StripCompetition.U
  rw [famMin_add_lag]
  change min (famMin n ω {i} (fun k => p * k) (terminal n p b a))
    (famMin n ω {0} (fun k => p * k) (terminal n p b a) + (c : EReal)) = _
  rw [pin_fam_min, pin_fam_min]

private theorem pin_new_min (n m : ℕ) (p b : ℝ) (i a : ℤ) (ω : Config 1) (c : ℝ) :
    powShiftedTwoMin n m ω {i} {0} (fun k => p * k) (fun k => p * k) (terminal n p b a) c =
      min (pinCost n p b (i - m) (a - m) ω) (pinCost n p b 0 a ω + (c : EReal)) := by
  unfold powShiftedTwoMin
  rw [pin_shifted_min, pin_fam_min]

private theorem pin_cost_measurable (n : ℕ) (p b : ℝ) (k a : ℤ) :
    Measurable (pinCost n p b k a) := by
  rw [show pinCost n p b k a = _ from funext (fun ω => (pin_fam_min n p b k a ω).symm)]
  exact measurable_int_nomeet_famMin _ _ _ _

private theorem penalty_lipschitz (n : ℕ) (b η : ℝ) (a : ℤ)
    (hlam : 0 ≤ (Real.log n ^ 3)⁻¹) (hη : (Real.log n ^ 3)⁻¹ ≤ η) :
    ∀ x y : ℤ, |penalty n b a x - penalty n b a y| ≤ η * |(x : ℝ) - y| := by
  intro x y
  have he : penalty n b a x - penalty n b a y =
      (Real.log n ^ 3)⁻¹ * (|(x : ℝ) - a| - |(y : ℝ) - a|) := by
    unfold penalty
    ring
  rw [he, abs_mul, abs_of_nonneg hlam]
  have h := abs_abs_sub_abs_le_abs_sub ((x : ℝ) - a) ((y : ℝ) - a)
  rw [sub_sub_sub_cancel_right] at h
  exact (mul_le_mul_of_nonneg_left h hlam).trans (mul_le_mul_of_nonneg_right hη (abs_nonneg _))

private theorem terminal_lipschitz (n : ℕ) (p b : ℝ) (a : ℤ) (M κ : ℝ)
    (hp : |p| ≤ M - 2 * κ) (hlam : 0 ≤ (Real.log n ^ 3)⁻¹)
    (hlamκ : (Real.log n ^ 3)⁻¹ ≤ κ) :
    ∀ x y : ℤ, |terminal n p b a x - terminal n p b a y| ≤ (M - κ) * |(x : ℝ) - y| := by
  intro x y
  have he : terminal n p b a x - terminal n p b a y =
      -p * ((x : ℝ) - y) + (penalty n b a x - penalty n b a y) := by
    unfold terminal
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_neg]
  refine (add_le_add_right (penalty_lipschitz n b κ a hlam hlamκ x y) _).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (abs_nonneg _)

private theorem pin_finite_ae (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (κ : ℝ) (hκ : 0 < κ)
    (n : ℕ) (hn : 2 ≤ n) (p b : ℝ) (hp : |p| ≤ μ.val (pt2 0 1) - 2 * κ)
    (hlam : 0 ≤ (Real.log n ^ 3)⁻¹) (hlamκ : (Real.log n ^ 3)⁻¹ ≤ κ) :
    ∀ᵐ ω ∂P, ∀ k a : ℤ, ((pinCost n p b k a ω).toReal : EReal) = pinCost n p b k a ω := by
  filter_upwards [ae_exists_famMin_eq_of_vertical_gap F hU.exp_moment hU.assumptionW.2 P hP μ hμ κ
    hκ]
    with ω hω k a
  obtain ⟨j, _, y, γ, _, _, he⟩ := hω n (by exact_mod_cast hn) {k} (Finset.singleton_nonempty _)
    (fun x => p * x) (terminal n p b a) (terminal_lipschitz n p b a _ κ hp hlam hlamκ)
  rw [← pin_fam_min, he, EReal.toReal_coe]

private theorem clip_real_pair (H x y : ℝ) :
    intLagCost H (x : EReal) (y : EReal) = clipK H x y := by
  unfold intLagCost clipK
  congr 1
  funext c
  have hm : Monotone (fun v : ℝ => (v : EReal)) := fun _ _ h => EReal.coe_le_coe_iff.mpr h
  rw [← EReal.coe_add, ← hm.map_min, intClipCost, ← hm.map_min, ← hm.map_max, EReal.toReal_coe]
  exact congrArg (max (-H)) (min_comm H _)

private theorem clip_ae_eq {P : Measure (Config 1)} {u v : Config 1 → EReal} (H : ℝ)
    (hu : ∀ᵐ ω ∂P, ((u ω).toReal : EReal) = u ω)
    (hv : ∀ᵐ ω ∂P, ((v ω).toReal : EReal) = v ω) :
    (fun ω => intLagCost H (u ω) (v ω)) =ᵐ[P]
      fun ω => clipK H (u ω).toReal (v ω).toReal := by
  filter_upwards [hu, hv] with ω huω hvω
  exact (congrArg₂ (intLagCost H) huω hvω).symm.trans (clip_real_pair H _ _)

private theorem pin_switch_mass_le (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (N : ℕ) (hn : 2 ≤ N) (p b H κ sep : ℝ) (i a : ℤ)
    (hκ : 0 < κ) (hp : |p| ≤ μ.val (pt2 0 1) - 4 * κ)
    (hsep : sep ≤ -(i : ℝ)) (hd : 0 < -(i : ℝ))
    (hH : H / 2 + 2 ≤ κ * -(i : ℝ))
    (hgeo : ∀ᵐ ω ∂P, ∀ y : ℤ, ∃ q : (latticeGraph 1).Walk (vtx 0 0) (vtx N y),
      IsStripWalk 0 N q ∧ q.IsPath ∧ (walkCost ω q : ℝ≥0∞) = stripTime 0 N ω (vtx 0 0) (vtx N y))
    (B : Set (Config 1))
    (hgood : ∀ ω ∉ B, (∃ y : ℤ,
        (stripTime 0 N ω (vtx 0 i) (vtx N y) : EReal) + ↑(p * i + terminal N p b a y) =
          pinCost N p b i a ω ∧
        (stripTime 0 N ω (vtx 0 0) (vtx N y) : EReal) + ↑(p * (0 : ℤ) + terminal N p b a y) ≤
          pinCost N p b 0 a ω + 1) ∧
      (μ.val (pt2 0 1) - 2 * κ) * -(i : ℝ) ≤
        (stripTime 0 N ω (vtx 0 i) (vtx 0 0)).toReal) :
    let C := pins N p b i a
    let E := smallPin N p b H i a ∩ smallPin N p b H 0 a
    (volume.prod P) {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
      ¬ PowSwitch N sep s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1} ≤ P B := by
  classical
  intro C E
  let T := {s : ℝ × Config 1 | s ∈ intNomeetLagWitness C E ∧
    ¬ PowSwitch N sep s.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F s.1}
  let D (ω : Config 1) :=
    (famMin C.N ω C.I₁ C.G₁ C.F).toReal - (famMin C.N ω C.I₂ C.G₂ C.F).toReal
  let A := {s : ℝ × Config 1 | s.2 ∈ toMeasurable P B ∧ D s.2 + 1 < s.1 ∧ s.1 < D s.2 + 2}
  have hD : Measurable D :=
    (measurable_int_nomeet_famMin _ _ _ _).ereal_toReal.sub
      (measurable_int_nomeet_famMin _ _ _ _).ereal_toReal
  have ⟨hmA, hA⟩ : MeasurableSet A ∧ (volume.prod P) A = P (toMeasurable P B) :=
    pow_gain_band_mass (measurableSet_toMeasurable P B) hD
  have hmE : MeasurableSet E :=
    (pin_cost_measurable N p b i a measurableSet_Icc).inter
      (pin_cost_measurable N p b 0 a measurableSet_Icc)
  have hmT : MeasurableSet T := (measurableSet_intNomeetLagWitness C hmE).inter
    (powSave_measurableSet_switch N sep C.I₁ C.I₂ C.G₁ C.G₂ C.F).compl
  have hsub : ∀ᵐ z ∂volume.prod P, z ∈ T → z ∈ A := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × Config 1 => z ∈ T → z ∈ A) ?_).mpr
    swap
    · rw [show {z | z ∈ T → z ∈ A} = Tᶜ ∪ A by
        ext z
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
        tauto]
      exact hmT.compl.union hmA
    filter_upwards [pow_gain_ae_no_ties P N i 0 p] with lag htie
    filter_upwards [htie, hgeo] with ω hω hroute hz
    obtain ⟨⟨he, hfin₁, hfin₂, hl, hu⟩, hns⟩ := hz
    by_cases hB : ω ∈ B
    · exact ⟨subset_toMeasurable P B hB, hl, hu⟩
    exfalso
    obtain ⟨hend, hv⟩ := hgood ω hB
    have hcost₁ : famMin N ω {i} (fun k => p * k) C.F = pinCost N p b i a ω :=
      pin_fam_min N p b i a ω
    have hcost₂ : famMin N ω {0} (fun k => p * k) C.F = pinCost N p b 0 a ω :=
      pin_fam_min N p b 0 a ω
    have hfinite1 : ((famMin N ω {i} (fun k => p * k) C.F).toReal : EReal) =
      famMin N ω {i} (fun k => p * k) C.F := hfin₁
    have hfinite2 : ((famMin N ω {0} (fun k => p * k) C.F).toReal : EReal) =
      famMin N ω {0} (fun k => p * k) C.F := hfin₂
    have hlo' := he.2.1
    have hhi' := he.1.2
    change ((-(H / 4) : ℝ) : EReal) ≤ pinCost N p b 0 a ω at hlo'
    rw [← neg_div] at hlo'
    change pinCost N p b i a ω ≤ ((H / 4 : ℝ) : EReal) at hhi'
    rw [← hcost₂, ← hfinite2, EReal.coe_le_coe_iff] at hlo'
    rw [← hcost₁, ← hfinite1, EReal.coe_le_coe_iff] at hhi'
    change (famMin N ω {i} (fun k => p * k) C.F).toReal -
      (famMin N ω {0} (fun k => p * k) C.F).toReal + 2 > lag at hu
    have hlag : lag ≤ H / 2 + 2 := by linarith only [hu, hlo', hhi']
    obtain ⟨y, hy₁, hy₂⟩ := hend
    rw [← hcost₁] at hy₁
    rw [← hcost₂] at hy₂
    apply hns
    exact pow_gain_switch_of_common_endpoint hn ω i 0 p (μ.val (pt2 0 1)) κ
      (H / 2 + 2) lag sep C.F hκ hp (by simpa only [Int.cast_zero, zero_sub] using hsep)
      (by simpa only [Int.cast_zero, zero_sub] using hd)
      (by simpa only [Int.cast_zero, zero_sub] using hH) hlag
      (by simpa only [Int.cast_zero, zero_sub, contactDist] using hv) ⟨_, hfinite1.symm⟩ ⟨_,
        hfinite2.symm⟩
      hroute ⟨y, hy₁, hy₂⟩ hω hl hu
  exact (measure_mono_ae hsub).trans_eq (hA.trans (measure_toMeasurable B))

private theorem pin_gain_inter_mass (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {A D : Set (Config 1)} (hD : MeasurableSet D)
    (hAprob : ENNReal.ofReal (0.95 : ℝ) ≤ P A)
    (hDprob : ENNReal.ofReal (0.95 : ℝ) ≤ P D) :
    (0.9 : ℝ) ≤ P.real (A ∩ D) := by
  have ha := ENNReal.toReal_mono (measure_ne_top P A) hAprob
  have hd := ENNReal.toReal_mono (measure_ne_top P D) hDprob
  rw [ENNReal.toReal_ofReal (by norm_num)] at ha hd
  have hu : P.real (A ∪ D) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (subset_univ (A ∪ D)) : P.real (A ∪ D) ≤ P.real univ)
  change (0.95 : ℝ) ≤ P.real A at ha
  change (0.95 : ℝ) ≤ P.real D at hd
  linarith only [ha, hd, hu, measureReal_union_add_inter (μ := P) (s := A) hD
    (measure_ne_top P A) (measure_ne_top P D)]

private theorem pin_gain_finite_pin {H : ℝ} {x : EReal}
    (hx : x ∈ Icc ((-(H / 4) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)) :
    (x.toReal : EReal) = x ∧ -H / 4 ≤ x.toReal ∧ x.toReal ≤ H / 4 := by
  have hb : x ≠ ⊥ := ne_of_gt ((EReal.coe_ne_bot _).bot_lt.trans_le hx.1)
  have ht : x ≠ ⊤ := ne_of_lt (hx.2.trans_lt (EReal.coe_ne_top _).lt_top)
  have he := EReal.coe_toReal ht hb
  refine ⟨he, EReal.coe_le_coe_iff.mp ?_, EReal.coe_le_coe_iff.mp ?_⟩
  · rw [he, neg_div]
    exact hx.1
  · rw [he]
    exact hx.2

private theorem pin_gain_measure_real_le {Ω : Type*} [MeasurableSpace Ω]
    {M : Measure Ω} {A : Set Ω} {e : ℝ} (he : 0 ≤ e)
    (h : M A ≤ ENNReal.ofReal e) : M.real A ≤ e := by
  simpa only [Measure.real, ENNReal.toReal_ofReal he] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Apply the lagwise copy inequalities to the two pinned minima. The old
competition's first offer is interior on the surviving unit-lag witness. -/
private theorem pin_gain_of_copy (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (N m : ℕ) (p b H p₀ δ : ℝ) (i a : ℤ)
    (hH : 8 ≤ H) (hp₀ : 0 ≤ p₀) (hδ : 0 ≤ δ)
    (hi : ENNReal.ofReal (0.95 : ℝ) ≤ P (smallPin N p b H i a))
    (hzero : ENNReal.ofReal (0.95 : ℝ) ≤ P (smallPin N p b H 0 a))
    (L : ℝ × Config 1 → ℝ≥0∞) (hL : Measurable L)
    (hbudget : (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ)
    (B : Set (ℝ × Config 1)) (hB : MeasurableSet B)
    (hBmass : (volume.prod P) B ≤ ENNReal.ofReal (1 / 10))
    (hSwitch :
      let C := pins N p b i a
      let E := smallPin N p b H i a ∩ smallPin N p b H 0 a
      (volume.prod P) {z : ℝ × Config 1 | z ∈ intNomeetLagWitness C E ∧
        ¬ PowSwitch N (4 * m : ℝ) z.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F z.1} ≤ ENNReal.ofReal (1 / 10))
    (hCopy :
      let C := pins N p b i a
      ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
          (∀ᵐ ω ∂P, (∀ ξ : Config 1,
            powShiftedTwoMin N m (powFill (copy ω) ω ξ) C.I₁ C.I₂ C.G₁ C.G₂ C.F lag ≤
              C.U ω lag + (L (lag, ω) : EReal)) ∧
            ((lag, ω) ∉ B → PowSwitch N (4 * m : ℝ) ω C.I₁ C.I₂ C.G₁ C.G₂ C.F lag →
              ENNReal.ofReal p₀ ≤ P {ξ |
                powShiftedTwoMin N m (powFill (copy ω) ω ξ) C.I₁ C.I₂ C.G₁ C.G₂ C.F lag + 2 ≤
                  C.U ω lag + (L (lag, ω) : EReal)}))) :
    (∫ ω, intLagCost H (pinCost N p b (i - (m : ℤ)) (a - (m : ℤ)) ω)
        (pinCost N p b 0 a ω) ∂P) + (p₀ - δ) ≤
      ∫ ω, intLagCost H (pinCost N p b i a ω) (pinCost N p b 0 a ω) ∂P := by
  let C := pins N p b i a
  let A := smallPin N p b H i a
  let D := smallPin N p b H 0 a
  let E := A ∩ D
  let W := intNomeetLagWitness C E
  let T : Set (ℝ × Config 1) := {z | PowSwitch N (4 * m : ℝ) z.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F z.1}
  let S := (W ∩ T) \ B
  let M := (volume : Measure ℝ).prod P
  let J := volume.restrict (Ioc (-H) H)
  let u := pinCost N p b i a
  let v := pinCost N p b 0 a
  let x := pinCost N p b (i - (m : ℤ)) (a - (m : ℤ))
  have hfirst (ω : Config 1) : famMin C.N ω C.I₁ C.G₁ C.F = u ω :=
    pin_fam_min N p b i a ω
  have hsecond (ω : Config 1) : famMin C.N ω C.I₂ C.G₂ C.F = v ω :=
    pin_fam_min N p b 0 a ω
  have hOld (ω : Config 1) (lag : ℝ) :
      C.U ω lag = min (u ω) (v ω + (lag : EReal)) :=
    pin_old_min N p b i a ω lag
  have hNew (ω : Config 1) (lag : ℝ) :
      powShiftedTwoMin N m ω C.I₁ C.I₂ C.G₁ C.G₂ C.F lag = min (x ω) (v ω + (lag : EReal)) :=
    pin_new_min N m p b i a ω lag
  have hmA : MeasurableSet A := pin_cost_measurable N p b i a measurableSet_Icc
  have hmD : MeasurableSet D := pin_cost_measurable N p b 0 a measurableSet_Icc
  have hfinite (ω : Config 1) (hω : ω ∈ E) :
      ((u ω).toReal : EReal) = u ω ∧ -H / 4 ≤ (u ω).toReal ∧ (u ω).toReal ≤ H / 4 ∧
      ((v ω).toReal : EReal) = v ω ∧ -H / 4 ≤ (v ω).toReal ∧ (v ω).toReal ≤ H / 4 := by
    obtain ⟨hu₁, hu₂, hu₃⟩ := pin_gain_finite_pin hω.1
    obtain ⟨hv₁, hv₂, hv₃⟩ := pin_gain_finite_pin hω.2
    exact ⟨hu₁, hu₂, hu₃, hv₁, hv₂, hv₃⟩
  obtain ⟨hmW, hW⟩ := int_nomeet_lagWitness_measure P C E (hmA.inter hmD) (by
    intro ω hω
    dsimp only
    rw [hfirst, hsecond]
    exact ⟨(hfinite ω hω).1, (hfinite ω hω).2.2.2.1⟩)
  have hWfacts {c : ℝ} {ω : Config 1} (hw : (c, ω) ∈ W) :
      c ∈ Ioc (-H) H ∧
      ∃ b : ℝ, -H + 2 ≤ b ∧ b ≤ H ∧ min (u ω) (v ω + (c : EReal)) = (b : EReal) := by
    have hw' : ω ∈ E ∧ ((u ω).toReal : EReal) = u ω ∧ ((v ω).toReal : EReal) = v ω ∧
        c ∈ Ioo ((u ω).toReal - (v ω).toReal + 1) ((u ω).toReal - (v ω).toReal + 2) := by
      simpa only [W, intNomeetLagWitness, mem_ofPred_eq, hfirst, hsecond] using hw
    obtain ⟨hu₁, hu₂, hu₃, hv₁, hv₂, hv₃⟩ := hfinite ω hw'.1
    have hlag := hw'.2.2.2
    refine ⟨⟨by linarith only [hu₂, hv₃, hlag.1, hH],
        by linarith only [hu₃, hv₂, hlag.2, hH]⟩,
      (u ω).toReal, by linarith only [hu₂, hH], by linarith only [hu₃, hH], ?_⟩
    have hle : u ω ≤ v ω + (c : EReal) := by
      rw [← hu₁, ← hv₁, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith only [hlag.1]
    exact (min_eq_left hle).trans hu₁.symm
  have hmT : MeasurableSet T := powSave_measurableSet_switch N (4 * m : ℝ) C.I₁ C.I₂ C.G₁ C.G₂ C.F
  have hmS : MeasurableSet S := (hmW.inter hmT).diff hB
  have hSsubset : S ⊆ Ioc (-H) H ×ˢ (univ : Set (Config 1)) :=
    fun z hz => ⟨(hWfacts hz.1.1).1, mem_univ z.2⟩
  have hSn : (J.prod P).real S = M.real S := by
    unfold J M Measure.real
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hmS,
      inter_eq_left.mpr hSsubset]
  have hWfin : M W ≠ ⊤ := by rw [hW]; exact measure_ne_top P E
  have hBfin : M B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBmass
  have hTbad : M (W \ T) ≤ ENNReal.ofReal (1 / 10) := hSwitch
  have hm₁ := measureReal_inter_add_sdiff (μ := M) (s := W) hmT hWfin
  have hWTfin : M (W ∩ T) ≠ ⊤ :=
    ne_top_of_le_ne_top hWfin (measure_mono inter_subset_left)
  have hm₂ := measureReal_inter_add_sdiff (μ := M) (s := W ∩ T) hB hWTfin
  have hBW : M.real ((W ∩ T) ∩ B) ≤ M.real B := measureReal_mono inter_subset_right hBfin
  have hWreal : (0.9 : ℝ) ≤ M.real W := by
    unfold Measure.real
    rw [hW]
    exact pin_gain_inter_mass P hmD hi hzero
  have hmass : 1 / 2 ≤ (J.prod P).real S := by
    rw [hSn]
    change 1 / 2 ≤ M.real ((W ∩ T) \ B)
    linarith only [hm₁, hm₂, hBW, hWreal,
      pin_gain_measure_real_le (by norm_num) hBmass, pin_gain_measure_real_le (by norm_num) hTbad]
  refine int_pin_gain_clip_comparison P (by linarith only [hH]) hp₀ hδ x u v
    (pin_cost_measurable N p b _ _) (pin_cost_measurable N p b _ _)
    (pin_cost_measurable N p b _ _) L hL hbudget S hmS hmass
    (fun _ _ hz => (hWfacts hz.1.1).2) ?_
  filter_upwards [hCopy] with lag hl
  obtain ⟨copy, hm, he, hc⟩ := hl
  refine ⟨fun z => powFill (copy z.1) z.1 z.2, ⟨hm, he⟩, ?_⟩
  filter_upwards [hc] with ω hw
  refine ⟨fun ξ => ?_, fun hs => ?_⟩
  · dsimp only
    rw [← hNew, ← hOld]
    exact hw.1 ξ
  · simp_rw [← hNew, ← hOld]
    exact hw.2 hs.2 hs.1.2

private theorem pin_clip_eventually_scales (movementParameter : Option ℕ)
    {c₀ η : ℝ} (hc₀ : 0 < c₀) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 16 * (planarMovement movementParameter n : ℝ) ≤ (n : ℝ) ^ c₀ ∧
      0 ≤ (Real.log n ^ 3)⁻¹ ∧ (Real.log n ^ 3)⁻¹ ≤ η := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop (atTop : Filter ℝ) :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmove : ∀ᶠ n : ℕ in atTop, (planarMovement movementParameter n : ℝ) ≤ 2 * Real.log n := by
    cases movementParameter with
    | none =>
      filter_upwards [firstMove_asymptotics.2, (Real.tendsto_log_atTop.comp
      hlog).eventually_ge_atTop 1,
        hlog.eventually_ge_atTop 0] with n hm hll hl
      exact hm.1.trans (div_le_self (by positivity) (one_le_pow₀ hll))
    | some m =>
      filter_upwards [hlog.eventually_ge_atTop (m : ℝ)] with n hm
      change (m : ℝ) ≤ 2 * Real.log n
      linarith only [hm, Nat.cast_nonneg (α := ℝ) m]
  have hsmall := ((isLittleO_log_rpow_atTop hc₀).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show 0 < (1 / 32 : ℝ) by norm_num)
  have hlam : Tendsto (fun n : ℕ => (Real.log n ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp hlog)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hmove, hsmall, hlog.eventually_ge_atTop 1,
    hlam.eventually_lt_const hη] with n hn hm hs hl hln
  change ‖Real.log n‖ ≤ (1 / 32 : ℝ) * ‖(n : ℝ) ^ c₀‖ at hs
  rw [Real.norm_of_nonneg (zero_le_one.trans hl), Real.norm_of_nonneg (by positivity)] at hs
  exact ⟨hn, by linarith only [hs, hm], by positivity, hln.le⟩

private theorem pin_clip_eventually_width {c₀ D κ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, max (4 * D) (32 / κ) ≤ (n : ℝ) ^ c₀ :=
  ((tendsto_rpow_atTop hc₀).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _

/-- The statement assumed as `h_common_endpoint_of_useful` in
`pin_clip_gain_of_contactBound_of_inputs`. -/
private abbrev CommonEndpointOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (c₀ C₀ κ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ),
          ∀ θ : ℝ, 0 < θ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
            ∀ (l : ℝ) (a₀ : ℤ) (p b₀ : ℝ),
              (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
              |p| ≤ μ.val (pt2 0 1) - 2 * κ →
              (∀ y : ℝ, |y - a₀| ≤ 3 * l →
                |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
              ∀ i j a : ℤ, -l ≤ i → i < j → j ≤ l → |(a : ℝ) - a₀| ≤ l →
                let price : ℤ → ℤ → ℝ := fun k y =>
                  -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
                P {ω | ¬ ∃ y : ℤ,
                    (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                      pinCost n p b₀ i a ω ∧
                    (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(price j y) ≤
                      pinCost n p b₀ j a ω + 1} ≤ ENNReal.ofReal θ ∧
                P {ω | ∃ y : ℤ, (⌈Real.log n ^ 16⌉₊ : ℝ) < |(y : ℝ) - a| ∧
                    (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                      pinCost n p b₀ i a ω} ≤ ENNReal.ofReal θ

/-- The statement assumed as `h_move_save_growing_of_contactBound` in
`pin_clip_gain_of_contactBound_of_inputs`. -/
private abbrev MoveSaveGrowingOfContactBoundInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (κ C₀ : ℝ) (_hκ : 0 < κ) (_hC₀ : 0 < C₀),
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
                          (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)})))

/-- The statement assumed as `h_move_save_constant_of_contactBound` in
`pin_clip_gain_of_contactBound_of_inputs`. -/
private abbrev MoveSaveConstantOfContactBoundInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (κ : ℝ) (_hκ : 0 < κ),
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
                          (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)})))

/-- The proof of `pin_clip_gain_of_contactBound_of_inputs`, stated with names for its long
hypotheses. -/
private theorem pin_clip_gain_of_contactBound_of_inputs_core
    (h_common_endpoint_of_useful : CommonEndpointOfUsefulInput)
    (h_move_save_growing_of_contactBound : MoveSaveGrowingOfContactBoundInput)
    (h_move_save_constant_of_contactBound : MoveSaveConstantOfContactBoundInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (c₀ C₀ κ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    ∃ b : ℝ, 0 < b ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let m := planarMovement movementParameter n
      ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
        (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
        |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        (∀ y : ℝ, |y - a₀| ≤ 3 * l →
          |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
        H₀ ≤ H → H ≤ ε * l →
        (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
          (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
            Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
        ∀ i a : ℤ, -l / 2 ≤ i → i ≤ -l / 4 → |(a : ℝ) - a₀| ≤ l →
          Integrable (fun ω => clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
            (pinCost n p b₀ 0 a ω).toReal) P ∧
          Integrable (fun ω => clipK H (pinCost n p b₀ i a ω).toReal
            (pinCost n p b₀ 0 a ω).toReal) P ∧
          (∫ ω, clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
              (pinCost n p b₀ 0 a ω).toReal ∂P) ≤
            (∫ ω, clipK H (pinCost n p b₀ i a ω).toReal (pinCost n p b₀ 0 a ω).toReal ∂P) - b := by
  classical
  obtain ⟨ηg, hηg, hg⟩ := h_move_save_growing_of_contactBound F hU P hP μ hμ κ C₀ hκ hC₀
  obtain ⟨ηs, hηs, hs⟩ := h_move_save_constant_of_contactBound F hU P hP μ hμ κ hκ
  obtain ⟨pg, hpg, hg⟩ := hg (1 / 10) (by norm_num)
  obtain ⟨ps, hps, hs⟩ := hs (1 / 10) (by norm_num)
  let gain := min pg ps / 2
  have hgain : 0 < gain := div_pos (lt_min hpg hps) (by norm_num)
  have hbudget_gain : ∀ {p₀ : ℝ}, min pg ps ≤ p₀ → gain ≤ p₀ - gain := by
    intro p₀ h
    change min pg ps / 2 ≤ p₀ - min pg ps / 2
    linarith only [h]
  obtain ⟨m₀, hm₀, hs⟩ := hs gain hgain
  obtain ⟨nEnd, _, hEnd⟩ := h_common_endpoint_of_useful F hU P hP μ hμ c₀ C₀ κ hc₀ hC₀ hκ
    (1 / 20) (by norm_num)
  -- Half the tilt margin is reserved for the vertical chord and lag estimates.
  obtain ⟨D, _, hVert⟩ := int_pin_vertical_failure_bound F hU.assumptionW P hP μ hμ
    (κ := κ / 2) (ε := 1 / 20) (by positivity) (by norm_num)
  let η := min κ (min ηg ηs)
  have hη : 0 < η := lt_min hκ (lt_min hηg hηs)
  refine ⟨gain, hgain, m₀, hm₀, ?_⟩
  intro exponent movementParameter hconstant hcontact
  have hsave : ∃ p₀ : ℝ, 0 < p₀ ∧ min pg ps ≤ p₀ ∧ ∃ nSave : ℕ, ∀ n : ℕ, nSave ≤ n →
      let m := planarMovement movementParameter n
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (p : ℝ) (ψ : ℤ → ℝ),
      (∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ C₀ * n) →
      |p| ≤ μ.val (pt2 0 1) - 2 * κ →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∃ L : ℝ × Config 1 → ℝ≥0∞, Measurable L ∧
        (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal gain ∧
      ∃ B : Set (ℝ × Config 1), MeasurableSet B ∧
        (volume.prod P) B ≤ ENNReal.ofReal (1 / 10) ∧
      (∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
          (∀ᵐ ω ∂P, (∀ ξ : Config 1,
            powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag ≤
              (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)) ∧
            ((lag, ω) ∉ B → PowSwitch n (4 * m : ℝ) ω I₁ I₂ g₁ g₂ f lag →
              ENNReal.ofReal p₀ ≤ P {ξ |
                powShiftedTwoMin n m (powFill (copy ω) ω ξ) I₁ I₂ g₁ g₂ f lag + 2 ≤
                  (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))) := by
    cases movementParameter with
    | none =>
      obtain ⟨nSave, _, hnSave⟩ := hg gain hgain exponent hconstant hcontact
      refine ⟨pg, hpg, min_le_left _ _, nSave, fun n hn I₁ I₂ g₁ g₂ p ψ hstart hp hψ hord => ?_⟩
      obtain ⟨L, hL, hbudget, B, hB, hmass, hc⟩ :=
        hnSave n hn I₁ I₂ g₁ g₂ p ψ hstart hp
          (fun x y => (hψ x y).trans
            (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (abs_nonneg
            _))) hord
      refine ⟨L, hL, hbudget, B, hB, hmass, ?_⟩
      filter_upwards [hc] with lag hl
      obtain ⟨copy, _, hm, hmap, hpoint⟩ := hl
      exact ⟨copy, hm, hmap, hpoint⟩
    | some m =>
      change exponent = 200 ∧ m₀ ≤ m at hconstant
      obtain ⟨rfl, hm⟩ := hconstant
      obtain ⟨nSave, _, hnSave⟩ := hs m hm hcontact
      refine ⟨ps, hps, min_le_right _ _, nSave, fun n hn I₁ I₂ g₁ g₂ p ψ _ hp hψ hord => ?_⟩
      obtain ⟨L, hL, hbudget, B, hB, hmass, hc⟩ :=
        hnSave n hn I₁ I₂ g₁ g₂ p ψ hp
          (fun x y => (hψ x y).trans
            (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (abs_nonneg
            _))) hord
      refine ⟨L, hL, hbudget, B, hB, hmass, ?_⟩
      filter_upwards [hc] with lag hl
      obtain ⟨copy, _, hm, hmap, hpoint⟩ := hl
      exact ⟨copy, hm, hmap, hpoint⟩
  obtain ⟨p₀, hp₀, hp₀min, nSave, hsave⟩ := hsave
  refine ⟨8, κ / 8, by norm_num, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop nEnd, eventually_ge_atTop nSave,
    pin_clip_eventually_scales movementParameter hc₀ hη,
    pin_clip_eventually_width (D := D) (κ := κ) hc₀] with
    n hnEnd hnSave ⟨hn, hm, hlam, hlamη⟩ hwidth
  dsimp only
  intro l a₀ p b₀ H hl hlC ha₀ hp hder hH hHl hsmall i a hi₁ hi₂ ha
  have hnInt : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hD : 4 * D ≤ l := ((le_max_left _ _).trans hwidth).trans hl
  have hlκ : 32 / κ ≤ l := ((le_max_right _ _).trans hwidth).trans hl
  have hlPos : 0 < l := (Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ)) _).trans_le hl
  have hiNeg : (i : ℝ) < 0 := by linarith only [hi₂, hlPos]
  have hiNegInt : i < 0 := by exact_mod_cast hiNeg
  have hiAbs : |(i : ℝ)| ≤ l := by rw [abs_of_neg hiNeg]; linarith only [hi₁, hlPos]
  have hsep : (4 * planarMovement movementParameter n : ℝ) ≤ -(i : ℝ) := by
    linarith only [hm, hl, hi₂]
  have hlag : H / 2 + 2 ≤ κ / 2 * -(i : ℝ) := by
    have hc := (div_le_iff₀ hκ).mp hlκ
    have hi := mul_le_mul_of_nonneg_left (show l / 4 ≤ -(i : ℝ) by linarith only [hi₂])
      (show 0 ≤ κ / 2 by positivity)
    linarith only [hc, hi, hHl]
  have hgeo : ∀ᵐ ω ∂P, ∀ y : ℤ, ∃ q : (latticeGraph 1).Walk (vtx 0 0) (vtx n y),
      IsStripWalk 0 n q ∧ q.IsPath ∧ (walkCost ω q : ℝ≥0∞) = stripTime 0 n ω (vtx 0 0) (vtx n y) :=
      by
    filter_upwards [ae_exists_isStripWalk_isPath_walkCost_eq_stripTime F hU.assumptionW.2 P hP]
      with ω hω y
    exact hω 0 n (by simpa only [zero_add] using hnInt) _ _
      ⟨le_rfl, Int.natCast_nonneg _⟩ ⟨Int.natCast_nonneg _, le_rfl⟩
  have hend := (hEnd n hnEnd l a₀ p b₀ hl hlC ha₀ hp hder i 0 a
    (by linarith only [hi₁, hlPos]) hiNegInt (by simpa using hlPos.le) ha).1
  let price : ℤ → ℤ → ℝ := fun k y =>
    -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
  let B₁ := {ω | ¬ ∃ y : ℤ,
    (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) = pinCost n p b₀ i a ω ∧
    (stripTime 0 n ω (vtx 0 0) (vtx n y) : EReal) + ↑(price 0 y) ≤ pinCost n p b₀ 0 a ω + 1}
  let B₂ := {ω | (stripTime 0 n ω (vtx 0 i) (vtx 0 0)).toReal <
    (μ.val (pt2 0 1) - 2 * (κ / 2)) * -(i : ℝ)}
  have hswitch := pin_switch_mass_le P μ n hn p b₀ H (κ / 2)
    (4 * planarMovement movementParameter n) i a (by positivity) (by linarith only [hp])
    hsep (neg_pos.mpr hiNeg) hlag hgeo (B₁ ∪ B₂)
    (by
      intro ω hω
      have he := not_not.mp (fun h => hω (Or.inl (show ω ∈ B₁ from h)))
      exact ⟨by simpa only [pin_route_price] using he,
        le_of_not_gt (fun h => hω (Or.inr (show ω ∈ B₂ from h)))⟩)
  have hbad : (volume.prod P) {z : ℝ × Config 1 |
      z ∈ intNomeetLagWitness (pins n p b₀ i a) (smallPin n p b₀ H i a ∩ smallPin n p b₀ H 0 a) ∧
      ¬ PowSwitch n (4 * planarMovement movementParameter n : ℝ) z.2 {i} {0} (fun k => p * k)
        (fun k => p * k) (terminal n p b₀ a) z.1} ≤ ENNReal.ofReal (1 / 10) := by
    refine hswitch.trans ((measure_union_le _ _).trans ?_)
    exact (add_le_add (show P B₁ ≤ _ from hend)
      (hVert n hn i (by linarith only [hD, hi₂]))).trans_eq (by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
  have hord : PowOrderedOffers μ κ {i} {0} (fun k => p * k) (fun k => p * k)
      (terminal n p b₀ a) :=
    ⟨terminal_lipschitz n p b₀ a _ κ hp hlam (hlamη.trans (min_le_left _ _)),
      Or.inl ⟨i, 0, hiNegInt, rfl, rfl⟩⟩
  have hstart : ∀ k ∈ ({i} : Finset ℤ) ∪ {0}, |(k : ℝ)| ≤ C₀ * n := by
    intro k hk
    simp only [Finset.mem_union, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hiAbs.trans hlC
    · simpa only [Int.cast_zero, abs_zero] using hlPos.le.trans hlC
  obtain ⟨L, hL, hbudget, B, hB, hBmass, hcopy⟩ :=
    hsave n hnSave {i} {0} (fun k => p * k) (fun k => p * k) p (penalty n b₀ a)
      hstart hp (penalty_lipschitz n b₀ η a hlam hlamη) hord
  have hprob : ENNReal.ofReal (0.95 : ℝ) = (19 / 20 : ℝ≥0∞) := by
    rw [show (0.95 : ℝ) = 19 / 20 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 20)]
    norm_num
  have hcomp := pin_gain_of_copy P n (planarMovement movementParameter n) p b₀ H p₀ gain i a hH
    hp₀.le hgain.le (hprob.symm ▸ hsmall i a hiAbs ha)
    (hprob.symm ▸ hsmall 0 a (by simpa only [Int.cast_zero, abs_zero] using hlPos.le) ha)
    L hL hbudget B hB hBmass hbad hcopy
  have hfin := pin_finite_ae F hU P hP μ hμ κ hκ n hn p b₀ hp hlam (hlamη.trans (min_le_left _ _))
  have hH₀ : 0 ≤ H := (by norm_num : (0 : ℝ) ≤ 8).trans hH
  let u := pinCost n p b₀ i a
  let v := pinCost n p b₀ 0 a
  let x := pinCost n p b₀ (i - planarMovement movementParameter n)
    (a - planarMovement movementParameter n)
  have hu := clip_ae_eq H (hfin.mono (fun _ hw => hw i a)) (hfin.mono (fun _ hw => hw 0 a))
  have hx := clip_ae_eq H (hfin.mono (fun _ hw => hw (i - planarMovement movementParameter n)
    (a - planarMovement movementParameter n))) (hfin.mono (fun _ hw => hw 0 a))
  have hiu : Integrable (fun ω => intLagCost H (u ω) (v ω)) P :=
    int_integrable_lagCost_comp hH₀ (pin_cost_measurable n p b₀ _ _) (pin_cost_measurable n p b₀ _
    _)
  have hix : Integrable (fun ω => intLagCost H (x ω) (v ω)) P :=
    int_integrable_lagCost_comp hH₀ (pin_cost_measurable n p b₀ _ _) (pin_cost_measurable n p b₀ _
    _)
  change (∫ ω, intLagCost H (x ω) (v ω) ∂P) + (p₀ - gain) ≤
    ∫ ω, intLagCost H (u ω) (v ω) ∂P at hcomp
  rw [integral_congr_ae hx, integral_congr_ae hu] at hcomp
  exact ⟨hix.congr hx, hiu.congr hu, by linarith only [hcomp, hbudget_gain hp₀min]⟩

/-- Clipped pin gain (pl:1597–1614), conditional on the common endpoint and both copy estimates. -/
theorem pin_clip_gain_of_contactBound_of_inputs
    (h_common_endpoint_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (c₀ C₀ κ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ),
          ∀ θ : ℝ, 0 < θ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
            ∀ (l : ℝ) (a₀ : ℤ) (p b₀ : ℝ),
              (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
              |p| ≤ μ.val (pt2 0 1) - 2 * κ →
              (∀ y : ℝ, |y - a₀| ≤ 3 * l →
                |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
              ∀ i j a : ℤ, -l ≤ i → i < j → j ≤ l → |(a : ℝ) - a₀| ≤ l →
                let price : ℤ → ℤ → ℝ := fun k y =>
                  -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a| - b₀
                P {ω | ¬ ∃ y : ℤ,
                    (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                      pinCost n p b₀ i a ω ∧
                    (stripTime 0 n ω (vtx 0 j) (vtx n y) : EReal) + ↑(price j y) ≤
                      pinCost n p b₀ j a ω + 1} ≤ ENNReal.ofReal θ ∧
                P {ω | ∃ y : ℤ, (⌈Real.log n ^ 16⌉₊ : ℝ) < |(y : ℝ) - a| ∧
                    (stripTime 0 n ω (vtx 0 i) (vtx n y) : EReal) + ↑(price i y) =
                      pinCost n p b₀ i a ω} ≤ ENNReal.ofReal θ)
    (h_move_save_growing_of_contactBound :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (κ C₀ : ℝ) (_hκ : 0 < κ) (_hC₀ : 0 < C₀),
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
                          (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))))
    (h_move_save_constant_of_contactBound :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (κ : ℝ) (_hκ : 0 < κ),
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
                          (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + (L (lag, ω) : EReal)}))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    ∃ b : ℝ, 0 < b ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let m := planarMovement movementParameter n
      ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
        (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
        |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        (∀ y : ℝ, |y - a₀| ≤ 3 * l →
          |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
        H₀ ≤ H → H ≤ ε * l →
        (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
          (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
            Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
        ∀ i a : ℤ, -l / 2 ≤ i → i ≤ -l / 4 → |(a : ℝ) - a₀| ≤ l →
          Integrable (fun ω => clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
            (pinCost n p b₀ 0 a ω).toReal) P ∧
          Integrable (fun ω => clipK H (pinCost n p b₀ i a ω).toReal
            (pinCost n p b₀ 0 a ω).toReal) P ∧
          (∫ ω, clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
              (pinCost n p b₀ 0 a ω).toReal ∂P) ≤
            (∫ ω, clipK H (pinCost n p b₀ i a ω).toReal (pinCost n p b₀ 0 a ω).toReal ∂P) - b :=
  pin_clip_gain_of_contactBound_of_inputs_core h_common_endpoint_of_useful
    h_move_save_growing_of_contactBound h_move_save_constant_of_contactBound F hU P hP μ hμ c₀ C₀
    κ hc₀ hC₀ hκ

end FPPCurvature
