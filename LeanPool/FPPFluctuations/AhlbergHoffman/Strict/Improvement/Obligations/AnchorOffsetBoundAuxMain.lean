/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorOffsetBoundAux

/-! # Assembly of the uniform anchor offset estimate -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.AnchorOffsetBoundAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The signed excess of the reference trip through the selected crossing, or zero. -/
noncomputable def referenceTrip (π : RoadPair P g n) (x : World π.U Unit) : ℝ :=
  Option.elim (crossingVertex π (referenceCopy false) (referenceCopy true) 0 x) 0 fun k =>
    signedExcess f.h n x.1 (copyWalk π (referenceCopy false) x)
      (copyCut π (referenceCopy false) x 0) (k.1 : ℝ) +
    signedExcess f.h n x.1 (copyWalk π (referenceCopy true) x)
      (k.2 : ℝ) (copyCut π (referenceCopy true) x 0)

theorem absorb_bound {E D β r : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hβ : 0 ≤ β) (hr : 0 ≤ r) :
    E * β + 4 * (β - 1) + 6 * (D * r) ≤ (E + 4 + 6 * D) * (β + r) := by
  have h1 := mul_nonneg (show 0 ≤ E + 4 by linarith only [hE]) hr
  have h2 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) hD) hβ
  nlinarith only [h1, h2]

section Inputs

variable (P : Measure Config) [IsProbabilityMeasure P]
  (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
  (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (f : FlatFace μ)

include F hPF p hp hMoment hAtom hμ

/-- Integrate the raw trip estimate and the network comparison. -/
theorem offset_estimate {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n)
    (hg : NearFaceEndpoints 1 g) (B M E : ℝ)
    (hB : B = 3 * (‖f.a‖ + ‖f.b‖ + 2)) (hE : 0 ≤ E)
    (hKint : Integrable (fun x : World π.U Unit => (boxDeficit μ n B x.1).toReal) (worldLaw P π.U
      Unit))
    (hKM : (∫ x : World π.U Unit, (boxDeficit μ n B x.1).toReal ∂(worldLaw P π.U Unit)) ≤ M)
    (hKfin : ∀ᵐ x ∂(worldLaw P π.U Unit), boxDeficit μ n B x.1 ≠ ∞)
    (hcross : ∀ᵐ x ∂(worldLaw P π.U Unit), ∃ kA kB : ℤ,
      crossingVertex π (referenceCopy false) (referenceCopy true) 0 x = some (kA, kB) ∧
      |(copyWalk π (referenceCopy false) x).val.2 kA| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π (referenceCopy true) x).val.2 kB| ≤ 6 * ((g.s : ℝ) / 1000))
    (herror : ∫⁻ x, ENNReal.ofReal |referenceTrip π x -
      (cutPotential π true 0 x - cutPotential π false 0 x)| ∂(worldLaw P π.U Unit) ≤ ENNReal.ofReal
        E) :
    |anchorOffset π true| ≤ E + 4 * (π.value - 1) + 6 * M := by
  let ν := worldLaw P π.U Unit
  let W : World π.U Unit → ℝ := fun x => cutPotential π true 0 x - cutPotential π false 0 x
  let R : World π.U Unit → ℝ := fun x => majorant π B false x + majorant π B true x
  have ha := anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π (referenceCopy false) 0
  have hb := anchorMeans P F hPF p hp hMoment hAtom μ hμ f g n π (referenceCopy true) 0
  have hai : Integrable (cutPotential π false 0) ν := ha.1
  have hbi : Integrable (cutPotential π true 0) ν := hb.1
  have hae : (∫ x, cutPotential π false 0 x ∂ν) = anchorMean π false := ha.2
  have hbe : (∫ x, cutPotential π true 0 x ∂ν) = anchorMean π true := hb.2
  have hWi : Integrable W ν := hbi.sub' hai
  have hmean : (∫ x, W x ∂ν) = anchorOffset π true := by
    change (∫ x, cutPotential π true 0 x - cutPotential π false 0 x ∂ν) = _
    rw [integral_sub hbi hai, hbe, hae]
    rfl
  have hA := majorant_mean P F hPF p hp hMoment hAtom μ hμ f π B M hKint hKM false
  have hB' := majorant_mean P F hPF p hp hMoment hAtom μ hμ f π B M hKint hKM true
  have hRi : Integrable R ν := hA.1.fun_add hB'.1
  have hRM : (∫ x, R x ∂ν) ≤ 4 * (π.value - 1) + 6 * M := by
    rw [integral_add hA.1 hB'.1]
    linarith only [hA.2, hB'.2]
  have hpath : ∀ᵐ x ∂ν, 0 ≤ R x ∧ |W x| ≤ |referenceTrip π x - W x| + R x := by
    have htA := copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (referenceCopy false)
    have htB := copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (referenceCopy true)
    filter_upwards [hcross, hKfin, htA, htB] with x hx hk hta htb
    obtain ⟨kA, kB, hcv, hkA, hkB⟩ := hx
    have hs : (g.s : ℝ) < 1 / 4 := by
      have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
      norm_num at h ⊢
      exact h
    have hlevel {t : ℝ} (ht : |t| ≤ 6 * ((g.s : ℝ) / 1000)) : -1 < t ∧ t < 1 := by
      have hab := abs_le.mp ht
      constructor <;> linarith only [hab.1, hab.2, hs]
    have hboxA := reference_box π false hg x hta
    have hboxB := reference_box π true hg x htb
    have hboxA' : ∀ u : ℝ, -1 ≤ (copyWalk π (referenceCopy false) x).val.2 u →
        (copyWalk π (referenceCopy false) x).val.2 u ≤ 1 → ∀ i : Fin 2,
        |walkPoint (copyWalk π (referenceCopy false) x) u i - (0 : Plane) i| ≤ B * (n : ℝ) := by
      simpa only [hB] using hboxA
    have hboxB' : ∀ u : ℝ, -1 ≤ (copyWalk π (referenceCopy true) x).val.2 u →
        (copyWalk π (referenceCopy true) x).val.2 u ≤ 1 → ∀ i : Fin 2,
        |walkPoint (copyWalk π (referenceCopy true) x) u i - (0 : Plane) i| ≤ B * (n : ℝ) := by
      simpa only [hB] using hboxB
    have hcutA : (copyWalk π (referenceCopy false) x).val.2 (copyCut π (referenceCopy false) x 0) =
      0 :=
      Roads.clock_cutParameter _ _
    have hcutB : (copyWalk π (referenceCopy true) x).val.2 (copyCut π (referenceCopy true) x 0) =
        0 :=
      Roads.clock_cutParameter _ _
    have hzeroA : -1 < (copyWalk π (referenceCopy false) x).val.2 (copyCut π (referenceCopy false) x
      0) ∧
        (copyWalk π (referenceCopy false) x).val.2 (copyCut π (referenceCopy false) x 0) < 1 :=
          by rw [hcutA]; norm_num
    have hzeroB : -1 < (copyWalk π (referenceCopy true) x).val.2 (copyCut π
        (referenceCopy true) x 0)
      ∧
        (copyWalk π (referenceCopy true) x).val.2 (copyCut π (referenceCopy true) x 0) < 1 :=
          by rw [hcutB]; norm_num
    have hlA := leg_majorant π B false x hk hboxA' _ (kA : ℝ) hzeroA (hlevel hkA)
    have hlB := leg_majorant π B true x hk hboxB' (kB : ℝ) _ (hlevel hkB) hzeroB
    have hRpos : 0 ≤ R x := add_nonneg ((abs_nonneg _).trans hlA) ((abs_nonneg _).trans hlB)
    have ht : |referenceTrip π x| ≤ R x := by
      unfold referenceTrip
      rw [hcv]
      exact (abs_add_le _ _).trans (add_le_add hlA hlB)
    have hw := abs_add_le (W x - referenceTrip π x) (referenceTrip π x)
    rw [sub_add_cancel, abs_sub_comm (W x)] at hw
    exact ⟨hRpos, hw.trans (add_le_add le_rfl ht)⟩
  have hnn : 0 ≤ᵐ[ν] R := hpath.mono fun _ hx => hx.1
  have hL : ENNReal.ofReal (∫ x, |W x| ∂ν) ≤
      ENNReal.ofReal E + ENNReal.ofReal (∫ x, R x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hWi.abs (Eventually.of_forall fun x => abs_nonneg (W
      x))]
    calc ∫⁻ x, ENNReal.ofReal |W x| ∂ν
        ≤ ∫⁻ x, (ENNReal.ofReal |referenceTrip π x - W x| + ENNReal.ofReal (R x)) ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [hpath] with x hx
          rw [← ENNReal.ofReal_add (abs_nonneg _) hx.1]
          exact ENNReal.ofReal_le_ofReal hx.2
      _ = (∫⁻ x, ENNReal.ofReal |referenceTrip π x - W x| ∂ν) +
          ∫⁻ x, ENNReal.ofReal (R x) ∂ν :=
        lintegral_add_right' _ hRi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal E + ENNReal.ofReal (∫ x, R x ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal hRi hnn]
        exact add_le_add herror le_rfl
  have hRnn : 0 ≤ ∫ x, R x ∂ν := integral_nonneg_of_ae hnn
  rw [← ENNReal.ofReal_add hE hRnn] at hL
  have hreal : (∫ x, |W x| ∂ν) ≤ E + ∫ x, R x ∂ν :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hE hRnn)).mp hL
  have hnorm : |∫ x, W x ∂ν| ≤ ∫ x, |W x| ∂ν := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm W
  rw [hmean] at hnorm
  linarith only [hnorm, hreal, hRM]

/-- The constant and neighborhood in the frozen theorem. -/
theorem main :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ isB : Bool,
      |anchorOffset π isB| ≤ C * (π.value + (n : ℝ) ^ (9 / 10 : ℝ)) := by
  obtain ⟨δ, hδ, hnet⟩ := networkComparison P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨E, hE, hnet⟩ := hnet 0
  let B : ℝ := 3 * (‖f.a‖ + ‖f.b‖ + 2)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨D, hD⟩ := metric_lowerDeficit_mean P F hPF p hp hMoment hAtom μ hμ B hB
  let D' : ℝ := max D 0
  have hD' : 0 ≤ D' := le_max_right _ _
  refine ⟨min δ 1, lt_min hδ one_pos, fun _s => ⟨E + 4 + 6 * D', by positivity, ?_⟩⟩
  intro g _hg hg
  have hgδ : NearFaceEndpoints δ g := by
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.trans (min_le_left _ _), h2.trans (min_le_left _ _)⟩
    · exact Or.inr ⟨h1.trans (min_le_left _ _), h2.trans (min_le_left _ _)⟩
  have hg1 : NearFaceEndpoints 1 g := by
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.trans (min_le_right _ _), h2.trans (min_le_right _ _)⟩
    · exact Or.inr ⟨h1.trans (min_le_right _ _), h2.trans (min_le_right _ _)⟩
  obtain ⟨N, hN⟩ := hnet g hgδ
  obtain ⟨N', hN'⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨max N N', fun n hn π b => ?_⟩
  have hβ : 0 ≤ π.value := by
    have hA := PeriodMeanNonnegAux.main P F hPF p hp hMoment hAtom μ hμ f π.roadA
    have hm := le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB)
    unfold RoadPair.value
    linarith only [hA, hm]
  have hr : 0 ≤ (n : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg (by positivity) _
  cases b
  · simp only [anchorOffset, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg hβ hr)
  have hkmean : ∫⁻ ω, boxDeficit μ n B ω ∂P ≤ ENNReal.ofReal (D' * (n : ℝ) ^ (9 / 10 : ℝ)) :=
    (hD n n.pos 0).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left D 0)
      hr))
  obtain ⟨hKi, hKf, hKM⟩ := real_mean_bound (measurable_boxDeficit B) (mul_nonneg hD' hr) hkmean
  have hfst := CopyPeriodDefectMeanAux.measurePreserving_world_fst (P := P) π.U Unit
  have hKi' := hfst.integrable_comp_of_integrable hKi
  have hKf' := hfst.quasiMeasurePreserving.ae hKf
  have hKM' : (∫ x : World π.U Unit, (boxDeficit μ n B x.1).toReal ∂(worldLaw P π.U Unit)) ≤
      D' * (n : ℝ) ^ (9 / 10 : ℝ) := by
    have he := integral_map (μ := worldLaw P π.U Unit)
      (f := fun ω : Config => (boxDeficit μ n B ω).toReal) hfst.measurable.aemeasurable
      (by rw [hfst.map_eq]; exact hKi.aestronglyMeasurable)
    rw [hfst.map_eq] at he
    exact he.symm.le.trans hKM
  have hcross := hN' n ((le_max_right N N').trans hn) π (referenceCopy false) (referenceCopy true) 0
    rfl rfl ⟨0, reference_nominal false⟩ ⟨0, reference_nominal true⟩
  have hcross' : ∀ᵐ x ∂(worldLaw P π.U Unit), ∃ kA kB : ℤ,
      crossingVertex π (referenceCopy false) (referenceCopy true) 0 x = some (kA, kB) ∧
      |(copyWalk π (referenceCopy false) x).val.2 kA| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |(copyWalk π (referenceCopy true) x).val.2 kB| ≤ 6 * ((g.s : ℝ) / 1000) := by
    filter_upwards [hcross] with x hx
    obtain ⟨kA, kB, hc, _, ha, hb⟩ := hx
    rw [reference_parameter, sub_zero] at ha hb
    exact ⟨kA, kB, hc, ha, hb⟩
  have herr := hN n ((le_max_left N N').trans hn) π (referenceCopy false) (referenceCopy true) 0 0 0
    rfl rfl ⟨0, reference_nominal false⟩ ⟨0, reference_nominal true⟩
    (by rw [reference_parameter]; norm_num) (by rw [reference_parameter]; norm_num)
  have hest := offset_estimate P F hPF p hp hMoment hAtom μ hμ f π hg1 B
    (D' * (n : ℝ) ^ (9 / 10 : ℝ)) (E * π.value) rfl (mul_nonneg hE.le hβ)
    hKi' hKM' hKf' hcross' (by
      simpa only [referenceTrip, cutPotential, Int.cast_zero] using herr)
  refine hest.trans ?_
  exact absorb_bound hE.le hD' hβ hr

end Inputs
end AhlbergHoffman.Strict.Improvement.AnchorOffsetBoundAux
