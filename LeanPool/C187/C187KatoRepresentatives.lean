/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoLift

/-!
# C187 Pass B: null-set representatives and occupation integrals

The absolute Kato estimate is invariant under changing a pair interaction on
a Lebesgue-null set. For jointly measurable paths with the prescribed free
one-time laws, the same estimate bounds the expected occupation integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace C187.PassB

theorem planarKato_congr {w v : KatoPlane → ℝ}
    (heq : w =ᵐ[(volume : Measure KatoPlane)] v) (T : ℝ) :
    planarKato w T = planarKato v T := by
  unfold planarKato
  apply congrArg (iSup : (KatoPlane → ℝ≥0∞) → ℝ≥0∞)
  funext a
  apply lintegral_congr
  intro s
  unfold pairHeatAverage
  apply lintegral_congr_ae
  filter_upwards [heq] with z hz
  rw [hz]

private theorem pairPotential_configFreeLaw_congr {L : ℕ} {w v : KatoPlane → ℝ}
    (heq : w =ᵐ[(volume : Measure KatoPlane)] v) (a : KatoConfiguration L)
    {s : ℝ} (hs : 0 < s) :
    pairPotential w =ᵐ[configFreeLaw a s.toNNReal] pairPotential v := by
  have hpairs : ∀ᵐ x ∂configFreeLaw a s.toNNReal,
      ∀ p : {p : Fin L × Fin L // p ∈ labeledPairs L},
        w (x p.val.1 - x p.val.2) = v (x p.val.1 - x p.val.2) := by
    rw [ae_all_iff]
    intro p
    have hdiff : Measurable (fun x : KatoConfiguration L => x p.val.1 - x p.val.2) :=
      (measurable_pi_apply p.val.1).sub (measurable_pi_apply p.val.2)
    have habs : (configFreeLaw a s.toNNReal).map (fun x => x p.val.1 - x p.val.2) ≪
        (volume : Measure KatoPlane) := by
      rw [configFreeLaw_map_difference a _
        (ne_of_lt (Finset.mem_filter.mp p.property).2), planeGaussian_relativeHeat _ hs]
      exact withDensity_absolutelyContinuous _ _
    exact ae_of_ae_map hdiff.aemeasurable (habs.ae_le heq)
  filter_upwards [hpairs] with x hx
  unfold pairPotential
  exact Finset.sum_congr rfl fun p hp => hx ⟨p, hp⟩

theorem configurationKato_congr {L : ℕ} {w v : KatoPlane → ℝ}
    (heq : w =ᵐ[(volume : Measure KatoPlane)] v) (T : ℝ) :
    configurationKato L w T = configurationKato L v T := by
  unfold configurationKato
  apply congrArg (iSup : (KatoConfiguration L → ℝ≥0∞) → ℝ≥0∞)
  funext a
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  apply lintegral_congr_ae
  filter_upwards [pairPotential_configFreeLaw_congr heq a hs.1] with x hx
  rw [hx]

theorem configurationKato_le_of_aemeasurable {L : ℕ} {w : KatoPlane → ℝ}
    (hw : AEMeasurable w (volume : Measure KatoPlane)) (T : ℝ) :
    configurationKato L w T ≤ (L.choose 2 : ℝ≥0∞) * planarKato w T := by
  rw [configurationKato_congr hw.ae_eq_mk T, planarKato_congr hw.ae_eq_mk T]
  exact configurationKato_le hw.measurable_mk T

/-- Any jointly measurable realization of the Gaussian one-time laws has the
same expected occupation bound. `B a s ω` starts from configuration `a`. -/
theorem supremum_pathOccupation_le {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : KatoConfiguration L → Measure Ω) [∀ a, IsProbabilityMeasure (P a)]
    (B : KatoConfiguration L → ℝ → Ω → KatoConfiguration L)
    (hB : ∀ a, Measurable (Function.uncurry (B a)))
    (hLaw : ∀ a (s : ℝ), 0 < s → HasLaw (B a s) (configFreeLaw a s.toNNReal) (P a))
    {w : KatoPlane → ℝ} (hw : Measurable w) (T : ℝ) :
    (⨆ a : KatoConfiguration L, ∫⁻ ω,
      (∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal |pairPotential w (B a s ω)|
        ∂(volume : Measure ℝ)) ∂P a) ≤
      (L.choose 2 : ℝ≥0∞) * planarKato w T := by
  refine le_trans ?_ (configurationKato_le hw T)
  apply iSup_le
  intro a
  have hV : Measurable (fun x : KatoConfiguration L => ENNReal.ofReal |pairPotential w x|) := by
    have := measurable_pairPotential (L := L) hw
    fun_prop
  have hUncurry : Measurable (fun p : ℝ × Ω =>
      ENNReal.ofReal |pairPotential w (B a p.1 p.2)|) :=
    hV.comp (hB a)
  calc
    _ = ∫⁻ s in Ioc (0 : ℝ) T, ∫⁻ ω, ENNReal.ofReal |pairPotential w (B a s ω)| ∂P a := by
      exact (lintegral_lintegral_swap
        (μ := (volume : Measure ℝ).restrict (Ioc 0 T)) (ν := P a)
        (f := fun s ω => ENNReal.ofReal |pairPotential w (B a s ω)|) hUncurry.aemeasurable).symm
    _ = ∫⁻ s in Ioc (0 : ℝ) T,
        ∫⁻ x, ENNReal.ofReal |pairPotential w x| ∂configFreeLaw a s.toNNReal := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [← (hLaw a s hs.1).map_eq, lintegral_map' hV.aemeasurable
        (hLaw a s hs.1).aemeasurable]
    _ ≤ _ := le_iSup (fun a : KatoConfiguration L => ∫⁻ s in Ioc (0 : ℝ) T,
      ∫⁻ x, ENNReal.ofReal |pairPotential w x| ∂configFreeLaw a s.toNNReal) a

end C187.PassB
