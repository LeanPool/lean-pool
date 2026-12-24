/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.PastBurke
public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry

/-! # Stationary increments of DZ's tuple (memo SH7, shift-stationarity of `µ^a`)

For every `c`, `(R_i (c + ·) - R_i c)_i` has the law of `R`. DZ's construction (16) commutes with
the recentered shift up to row constants, and the Brownian inputs have stationary increments. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

open KPZDirectedLandscape.Brownian (reanchor measurable_reanchor map_reanchor
  is_two_sided_brownian_brownianLaw)

theorem reanchor_apply (c : ℝ) (f : C(ℝ, ℝ)) (t : ℝ) : reanchor c f t = f (c + t) - f c := rfl

private theorem dzWeight_reanchor {k : ℕ} (f : Fin (k + 1) → C(ℝ, ℝ)) (c : ℝ)
    (π : Fin (k + 1) → ℝ) :
    dzWeight (fun j => reanchor c (f j)) π = dzWeight f (fun j => c + π j) - f (Fin.last k) c := by
  simp only [dzWeight, reanchor_apply, sub_sub_sub_cancel_right]
  ring

private theorem dzLPP_reanchor {k : ℕ} (f : Fin (k + 1) → C(ℝ, ℝ)) (a : Fin (k + 1) → ℝ)
    (ha : StrictMono a) (hf : ∀ j, HasSlope (reflectPath (f j)) (a j)) (c x : ℝ) :
    dzLPP (fun j => reanchor c (f j)) x = dzLPP f (c + x) - f (Fin.last k) c := by
  obtain ⟨C, hC⟩ := isLUB_dzWeights f a ha hf
  have hL := hC (c + x)
  have hne (g : Fin (k + 1) → C(ℝ, ℝ)) (z : ℝ) : (dzWeights g z).Nonempty :=
    ⟨_, fun _ => z, ⟨fun _ _ _ => le_rfl, rfl⟩, rfl⟩
  have e : dzLPP f (c + x) = _ := hL.csSup_eq (hne _ _)
  rw [e]
  refine IsLUB.csSup_eq ?_ (hne (fun j => reanchor c (f j)) x)
  constructor
  · rintro _ ⟨π, ⟨hπ, h0⟩, rfl⟩
    rw [dzWeight_reanchor]
    have := hL.1 ⟨fun j => c + π j, ⟨fun i j hij => by simpa using hπ hij, by simp [h0]⟩, rfl⟩
    linarith
  · intro b hb
    have : _ ≤ b + f (Fin.last k) c := hL.2 <| by
      rintro _ ⟨π, ⟨hπ, h0⟩, rfl⟩
      have := hb ⟨fun j => π j - c, ⟨fun i j hij => by simpa using hπ hij, by simp [h0]⟩, rfl⟩
      rw [dzWeight_reanchor] at this
      simp only [add_sub_cancel] at this
      linarith
    linarith

private theorem dzHorizon_reanchor {k : ℕ} (B : Fin k → C(ℝ, ℝ)) (a : Fin k → ℝ)
    (ha : StrictMono a) (hB : ∀ j, HasSlope (reflectPath (B j)) (a j)) (c : ℝ) (i : Fin k) :
    dzHorizon (fun j => reanchor c (B j)) i = reanchor c (dzHorizon B i) := by
  have hfun (x : ℝ) : dzHorizonFun (fun j => reanchor c (B j)) i x =
      dzHorizonFun B i (c + x) - dzHorizonFun B i c := by
    have h := dzLPP_reanchor (fun j : Fin (i + 1) => B (Fin.castLE i.2 j))
      (fun j => a (Fin.castLE i.2 j)) (ha.comp (Fin.strictMono_castLE i.2)) (fun j => hB _) c
    have h0 := h 0
    rw [add_zero] at h0
    simp only [dzHorizonFun]
    rw [h x, h0]
    ring
  by_cases hc : Continuous (dzHorizonFun B i)
  · have hc' : Continuous (dzHorizonFun (fun j => reanchor c (B j)) i) := by
      rw [funext hfun]; fun_prop
    ext x
    simp only [dzHorizon, dite_eq_left hc, dite_eq_left hc', reanchor_apply, ContinuousMap.coe_mk,
      hfun]
  · have hc' : ¬ Continuous (dzHorizonFun (fun j => reanchor c (B j)) i) := by
      intro h
      refine hc ?_
      have : dzHorizonFun B i = fun x =>
          dzHorizonFun (fun j => reanchor c (B j)) i (x - c) + dzHorizonFun B i c := by
        funext x; rw [hfun]; simp
      rw [this]; fun_prop
    ext x
    simp only [dzHorizon, dite_eq_right hc, dite_eq_right hc', reanchor_apply,
      ContinuousMap.zero_apply, sub_zero]

/-- **Shift-stationarity of DZ's tuple.** -/
theorem horizonLaw_reanchor {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) (c : ℝ) :
    (horizonLaw 2 a).map (fun R i => reanchor c (R i)) = horizonLaw 2 a := by
  have hv : (0 : ℝ≥0) < 2 := two_pos
  have hm : Measurable (fun (R : Fin k → C(ℝ, ℝ)) i => reanchor c (R i)) :=
    measurable_pi_iff.2 fun i => (measurable_reanchor c).comp (measurable_pi_apply i)
  have hpi : (Measure.pi fun i => bmLaw 2 (a i)).map
      (fun (B : Fin k → C(ℝ, ℝ)) i => reanchor c (B i)) = Measure.pi fun i => bmLaw 2 (a i) := by
    rw [Measure.pi_map_pi (fun _ => (measurable_reanchor c).aemeasurable)]
    simp only [bmLaw, map_reanchor (is_two_sided_brownian_brownianLaw 2 _) c]
  have hdz := aemeasurable_dzHorizon hv ha
  rw [horizonLaw, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hdz]
  conv_rhs => rw [← hpi]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [hpi]; exact hdz) hm.aemeasurable]
  have hmp : MeasurePreserving (fun (B : Fin k → C(ℝ, ℝ)) j => reflectPath (B j))
      (Measure.pi fun i => bmLaw 2 (a i)) (Measure.pi fun i => bmLaw 2 (a i)) :=
    ⟨measurable_reflect_pi, map_reflect_pi hv a⟩
  refine Measure.map_congr ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_pi_hasSlope hv a)] with B hB
  funext i
  exact (dzHorizon_reanchor B a ha hB c i).symm

end KPZIdentification.StationaryHorizon
