/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.ScreenGeometry
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! # Local time-domain detection of two retarded spherical traces -/

@[expose] public section

namespace YoungInterference.Screen

noncomputable section
open MeasureTheory Filter
open scoped Topology

/-- A pulse read by a common temporal reference at angular frequency omega. -/
def tone (omega : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ t, phasor (omega * t) * g t

/-- The signal multiplied by its complex demodulation phase. -/
def toneIntegrand (omega : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  phasor (omega * t) * g t

/-- The phase of a detector tone is obtained by changing the integration
variable in the delayed time trace. -/
theorem tone_delay (omega delay : ℝ) (g : ℝ → ℂ) :
    tone omega (fun t => g (t - delay)) = phasor (omega * delay) * tone omega g := by
  have he (t : ℝ) : phasor (omega * t) * g (t - delay) =
      phasor (omega * delay) * (phasor (omega * (t + -delay)) * g (t + -delay)) := by
    rw [← mul_assoc, ← phasor_add, ← sub_eq_add_neg]
    congr 2
    ring
  simp only [tone, he, integral_const_mul]
  rw [integral_add_right_eq_self (fun t : ℝ => phasor (omega * t) * g t)]

/-- Arrival signal after geometric spreading and retarded travel time. -/
def outgoingTrace (speed r : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((r⁻¹ : ℝ) : ℂ) * g (t - r / speed)

theorem outgoingTone (omega speed r : ℝ) (g : ℝ → ℂ) :
    tone omega (outgoingTrace speed r g) =
      ((r⁻¹ : ℝ) : ℂ) * phasor (omega * (r / speed)) * tone omega g := by
  have he (t : ℝ) : phasor (omega * t) * outgoingTrace speed r g t =
      ((r⁻¹ : ℝ) : ℂ) * (phasor (omega * t) * g (t - r / speed)) := by
    unfold outgoingTrace
    ring
  simp_rw [tone, he, integral_const_mul]
  change ((r⁻¹ : ℝ) : ℂ) * tone omega (fun t => g (t - r / speed)) = _
  rw [tone_delay]
  change _ = _ * tone omega g
  ring

theorem outgoing_integrable (omega speed r : ℝ) (g : ℝ → ℂ)
    (hg : Integrable (toneIntegrand omega g)) :
    Integrable (toneIntegrand omega (outgoingTrace speed r g)) := by
  let delay := r / speed
  have ht : Integrable (fun t : ℝ => toneIntegrand omega g (t + -delay)) :=
    hg.comp_add_right _
  have he (t : ℝ) : toneIntegrand omega (outgoingTrace speed r g) t =
      (((r⁻¹ : ℝ) : ℂ) * phasor (omega * delay)) *
        toneIntegrand omega g (t + -delay) := by
    unfold toneIntegrand outgoingTrace
    have hp : omega * t = omega * delay + omega * (t + -delay) := by ring
    rw [hp]
    rw [phasor_add, ← sub_eq_add_neg]
    dsimp [delay]
    ring
  rw [show toneIntegrand omega (outgoingTrace speed r g) = _ from funext he]
  exact ht.const_mul _

/-- Local sum of two retarded arrivals with the chosen launch sign. -/
def pairTrace (speed r₀ r₁ sign : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  outgoingTrace speed r₀ g t + (sign : ℂ) * outgoingTrace speed r₁ g t

theorem pairTone (omega speed r₀ r₁ sign : ℝ) (g : ℝ → ℂ)
    (hg : Integrable (toneIntegrand omega g)) :
    tone omega (pairTrace speed r₀ r₁ sign g) =
      (((r₀⁻¹ : ℝ) : ℂ) + (sign : ℂ) * ((r₁⁻¹ : ℝ) : ℂ) *
        phasor (omega * ((r₁ - r₀) / speed))) *
      (phasor (omega * (r₀ / speed)) * tone omega g) := by
  have h₀ := outgoing_integrable omega speed r₀ g hg
  have h₁ := (outgoing_integrable omega speed r₁ g hg).const_mul (sign : ℂ)
  have he (t : ℝ) : toneIntegrand omega (pairTrace speed r₀ r₁ sign g) t =
      toneIntegrand omega (outgoingTrace speed r₀ g) t +
        (sign : ℂ) * toneIntegrand omega (outgoingTrace speed r₁ g) t := by
    simp only [toneIntegrand, pairTrace]
    ring
  change (∫ t, toneIntegrand omega (pairTrace speed r₀ r₁ sign g) t) = _
  simp_rw [he]
  rw [integral_add h₀ h₁, integral_const_mul]
  change tone omega (outgoingTrace speed r₀ g) +
    (sign : ℂ) * tone omega (outgoingTrace speed r₁ g) = _
  rw [outgoingTone, outgoingTone]
  have hp : phasor (omega * (r₁ / speed)) =
      phasor (omega * ((r₁ - r₀) / speed)) * phasor (omega * (r₀ / speed)) := by
    rw [← phasor_add]
    congr 1
    ring
  rw [hp]
  ring

theorem localTracePower (omega speed d s invR sign : ℝ) (g : ℝ → ℂ)
    (hi : 0 < invR) (hs : |s| ≤ 1) (hz : |d * invR / 2| < 1)
    (hg : Integrable (toneIntegrand omega g)) :
    let r₀ := radius (-(d * invR / 2)) s / invR
    let r₁ := radius (d * invR / 2) s / invR
    Complex.normSq (tone omega (pairTrace speed r₀ r₁ sign g) / (invR : ℂ)) =
      Complex.normSq (tone omega g) * intensity d s (omega / speed) invR sign := by
  dsimp only
  let r₀ := radius (-(d * invR / 2)) s
  let r₁ := radius (d * invR / 2) s
  change Complex.normSq (tone omega (pairTrace speed (r₀ / invR) (r₁ / invR) sign g) / _) = _
  have hgap : r₁ / invR - r₀ / invR = pathDifference d s invR := by
    rw [← sub_div]
    exact pathDifference_exact d s invR hi hs hz
  rw [pairTone _ _ _ _ _ _ hg, hgap]
  have he : tone omega g * phasor (omega * (r₀ / invR / speed)) *
      amplitude d s (omega / speed) invR sign =
      (((↑((r₀ / invR)⁻¹) : ℂ) + (sign : ℂ) * (↑((r₁ / invR)⁻¹) : ℂ) *
        phasor (omega * (pathDifference d s invR / speed))) *
        (phasor (omega * (r₀ / invR / speed)) * tone omega g)) / (invR : ℂ) := by
    have hcast : (invR : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
    have hp : omega / speed * pathDifference d s invR =
        omega * (pathDifference d s invR / speed) := by ring
    apply (eq_div_iff hcast).2
    unfold amplitude
    rw [hp]
    simp only [inv_div, Complex.ofReal_div, Complex.ofReal_inv]
    change _ * ((↑r₀ : ℂ)⁻¹ + _ * (↑r₁ : ℂ)⁻¹ * _) * _ = _
    simp only [div_eq_mul_inv]
    ring
  rw [← he, map_mul, map_mul, normSq_phasor, mul_one, intensity]


/-- Changing the receiver distance after taking the screen sampling limit
recovers the two complementary angular laws for the same outgoing trace. -/
theorem far_screen_controls (omega speed d s : ℝ) (hs : |s| ≤ 1) (g : ℝ → ℂ)
    (hg : Integrable (toneIntegrand omega g)) :
    let read := fun sign e => Complex.normSq (tone omega (pairTrace speed
      (radius (-(d * e / 2)) s / e) (radius (d * e / 2) s / e) sign g) / (e : ℂ))
    let φ := omega / speed * (d * s) / 2
    Tendsto (read 1) (𝓝[>] 0) (𝓝 (Complex.normSq (tone omega g) * (4 * Real.cos φ ^ 2))) ∧
    Tendsto (read (-1)) (𝓝[>] 0) (𝓝 (Complex.normSq (tone omega g) * (4 * Real.sin φ ^ 2))) := by
  dsimp only
  have hz : ∀ᶠ e : ℝ in 𝓝[>] 0, |d * e / 2| < 1 := by
    have hc : ContinuousAt (fun e : ℝ => |d * e / 2|) 0 := by fun_prop
    have he : ∀ᶠ e : ℝ in 𝓝 0, |d * e / 2| < 1 := by
      have hsmall : ∀ᶠ y : ℝ in 𝓝 (|d * (0 : ℝ) / 2|), y < 1 := by
        simpa using (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      exact hc.eventually hsmall
    exact he.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hchange (sign : ℝ) :
      (fun e => Complex.normSq (tone omega g) * Screen.intensity d s
        (omega / speed) e sign) =ᶠ[𝓝[>] 0]
      (fun e => Complex.normSq (tone omega (pairTrace speed
        (radius (-(d * e / 2)) s / e) (radius (d * e / 2) s / e) sign g) / (e : ℂ))) := by
    filter_upwards [hz,hpos] with e hε he
    exact (localTracePower omega speed d s e sign g he hs hε hg).symm
  exact ⟨(((intensity_far d s (omega / speed)).1.const_mul _).mono_left nhdsWithin_le_nhds)
    |>.congr' (hchange 1),
    (((intensity_far d s (omega / speed)).2.const_mul _).mono_left nhdsWithin_le_nhds)
    |>.congr' (hchange (-1))⟩

end
end YoungInterference.Screen
