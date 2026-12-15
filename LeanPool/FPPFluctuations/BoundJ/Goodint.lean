/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import LeanPool.FPPFluctuations.Slab.Defs
import LeanPool.FPPFluctuations.BoundJ.D5
import LeanPool.FPPFluctuations.Gate.Final
import LeanPool.FPPFluctuations.Usable.Select

/-!
# Good interior contacts (growth.tex l.752–757)

The gate and agreement off the replaced rectangle transfer the fresh-test probability to the
end window. The agreement estimates hold simultaneously over the finite family of rectangles.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.BoundJ

universe u

open Strip Gate Record Shift Exp Slab

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- **BOUNDJ-G** (l.752–757), conditional on Lemma `usable` (`hU`, the exact conclusion of
`Usable.usable_of_fresh_of_growth`). The proof of `GateUse.goodint_of_gate` (GATE.md §4, scratch
`GateConsumers.lean`) with `∀ᵐ`, plus D5 (`ae_sigmaKernel_le_of_agree` for the finitely many
rectangles `(s, θσ)`): off `𝒳_p`, a.s., every contact at `(h, c)` has a selected scale and a
candidate rectangle whose fresh replacement lands in the end window with kernel probability at
least `p₁^k/2`. -/
theorem goodint_of_usable (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M)
    (hU : ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f : ℝ,
      ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
      ∀ Λ : ℝ, 1 ≤ Λ → ∀ δ : ℝ, 0 < δ → ∀ c_I : ℝ, 0 < c_I →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
      ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
        ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
          X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
          ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∃ s ∈ I,
            Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
              (unitsK A h * envelope X s) ∧
            ∀ θσ ∈ gateCands (unitsK A h * s),
              FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
                (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω) :
    ∃ p₁ : ℝ, 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ K P : ℝ, 0 ≤ K ∧ 0 ≤ P ∧
    ∀ c_I : ℝ, 0 < c_I → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A →
    ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
    ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
      ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
        X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∀ c : ℝ, (frameOf X hm hX n a b hn hab ω).IsContact h c p →
          ∃ s ∈ I, ∃ θσ ∈ gateCands (unitsK A h * s),
            ENNReal.ofReal (p₁ ^ unitsK A h / 2) ≤
              Infra.Resampling.sigmaKernel (X.info (gateRect (label p) θσ.1 θσ.2 K P
                (unitsK A h * s) (unitsK A h * envelope X s))ᶜ) X.P ω
                {ω' | IsEndWindow (frameOf X hm hX n a b hn hab ω')
                  (ϑ * (unitsK A h * envelope X s)) c ((P + 2) * (unitsK A h * s)) p} := by
  classical
  obtain ⟨c₁, p₁, hc₁, hp₁, hp₁₁, B₂, hB₂, P_f, hU⟩ := hU
  obtain ⟨ω₀⟩ := (inferInstance : Nonempty X.Ω)
  obtain ⟨hlo, hhi⟩ := hX ω₀ 0
  have hM : 0 < M := hm.trans_le (hlo.trans hhi)
  let ϑ := c₁ / (200 * (1 + 2 * M))
  have hϑ : 0 < ϑ := by dsimp [ϑ]; positivity
  have hϑg : ϑ < c₁ / (100 * (1 + 2 * M)) := by
    dsimp [ϑ]
    apply div_lt_div_of_pos_left hc₁ (by positivity)
    linarith only [hM]
  obtain ⟨K₀, hK₀⟩ := Gate.gate m M c₁ ϑ B₂ hc₁ hϑ hϑg hB₂
  let K := max K₀ 2
  obtain ⟨P₀, hP₀⟩ := hK₀ K (le_max_left _ _)
  let P := max (max P₀ P_f) 0
  have hPP₀ : P₀ ≤ P := (le_max_left _ _).trans (le_max_left _ _)
  have hPf : P_f ≤ P := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨Λ₀, hΛ₀⟩ := hP₀ P hPP₀
  let Λ := max Λ₀ 1
  obtain ⟨δ, hδ, hgateδ⟩ := hΛ₀ Λ (le_max_left _ _)
  obtain ⟨ε, hε, hgate⟩ := hgateδ δ ⟨hδ, le_rfl⟩
  have hK : 0 ≤ K := zero_le_two.trans (le_max_right _ _)
  refine ⟨p₁, hp₁, hp₁₁, ϑ, hϑ, K, P, hK, le_max_right _ _, ?_⟩
  intro c_I hc_I
  obtain ⟨c₀, hc₀, A₀, hA₀⟩ := hU c₁ hc₁ le_rfl K hK P hPf Λ (le_max_right _ _) δ hδ c_I hc_I
  refine ⟨c₀, hc₀, max A₀ 1, ?_⟩
  intro A hA
  obtain ⟨h₀, hh₀⟩ := hA₀ A ((le_max_left _ _).trans hA)
  obtain ⟨h₁, hh₁⟩ := Usable.selected_small_of_condS m M X hnorm hm hX hS ε hε A
    ((le_max_right _ _).trans hA)
  refine ⟨max h₀ h₁, ?_⟩
  intro h hh I hI hIcard n a b hn hab p hp
  obtain ⟨𝒳, h𝒳m, h𝒳P, h𝒳⟩ := hh₀ h ((le_max_left _ _).trans hh) I hI hIcard n a b hn hab p hp
  refine ⟨𝒳, h𝒳m, h𝒳P, ?_⟩
  let ℓ (s : ℝ) : ℝ := unitsK A h * s
  let H (s : ℝ) : ℝ := unitsK A h * envelope X s
  let R (s : ℝ) (θσ : ℝ × ℝ) := gateRect (label p) θσ.1 θσ.2 K P (ℓ s) (H s)
  let κ (s : ℝ) (θσ : ℝ × ℝ) := Infra.Resampling.sigmaKernel (X.info (R s θσ)ᶜ) X.P
  have hagree : ∀ᵐ ω ∂X.P, ∀ s ∈ I, ∀ θσ ∈ gateCands (ℓ s), ∀ G W : Set X.Ω,
      (∀ ω' ∈ G, (∀ x ∉ cthickening 2 (R s θσ), X.ρ ω' x = X.ρ ω x) → ω' ∈ W) →
      κ s θσ ω G ≤ κ s θσ ω W := by
    apply I.eventually_all.mpr
    intro s _hs
    apply (gateCands (ℓ s)).eventually_all.mpr
    intro θσ _hθσ
    exact ae_sigmaKernel_le_of_agree X (R s θσ)
  filter_upwards [h𝒳, hagree] with ω huse hcompare
  intro hω c hcon
  obtain ⟨s, hs, hreg, htests⟩ := huse hω
  obtain ⟨h1, hhH, hHℓ, hℓh⟩ := hh₁ h ((le_max_right _ _).trans hh) s
    (hI.1 s hs).2.1 (hI.1 s hs).2.2
  have hℓp : ℓ s ≤ ε * Pt.lon (label p) :=
    hℓh.trans (mul_le_mul_of_nonneg_left hp.1.le hε.le)
  have hℓn : ℓ s ≤ ε * (n - Pt.lon (label p)) :=
    hℓh.trans (mul_le_mul_of_nonneg_left hp.2.le hε.le)
  obtain ⟨θ, hθ, σ, hσ, hwin⟩ := hgate (frameOf X hm hX n a b hn hab ω)
    h (ℓ s) (H s) c p h1 hhH hHℓ hℓp hℓn hcon hreg
  have hcand : (θ, σ) ∈ gateCands (ℓ s) := Finset.mem_product.mpr ⟨hθ, hσ⟩
  refine ⟨s, hs, (θ, σ), hcand, ?_⟩
  let G := {ω' | GoodLow X hm hX n a b hn hab p θ σ K P (ℓ s) (H s) c₁ ω' ∧
    GoodLower X hm hX n a b hn hab p θ σ K P (ℓ s) (H s) B₂ ω'}
  let W := {ω' | IsEndWindow (frameOf X hm hX n a b hn hab ω')
    (ϑ * H s) c ((P + 2) * ℓ s) p}
  have hfresh : p₁ ^ unitsK A h / 2 ≤ (κ s (θ, σ) ω G).toReal := htests (θ, σ) hcand
  calc
    ENNReal.ofReal (p₁ ^ unitsK A h / 2) ≤ κ s (θ, σ) ω G :=
      ENNReal.ofReal_le_of_le_toReal hfresh
    _ ≤ κ s (θ, σ) ω W :=
      hcompare s hs (θ, σ) hcand G W fun ω' hG hag =>
        hwin (frameOf X hm hX n a b hn hab ω') rfl rfl rfl hag hG.1 hG.2

/-- Good interior contacts from the two ARR statements, conditional on the USABLE-d glue at
the given setting. -/
theorem goodint_of_neg_of_growth_of_usable_of_neg_of_growth (m M : ℝ) (X : Setting.{u} 1)
    (hnorm : X.IsNormalized) (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M)
    (hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L})
    (hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C)
    (husable :
      ∀ (_hneg : ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
        ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L})
      (_hgrowth : ∃ C : ℝ, 0 < C ∧ EnvelopeGrowth X C),
      ∃ c₁ p₁ : ℝ, 0 < c₁ ∧ 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∃ P_f : ℝ,
      ∀ g : ℝ, 0 < g → g ≤ c₁ → ∀ K : ℝ, 0 ≤ K → ∀ P : ℝ, P_f ≤ P →
      ∀ Λ : ℝ, 1 ≤ Λ → ∀ δ : ℝ, 0 < δ → ∀ c_I : ℝ, 0 < c_I →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
      ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
      ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
        ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
          X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
          ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∃ s ∈ I,
            Regular (frameOf X hm hX n a b hn hab ω) (label p) Λ (unitsK A h * s) δ
              (unitsK A h * envelope X s) ∧
            ∀ θσ ∈ gateCands (unitsK A h * s),
              FreshTest X hm hX n a b hn hab p θσ.1 θσ.2 K P (unitsK A h * s)
                (unitsK A h * envelope X s) g B₂ p₁ (unitsK A h) ω) :
    ∃ p₁ : ℝ, 0 < p₁ ∧ p₁ ≤ 1 ∧ ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ K P : ℝ, 0 ≤ K ∧ 0 ≤ P ∧
    ∀ c_I : ℝ, 0 < c_I → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A →
    ∃ h₀ : ℝ, ∀ h : ℝ, h₀ ≤ h →
    ∀ I : Finset ℝ, IsSelected X h I → c_I * Real.log h ≤ I.card →
    ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (p : ℤ × ℤ), IsInterior n h p →
      ∃ 𝒳 : Set X.Ω, MeasurableSet[X.info (closedBall (label p) (h ^ (5000 : ℝ)))] 𝒳 ∧
        X.P 𝒳 ≤ ENNReal.ofReal (Real.exp (-(c₀ * Real.log h ^ 2))) ∧
        ∀ᵐ ω ∂X.P, ω ∉ 𝒳 → ∀ c : ℝ, (frameOf X hm hX n a b hn hab ω).IsContact h c p →
          ∃ s ∈ I, ∃ θσ ∈ gateCands (unitsK A h * s),
            ENNReal.ofReal (p₁ ^ unitsK A h / 2) ≤
              Infra.Resampling.sigmaKernel (X.info (gateRect (label p) θσ.1 θσ.2 K P
                (unitsK A h * s) (unitsK A h * envelope X s))ᶜ) X.P ω
                {ω' | IsEndWindow (frameOf X hm hX n a b hn hab ω')
                  (ϑ * (unitsK A h * envelope X s)) c ((P + 2) * (unitsK A h * s)) p} :=
  goodint_of_usable m M X hnorm hm hX hS (husable hneg hgrowth)

end FPPFluctuations.BoundJ
