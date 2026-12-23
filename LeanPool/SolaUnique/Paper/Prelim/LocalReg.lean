/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.EssSup
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Prelim.LocalReg.OscFromMean
import LeanPool.SolaUnique.Paper.Prelim.LocalReg.GradientFromMean
import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
import LeanPool.SolaUnique.Library.Common.Flux

/-!
# Local regularity for centered fields (`lem:local-reg`)

The constants `c ≥ 1` and `β ∈ (0,1)` depend only on
`data = (n, p, ν, Λ)`, so they are chosen after `n, p, ν, Λ` and before the open set
`Q`, the field `b` (centered in `Q` with the constants `ν, Λ`), the functions and the balls.

* (l1): `ess sup_{B_r(x₀)} v₊ ≤ c ⨍_{B_{2r}(x₀)} v₊` for a weak subsolution `v` in `Q` and
  `B̄_{2r}(x₀) ⊂ Q`. Both sides are read in `[0, ∞]` (essential supremum and lower average of
  `ENNReal.ofReal v = v₊`), so neither side has a filled-in value.
* (l2): for `h ∈ W^{1,p}(B_r)`, with weak gradient `Dh`, a weak solution in `B_r = B_r(x₀) ⊂ Q`,
  every `h₀ ∈ ℝ` and `0 < σ ≤ 1/4`: `osc_{B_{σr}} h ≤ c σ^β ⨍_{B_r} |h - h₀|` and
  `r (⨍_{B_{r/2}} |Dh|^p)^{1/p} ≤ c ⨍_{B_r} |h - h₀|`. The oscillation is the essential
  oscillation: `|h(x) - h(y)|` is bounded for a.e. `x` and a.e. `y` in `B_{σr}`, so the statement
  holds for every representative of `h`.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

private theorem structure_of_centered {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b) :
    Positive.StructureOn Q p ν (Λ / ν * ν) b := by
  rw [div_mul_cancel₀ Λ hb.2.1.ne']
  refine ⟨by linarith, hb.1, ?_⟩
  filter_upwards [(fieldlem Q p hp hpn ν Λ b hb).1, hb.2.2.2.2] with x hx hg
  exact fun z => ⟨hx.2 z, (hg z 0 0).1⟩

private theorem subsolution_of_local {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {hb : IsCenteredField Q p hp hpn b}
    (hΛ : 0 ≤ Λ) (hS : Positive.StructureOn Q p ν Λ b)
    (hw : IsLocalWeakSolution Q p hp hpn b hb v .lt) :
    ∃ G, Positive.IsSubsolution Q p b v G := by
  obtain ⟨G, hG, hle⟩ := hw
  have hflux : MemLpLoc Q 1 le_rfl (fun x => b x (G x)) := by
    intro V hVc hVQ
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure hVc.measure_lt_top.ne)
    have hmem := (memLp_flux_on_compact hS hΛ hG.2.1 hVc hVQ).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    apply hmem.integrable
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p / (p - 1) by
      rw [le_div_iff₀ (by linarith)]
      linarith)
  exact ⟨G, by linarith, hG, fun φ hφ hc hs hn =>
    ⟨integrable_flux hflux hφ hc hs, hle φ hφ hc hs hn⟩⟩

/-- `lem:local-reg`: the De Giorgi–Nash–Moser estimates for a centered
field: (l1) the sup bound for weak subsolutions and (l2) the oscillation decay and the Caccioppoli
bound for weak solutions on a ball, with constants `c ≥ 1`, `β ∈ (0,1)` depending only on
`n, p, ν, Λ`. -/
theorem lem_local_reg (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ c β : ℝ, 1 ≤ c ∧ 0 < β ∧ β < 1 ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b),
        -- (l1)
        (∀ v : (Fin n → ℝ) → ℝ, IsLocalWeakSolution Q p hp hpn b ⟨ν, Λ, hb⟩ v .lt →
          ∀ (x₀ : Fin n → ℝ) (r : ℝ), 0 < r →
            {y | len (y - x₀) ≤ 2 * r} ⊆ (Q : Set (Fin n → ℝ)) →
            essSup (fun x => ENNReal.ofReal (v x))
                (volume.restrict (euclidBall x₀ r : Set (Fin n → ℝ))) ≤
              ENNReal.ofReal c *
                ⨍⁻ x in (euclidBall x₀ (2 * r) : Set (Fin n → ℝ)), ENNReal.ofReal (v x) ∂volume) ∧
        -- (l2)
        (∀ (x₀ : Fin n → ℝ) (r : ℝ) (_hr : 0 < r)
          (hBQ : (euclidBall x₀ r : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
          (h : (Fin n → ℝ) → ℝ) (Dh : (Fin n → ℝ) → (Fin n → ℝ)),
          MemSobolev (euclidBall x₀ r) p (by linarith) h Dh →
          IsLocalWeakSolution (euclidBall x₀ r) p hp hpn b
            (IsCenteredField.mono hBQ ⟨ν, Λ, hb⟩) h .eq →
          ∀ (h₀ σ : ℝ), 0 < σ → σ ≤ 1 / 4 →
            (∀ᵐ x ∂volume.restrict (euclidBall x₀ (σ * r) : Set (Fin n → ℝ)),
              ∀ᵐ y ∂volume.restrict (euclidBall x₀ (σ * r) : Set (Fin n → ℝ)),
                |h x - h y| ≤
                  c * σ ^ β * ⨍ z in (euclidBall x₀ r : Set (Fin n → ℝ)), |h z - h₀|) ∧
            r * (⨍ z in (euclidBall x₀ (r / 2) : Set (Fin n → ℝ)), len (Dh z) ^ p) ^ (1 / p) ≤
              c * ⨍ z in (euclidBall x₀ r : Set (Fin n → ℝ)), |h z - h₀|) := by
  by_cases hdata : 0 < ν ∧ 1 ≤ Λ / ν
  · obtain ⟨K, hK, hmean⟩ := Positive.essSup_posPart_le_mean n p (Λ / ν) ⟨hp, hpn⟩ hdata.2
    obtain ⟨C, β, -, hβ0, hβ1, hosc⟩ := lem_local_reg.osc_from_mean n p hp hpn ν Λ
    obtain ⟨D, -, hgrad⟩ := lem_local_reg.gradient_from_mean n p hp hpn ν Λ
    let c := max K (max C D)
    have hKc : K ≤ c := le_max_left _ _
    have hCc : C ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    have hDc : D ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨c, β, hK.trans hKc, hβ0, hβ1, fun Q b hb => ⟨?_, ?_⟩⟩
    · intro v hv x r hr hclosed
      have hS := structure_of_centered hb
      have hΛ : 0 ≤ Λ / ν * ν := mul_nonneg (by linarith [hdata.2]) hdata.1.le
      obtain ⟨G, hG⟩ := subsolution_of_local hΛ hS hv
      obtain ⟨hi, hess⟩ := hmean Q b ν hdata.1 hS v G hG x r hr hclosed
      have hconv : ENNReal.ofReal
          (⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0) =
          ⨍⁻ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), ENNReal.ofReal (v y) ∂volume := by
        rw [ofReal_setAverage hi (Filter.Eventually.of_forall fun _ => le_max_right _ _),
          laverage_eq, Measure.restrict_apply_univ]
        simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le : 0 ≤
            ENNReal.ofReal _)]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_le_essSup (f := fun y => ((max (v y) 0 : ℝ) : EReal))
        (μ := volume.restrict (euclidBall x r : Set (Fin n → ℝ)))] with y hy
      have hy' := EReal.coe_le_coe_iff.1 (hy.trans hess)
      have hav : 0 ≤ ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), max (v y) 0 :=
        average_nonneg (fun _ => le_max_right _ _)
      have hle := ENNReal.ofReal_le_ofReal
        ((le_max_left _ _).trans (hy'.trans (mul_le_mul_of_nonneg_right hKc hav)))
      rw [ENNReal.ofReal_mul (show 0 ≤ c from zero_le_one.trans (hK.trans hKc)), hconv] at hle
      exact hle
    · intro x r hr hBQ h Dh hh hw h₀ σ hσ hσ4
      have hav : 0 ≤ ⨍ z in (euclidBall x r : Set (Fin n → ℝ)), |h z - h₀| :=
        average_nonneg (fun _ => abs_nonneg _)
      refine ⟨?_, (hgrad Q b hb x r hr hBQ h Dh hh hw h₀).trans (mul_le_mul_of_nonneg_right hDc
          hav)⟩
      filter_upwards [hosc Q b hb x r hr hBQ h Dh hh hw h₀ σ hσ hσ4] with y hy
      filter_upwards [hy] with z hz
      exact hz.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCc (Real.rpow_nonneg hσ.le β)) hav)
  · refine ⟨1, 1 / 2, le_rfl, by norm_num, by norm_num, ?_⟩
    intro Q b hb
    exact (hdata ⟨hb.2.1, (one_le_div hb.2.1).2 (hb.2.2.1.trans hb.2.2.2.1)⟩).elim

end PLaplace.Paper

end
