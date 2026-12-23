/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import Mathlib.MeasureTheory.Integral.Average
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Library.Positive.Holder.Assembly
import LeanPool.SolaUnique.Library.Common.Potential.Supersolution
import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct

/-!
# Oscillation decay with an `L¹` mean (`lem:local-reg#osc-from-mean`)

In the paper: the first estimate of (l2) in `lem:local-reg`, taken over word for
word from `PLaplace.Paper.lem_local_reg`. The constants `c ≥ 1` and `β ∈ (0,1)` depend only on
`data = (n, p, ν, Λ)`, so they are chosen after `n, p, ν, Λ` and before the open set `Q`, the
field `b` (centered in `Q` with the constants `ν, Λ`), the ball `B_r(x₀) ⊂ Q`, the weak solution
`h ∈ W^{1,p}(B_r)` (with weak gradient `Dh`), `h₀ ∈ ℝ` and `0 < σ ≤ 1/4`. The oscillation is the
essential oscillation: `|h(x) - h(y)|` is bounded for a.e. `x` and a.e. `y` in `B_{σr}`, so the
statement holds for every representative of `h`.
-/

public section

open MeasureTheory
open scoped ContDiff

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

private theorem solution_signs {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {hb : IsCenteredField Q p hp hpn b}
    (hΛ : 0 ≤ Λ) (hS : Positive.StructureOn Q p ν Λ b)
    (hw : IsLocalWeakSolution Q p hp hpn b hb h .eq) :
    ∃ G, Positive.IsSubsolution Q p b h G ∧ Positive.IsSupersolution Q p b h G := by
  obtain ⟨G, hG, heq⟩ := hw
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
  exact ⟨G, ⟨by linarith, hG, fun φ hφ hc hs _ =>
    ⟨integrable_flux hflux hφ hc hs, (heq φ hφ hc hs).le⟩⟩,
    ⟨by linarith, hG, fun φ hφ hc hs _ =>
    ⟨integrable_flux hflux hφ hc hs, (heq φ hφ hc hs).ge⟩⟩⟩

private theorem posPart_average_le {n : ℕ} {x z : Fin n → ℝ} {r s D : ℝ}
    {v f : (Fin n → ℝ) → ℝ}
    (hs : 0 < s) (hsub : (euclidBall z s : Set (Fin n → ℝ)) ⊆ euclidBall x r)
    (hvol : volume.real (euclidBall x r : Set (Fin n → ℝ)) =
      D * volume.real (euclidBall z s : Set (Fin n → ℝ)))
    (hv : IntegrableOn (fun y => max (v y) 0) (euclidBall z s : Set (Fin n → ℝ)))
    (hf : IntegrableOn f (euclidBall x r : Set (Fin n → ℝ)))
    (hf0 : ∀ y, 0 ≤ f y) (hle : ∀ y, max (v y) 0 ≤ f y) :
    (⨍ y in (euclidBall z s : Set (Fin n → ℝ)), max (v y) 0) ≤
      D * ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), f y := by
  have hsV : 0 < volume.real (euclidBall z s : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos (volume_euclidBall_ne_zero z hs)
      (volume_euclidBall_ne_top z s)
  have hrV : 0 < volume.real (euclidBall x r : Set (Fin n → ℝ)) :=
    hsV.trans_le (measureReal_mono hsub (volume_euclidBall_ne_top x r))
  have hi := (integral_mono hv (hf.mono_set hsub) hle).trans
    (setIntegral_mono_set hf (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hsub))
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hscale : D * (volume.real (euclidBall x r : Set (Fin n → ℝ)))⁻¹ =
      (volume.real (euclidBall z s : Set (Fin n → ℝ)))⁻¹ := by
    field_simp
    exact hvol.symm
  rw [← mul_assoc, hscale]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hsV.le)

/-- `lem:local-reg#osc-from-mean`:
`osc_{B_{σr}} h ≤ c σ^β ⨍_{B_r} |h - h₀|` for a weak solution `h` on `B_r ⊂ Q`. -/
theorem lem_local_reg.osc_from_mean (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ c β : ℝ, 1 ≤ c ∧ 0 < β ∧ β < 1 ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b),
        ∀ (x₀ : Fin n → ℝ) (r : ℝ) (_hr : 0 < r)
          (hBQ : (euclidBall x₀ r : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
          (h : (Fin n → ℝ) → ℝ) (Dh : (Fin n → ℝ) → (Fin n → ℝ)),
          MemSobolev (euclidBall x₀ r) p (by linarith) h Dh →
          IsLocalWeakSolution (euclidBall x₀ r) p hp hpn b
            (IsCenteredField.mono hBQ ⟨ν, Λ, hb⟩) h .eq →
          ∀ (h₀ σ : ℝ), 0 < σ → σ ≤ 1 / 4 →
            ∀ᵐ x ∂volume.restrict (euclidBall x₀ (σ * r) : Set (Fin n → ℝ)),
              ∀ᵐ y ∂volume.restrict (euclidBall x₀ (σ * r) : Set (Fin n → ℝ)),
                |h x - h y| ≤
                  c * σ ^ β * ⨍ z in (euclidBall x₀ r : Set (Fin n → ℝ)), |h z - h₀| := by
  by_cases hdata : 0 < ν ∧ 1 ≤ Λ / ν
  · obtain ⟨C, β, hC, hβ0, hβ1, hosc⟩ :=
      Positive.exists_holderRep_osc_le n p (Λ / ν) ⟨hp, hpn⟩ hdata.2
    obtain ⟨K, hK, hmean⟩ := Positive.essSup_posPart_le_mean n p (Λ / ν) ⟨hp, hpn⟩ hdata.2
    let L : ℝ := K * (2 : ℝ) ^ n
    refine ⟨max 1 (C * (4 : ℝ) ^ β * (2 * L)), β, le_max_left _ _, hβ0, hβ1, ?_⟩
    intro Q b hb x r hr hBQ h Dh hh hw h₀ σ hσ hσ4
    let B := euclidBall x r
    have hS := structure_of_centered hb
    have hS' := structureOn_mono hS hBQ
    have hΛ : 0 ≤ Λ / ν * ν := mul_nonneg (by linarith [hdata.2]) hdata.1.le
    obtain ⟨G, hsub, hsup⟩ := solution_signs hΛ hS' hw
    obtain ⟨hfinite, hdecay, -⟩ := hosc Q b ν hdata.1 hS x r hr hBQ h G hsub hsup
    have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top x r)
    let f : (Fin n → ℝ) → ℝ := fun y => |h y - h₀|
    have hf : IntegrableOn f (B : Set (Fin n → ℝ)) :=
      ((hh.1.sub (memLp_const h₀)).integrable (by
        simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))).abs
    let M : ℝ := ⨍ y in (B : Set (Fin n → ℝ)), f y
    have hM : 0 ≤ M := average_nonneg (fun _ => abs_nonneg _)
    have hclosed : {y | len (y - x) ≤ 2 * (r / 4)} ⊆ (B : Set (Fin n → ℝ)) :=
      fun y hy => show len (y - x) < r from lt_of_le_of_lt hy (by linarith)
    have hhalf : 2 * (r / 4) = r / 2 := by ring
    have hvol : volume.real (B : Set (Fin n → ℝ)) =
        (2 : ℝ) ^ n * volume.real (euclidBall x (2 * (r / 4)) : Set (Fin n → ℝ)) := by
      rw [hhalf, volume_real_euclidBall x hr, volume_real_euclidBall x (half_pos hr),
        ← mul_assoc, ← mul_pow]
      congr 2
      ring
    have bound (b' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (v : (Fin n → ℝ) → ℝ) (G' : (Fin n → ℝ) → (Fin n → ℝ))
        (hS'' : Positive.StructureOn B p ν (Λ / ν * ν) b')
        (hv : Positive.IsSubsolution B p b' v G') (hf' : ∀ y, max (v y) 0 ≤ f y) :
        ∀ᵐ y ∂volume.restrict (euclidBall x (r / 4) : Set (Fin n → ℝ)), v y ≤ L * M := by
      obtain ⟨hi, hess⟩ := hmean B b' ν hdata.1 hS'' v G' hv x (r / 4) (by positivity) hclosed
      have hav := posPart_average_le (by positivity) (fun y hy => hclosed (show len (y - x) ≤ 2
          * (r / 4) from le_of_lt hy))
        hvol hi hf (fun _ => abs_nonneg _) hf'
      filter_upwards [ae_le_essSup (f := fun y => ((max (v y) 0 : ℝ) : EReal))
        (μ := volume.restrict (euclidBall x (r / 4) : Set (Fin n → ℝ)))] with y hy
      have hK0 : 0 ≤ K := by linarith
      have hmul := mul_le_mul_of_nonneg_left hav hK0
      exact (le_max_left _ _).trans ((EReal.coe_le_coe_iff.1 (hy.trans hess)).trans
        (by simpa only [L, M, mul_assoc] using hmul))
    have hu := bound b (fun y => h y - h₀) G hS'
      ⟨hsub.1, by simpa only [sub_eq_add_neg] using add_const_locJet hsub.2.1 (-h₀),
        hsub.2.2⟩
      (fun y => max_le (le_abs_self _) (abs_nonneg _))
    have hl := bound (conjugateField b) (fun y => -(h y - h₀)) (fun y => -G y)
      (structureOn_reflect hS')
      (isSubsolution_reflect (by simpa only [sub_eq_add_neg] using
        isSupersolution_add_const hsup (-h₀)))
      (fun y => max_le (neg_le_abs _) (abs_nonneg _))
    obtain ⟨⟨hsup_bot, hsup_top⟩, ⟨hinf_bot, hinf_top⟩⟩ :=
      hfinite (r / 4) (by positivity) (by linarith)
    have hU := (Positive.HD1_essSup_spec hsup_bot hsup_top).2 (h₀ + L * M) (by
      filter_upwards [hu] with y hy
      linarith)
    have hD := (Positive.HD1_essInf_spec hinf_bot hinf_top).2 (h₀ - L * M) (by
      filter_upwards [hl] with y hy
      linarith)
    have hσr : 0 < σ * r := mul_pos hσ hr
    have hσle : σ * r ≤ r / 4 := by nlinarith
    have hσlt : σ * r < r := hσle.trans_lt (by linarith)
    have hd := hdecay (σ * r) (r / 4) hσr hσle (by linarith)
    have hratio : σ * r / (r / 4) = 4 * σ := by field_simp
    rw [hratio, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hσ.le] at hd
    have hbnd := mul_le_mul_of_nonneg_left (sub_le_sub hU hD)
      (mul_nonneg (show 0 ≤ C by linarith) (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ)
          ≤ 4) β)
        (Real.rpow_nonneg hσ.le β)))
    have hcoef := mul_le_mul_of_nonneg_right
      (le_max_right 1 (C * (4 : ℝ) ^ β * (2 * L)))
      (mul_nonneg (Real.rpow_nonneg hσ.le β) hM)
    obtain ⟨⟨hSbot, hStop⟩, ⟨hIbot, hItop⟩⟩ := hfinite (σ * r) hσr hσlt
    have hupper := (Positive.HD1_essSup_spec hSbot hStop).1
    have hlower := (Positive.HD1_essInf_spec hIbot hItop).1
    filter_upwards [hupper, hlower] with y hyU hyD
    filter_upwards [hupper, hlower] with z hzU hzD
    have hosc_bound := hd.trans hbnd
    have he : C * ((4 : ℝ) ^ β * σ ^ β) * (h₀ + L * M - (h₀ - L * M)) =
        C * (4 : ℝ) ^ β * (2 * L) * (σ ^ β * M) := by ring
    rw [he] at hosc_bound
    rw [abs_le]
    constructor <;> nlinarith only [hyU, hyD, hzU, hzD, hosc_bound.trans hcoef]
  · refine ⟨1, 1 / 2, le_rfl, by norm_num, by norm_num, ?_⟩
    intro Q b hb
    exact (hdata ⟨hb.2.1, (one_le_div hb.2.1).2 (hb.2.2.1.trans hb.2.2.2.1)⟩).elim

end PLaplace.Paper

end
