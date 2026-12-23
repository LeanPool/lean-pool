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
import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import LeanPool.SolaUnique.Library.Positive.LocalBound.Mean
import LeanPool.SolaUnique.Library.Positive.LocalBound.Energy
import LeanPool.SolaUnique.Library.Common.Potential.Supersolution
import LeanPool.SolaUnique.Library.Common.Potential.SmoothCutoff
import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct

/-!
# Interior gradient estimate with an `L¹` mean (`lem:local-reg#gradient-from-mean`)

In the paper: the second estimate of (l2) in `lem:local-reg`, taken over word for
word from `PLaplace.Paper.lem_local_reg`. The constant `c ≥ 1` depends only on
`data = (n, p, ν, Λ)`, so it is chosen after `n, p, ν, Λ` and before the open set `Q`, the field
`b` (centered in `Q` with the constants `ν, Λ`), the ball `B_r(x₀) ⊂ Q`, the weak solution
`h ∈ W^{1,p}(B_r)` with weak gradient `Dh`, and `h₀ ∈ ℝ`. The parameter `σ` of (l2) belongs to the
oscillation estimate only and does not enter. The average of `|Dh|^p` over `B_{r/2}` is finite
because `Dh ∈ L^p(B_r)`.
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

private theorem ae_le_on_inner_ball {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    {v : (Fin n → ℝ) → ℝ} {M : ℝ}
    (hlocal : ∀ z, len (z - x) ≤ 3 * r / 4 →
      ∀ᵐ y ∂volume.restrict (euclidBall z (r / 16) : Set (Fin n → ℝ)), v y ≤ M) :
    ∀ᵐ y ∂volume.restrict (euclidBall x (3 * r / 4) : Set (Fin n → ℝ)), v y ≤ M := by
  obtain ⟨T, hT, hcover⟩ := (isCompact_euclidClosedBall x (3 * r / 4)).elim_nhds_subcover
    (fun z => (euclidBall z (r / 16) : Set (Fin n → ℝ)))
    (fun z _ => (euclidBall z (r / 16)).isOpen.mem_nhds (mem_euclidBall_self z (by positivity)))
  have hae : ∀ᵐ y ∂volume.restrict (⋃ z ∈ T, (euclidBall z (r / 16) : Set (Fin n → ℝ))),
      v y ≤ M := by
    rw [ae_restrict_biUnion_finset_iff]
    exact fun z hz => hlocal z (hT z hz)
  exact ae_restrict_of_ae_restrict_of_subset
    (fun y hy => hcover (show len (y - x) ≤ 3 * r / 4 from le_of_lt hy)) hae

private theorem gradient_zero_on_level {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 1 ≤ p} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolevLoc B p hp v G) :
    ∀ᵐ y ∂volume.restrict (B : Set (Fin n → ℝ)), v y = 0 → G y = 0 := by
  have hj := memSobolevLoc_sub hp (posPart_locJet hp hv 0)
    (posPart_locJet hp (memSobolevLoc_neg hv) 0)
  have he : (fun y => max (v y - 0) 0 - max (-v y - 0) 0) = v := by
    funext y
    simp only [sub_zero]
    rcases le_total 0 (v y) with hy | hy
    · rw [max_eq_left hy, max_eq_right (by linarith : -v y ≤ 0), sub_zero]
    · rw [max_eq_right hy, max_eq_left (by linarith : 0 ≤ -v y)]
      simp
  rw [he] at hj
  filter_upwards [weakGradient_ae_eq_of_memLpLoc hv hj] with y hy hzero
  simpa [hzero] using hy

/-- `lem:local-reg#gradient-from-mean`:
`r (⨍_{B_{r/2}} |Dh|^p)^{1/p} ≤ c ⨍_{B_r} |h - h₀|` for a weak solution `h` on `B_r ⊂ Q`. -/
theorem lem_local_reg.gradient_from_mean (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b),
        ∀ (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
          (hBQ : (euclidBall x₀ r : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)))
          (h : (Fin n → ℝ) → ℝ) (Dh : (Fin n → ℝ) → (Fin n → ℝ)),
          MemSobolev (euclidBall x₀ r) p (by linarith) h Dh →
          IsLocalWeakSolution (euclidBall x₀ r) p hp hpn b
            (IsCenteredField.mono hBQ ⟨ν, Λ, hb⟩) h .eq →
          ∀ h₀ : ℝ,
            r * (⨍ z in (euclidBall x₀ (r / 2) : Set (Fin n → ℝ)), len (Dh z) ^ p) ^ (1 / p) ≤
              c * ⨍ z in (euclidBall x₀ r : Set (Fin n → ℝ)), |h z - h₀| := by
  by_cases hdata : 0 < ν ∧ 1 ≤ Λ / ν
  · have hp0 : 0 < p := by linarith
    have hp1 : 1 ≤ p := by linarith
    obtain ⟨K, hK, hmean⟩ := Positive.essSup_posPart_le_mean n p (Λ / ν) ⟨hp, hpn⟩ hdata.2
    obtain ⟨A, hA, henergy⟩ := Positive.upperLevel_energy_le n p (Λ / ν) ⟨hp, hpn⟩ hdata.2
    obtain ⟨N, hN, hcut⟩ := exists_cutoff n
    let L : ℝ := K * (8 : ℝ) ^ n
    let P : ℝ := 2 * A * (2 : ℝ) ^ n
    have hL : 0 ≤ L := mul_nonneg (by linarith) (by positivity)
    have hP : 0 ≤ P := by dsimp [P]; positivity
    refine ⟨max 1 (P ^ (1 / p) * (8 * N * L)), le_max_left _ _, ?_⟩
    intro Q b hb x r hr hBQ h Dh hh hw h₀
    let B := euclidBall x r
    let S := euclidBall x (3 * r / 4)
    let T := euclidBall x (r / 2)
    let μ := volume.restrict (B : Set (Fin n → ℝ))
    have hS := structureOn_mono (structure_of_centered hb) hBQ
    have hΛ : 0 ≤ Λ / ν * ν := mul_nonneg (by linarith [hdata.2]) hdata.1.le
    obtain ⟨G, hsub, hsup⟩ := solution_signs hΛ hS hw
    let v : (Fin n → ℝ) → ℝ := fun y => h y - h₀
    have hsubpos : Positive.IsSubsolution B p b v G :=
      ⟨hsub.1, by simpa only [v, sub_eq_add_neg] using add_const_locJet hsub.2.1 (-h₀),
        hsub.2.2⟩
    have hsubneg : Positive.IsSubsolution B p (conjugateField b) (fun y => -v y) (fun y => -G y) :=
      isSubsolution_reflect (by simpa only [v, sub_eq_add_neg] using
        isSupersolution_add_const hsup (-h₀))
    have hSneg : Positive.StructureOn B p ν (Λ / ν * ν) (conjugateField b) :=
      structureOn_reflect hS
    have hDh : MemSobolevLoc B p hp1 h Dh :=
      ⟨fun V _ hV => hh.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
       fun V _ hV => hh.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
       hh.2.2⟩
    have hGD : G =ᵐ[μ] Dh := weakGradient_ae_eq_of_memLpLoc hsub.2.1 hDh
    have hG : MemLp G (ENNReal.ofReal p) μ := hh.2.1.ae_eq hGD.symm
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
      (volume_euclidBall_ne_top x r)
    have hv : MemLp v (ENNReal.ofReal p) μ := hh.1.sub (memLp_const h₀)
    let M : ℝ := ⨍ y in (B : Set (Fin n → ℝ)), |v y|
    have hM : 0 ≤ M := average_nonneg (fun _ => abs_nonneg _)
    have habs : IntegrableOn (fun y => |v y|) (B : Set (Fin n → ℝ)) :=
      (hv.integrable (by simpa using ENNReal.ofReal_le_ofReal hp1)).abs
    -- Every ball of radius r/16 centered in the closed 3r/4 ball has its double inside B.
    have bound (b' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (w : (Fin n → ℝ) → ℝ) (G' : (Fin n → ℝ) → (Fin n → ℝ))
        (hS' : Positive.StructureOn B p ν (Λ / ν * ν) b')
        (hw' : Positive.IsSubsolution B p b' w G') (hwabs : ∀ y, max (w y) 0 ≤ |v y|) :
        ∀ᵐ y ∂volume.restrict (S : Set (Fin n → ℝ)), w y ≤ L * M := by
      apply ae_le_on_inner_ball x hr
      intro z hz
      have hclosed : {y | len (y - z) ≤ 2 * (r / 16)} ⊆ (B : Set (Fin n → ℝ)) := by
        intro y hy
        have hy' : len (y - z) ≤ 2 * (r / 16) := hy
        change len (y - x) < r
        linarith [len_sub_le y z x]
      obtain ⟨hi, hess⟩ := hmean B b' ν hdata.1 hS' w G' hw' z (r / 16) (by positivity) hclosed
      have hvol : volume.real (B : Set (Fin n → ℝ)) =
          (8 : ℝ) ^ n * volume.real (euclidBall z (2 * (r / 16)) : Set (Fin n → ℝ)) := by
        rw [volume_real_euclidBall x hr, volume_real_euclidBall z (by positivity),
          ← mul_assoc, ← mul_pow]
        congr 2
        ring
      have hav := posPart_average_le (by positivity)
        (fun y hy => hclosed (show len (y - z) ≤ 2 * (r / 16) from le_of_lt hy))
        hvol hi habs (fun _ => abs_nonneg _) hwabs
      filter_upwards [ae_le_essSup (f := fun y => ((max (w y) 0 : ℝ) : EReal))
        (μ := volume.restrict (euclidBall z (r / 16) : Set (Fin n → ℝ)))] with y hy
      have hK0 : 0 ≤ K := by linarith
      have hab := mul_le_mul_of_nonneg_left hav hK0
      exact (le_max_left _ _).trans ((EReal.coe_le_coe_iff.1 (hy.trans hess)).trans
        (by simpa only [L, M, mul_assoc] using hab))
    have hvpos := bound b v G hS hsubpos (fun y => max_le (le_abs_self _) (abs_nonneg _))
    have hvneg := bound (conjugateField b) (fun y => -v y) (fun y => -G y) hSneg hsubneg
      (fun y => max_le (neg_le_abs _) (abs_nonneg _))
    obtain ⟨η, hη, hηc, hηsupp, hη0, hη1, hηeq, hηD⟩ :=
      hcut x (r / 2) (5 * r / 8) (by positivity) (by linarith)
    have hηS : tsupport η ⊆ (S : Set (Fin n → ℝ)) :=
      fun y hy => show len (y - x) < 3 * r / 4 from lt_of_le_of_lt (hηsupp hy) (by linarith)
    have hηB : tsupport η ⊆ (B : Set (Fin n → ℝ)) :=
      hηS.trans (euclidBall_mono x (by linarith))
    let Dη : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => fderiv ℝ η y (Pi.single i 1)
    let J : ℝ := 8 * N / r
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hDle : ∀ y, len (Dη y) ≤ J := by
      intro y
      have he : N / (5 * r / 8 - r / 2) = J := by dsimp [J]; field_simp; ring
      exact (hηD y).trans_eq he
    have hDzero : ∀ y ∉ (S : Set (Fin n → ℝ)), Dη y = 0 := by
      intro y hy
      have hy' : y ∉ tsupport (fderiv ℝ η) :=
        fun hmem => hy (hηS (tsupport_fderiv_subset ℝ hmem))
      funext i
      simp [Dη, image_eq_zero_of_notMem_tsupport hy']
    have hDcont : Continuous fun y => len (Dη y) ^ p :=
      (continuous_len.comp (continuous_pi fun i =>
        (hη.continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
        fun _ => Or.inr hp0.le
    have hpenn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hpower {g : (Fin n → ℝ) → ℝ} (hg : MemLp g (ENNReal.ofReal p) μ)
        (hg0 : ∀ y, 0 ≤ g y) : Integrable (fun y => g y ^ p) μ := by
      have hi := hg.integrable_norm_rpow hpenn ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at hi
      simpa only [Real.norm_of_nonneg (hg0 _)] using hi
    have hbound0 : 0 ≤ L * M := mul_nonneg hL hM
    let E : ℝ := (L * M) ^ p * J ^ p * volume.real (B : Set (Fin n → ℝ))
    -- On the cutoff support each upper truncation is bounded by the same L¹ mean.
    have rhs (w : (Fin n → ℝ) → ℝ) (hwLp : MemLp w (ENNReal.ofReal p) μ)
        (hwbd : ∀ᵐ y ∂volume.restrict (S : Set (Fin n → ℝ)), w y ≤ L * M) :
        (∫ y in (B : Set (Fin n → ℝ)), max (w y - 0) 0 ^ p * len (Dη y) ^ p) ≤ E := by
      have hpos : MemLp (fun y => max (w y) 0) (ENNReal.ofReal p) μ := by
        refine hwLp.norm.mono'
          ((hwLp.aestronglyMeasurable.aemeasurable.max aemeasurable_const).aestronglyMeasurable) ?_
        exact Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          exact max_le (le_abs_self _) (abs_nonneg _)
      have hi : Integrable (fun y => max (w y) 0 ^ p * len (Dη y) ^ p) μ :=
        Integrable.mul_bdd (c := J ^ p) (hpower hpos (fun _ => le_max_right _ _))
          hDcont.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (len_nonneg _) _)]
            exact Real.rpow_le_rpow (len_nonneg _) (hDle y) hp0.le)
      have hae : ∀ᵐ y ∂μ, max (w y) 0 ^ p * len (Dη y) ^ p ≤ (L * M) ^ p * J ^ p := by
        have hb' := (ae_restrict_iff' S.isOpen.measurableSet).1 hwbd
        filter_upwards [ae_restrict_of_ae hb'] with y hy
        by_cases hyS : y ∈ (S : Set (Fin n → ℝ))
        · exact mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) (max_le (hy hyS) hbound0) hp0.le)
            (Real.rpow_le_rpow (len_nonneg _) (hDle y) hp0.le)
            (Real.rpow_nonneg (len_nonneg _) _) (Real.rpow_nonneg hbound0 _)
        · rw [hDzero y hyS, len_zero, Real.zero_rpow hp0.ne', mul_zero]
          exact mul_nonneg (Real.rpow_nonneg hbound0 _) (Real.rpow_nonneg hJ _)
      have hle := integral_mono_ae hi (integrable_const ((L * M) ^ p * J ^ p)) hae
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at hle
      simpa only [sub_zero, E] using hle
    have hEpos := (henergy B b ν hdata.1 hS v G hsubpos 0 η hη hηc hηB hη0).trans
      (mul_le_mul_of_nonneg_left (rhs v hv hvpos) hA.le)
    have hEneg := (henergy B (conjugateField b) ν hdata.1 hSneg _ _ hsubneg 0 η hη hηc hηB
        hη0).trans
      (mul_le_mul_of_nonneg_left (rhs _ hv.neg hvneg) hA.le)
    let Gpos : (Fin n → ℝ) → (Fin n → ℝ) := fun y => if 0 < v y then G y else 0
    let Gneg : (Fin n → ℝ) → (Fin n → ℝ) := fun y => if 0 < -v y then -G y else 0
    have iweighted (G' : (Fin n → ℝ) → (Fin n → ℝ))
        (hm : AEStronglyMeasurable G' μ) (hl : ∀ y, len (G' y) ≤ len (G y)) :
        Integrable (fun y => η y ^ p * len (G' y) ^ p) μ := by
      refine (hpower (memLp_len hG) (fun _ => len_nonneg _)).mono' ?_ ?_
      · exact (((hη.continuous.aemeasurable.pow_const p).mul
          ((continuous_len.aemeasurable.comp_aemeasurable hm.aemeasurable).pow_const
              p))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hη0 y) _)
            (Real.rpow_nonneg (len_nonneg _) _))]
          calc
            η y ^ p * len (G' y) ^ p ≤ 1 * len (G y) ^ p :=
              mul_le_mul (by simpa using Real.rpow_le_rpow (hη0 y) (hη1 y) hp0.le)
                (Real.rpow_le_rpow (len_nonneg _) (hl y) hp0.le)
                (Real.rpow_nonneg (len_nonneg _) _) zero_le_one
            _ = len (G y) ^ p := one_mul _
    have hGpos : AEStronglyMeasurable Gpos μ :=
      hG.aestronglyMeasurable.indicator₀ (s := {y | 0 < v y})
        (nullMeasurableSet_lt aemeasurable_const hv.aestronglyMeasurable.aemeasurable)
    have hGneg : AEStronglyMeasurable Gneg μ :=
      hG.aestronglyMeasurable.neg.indicator₀ (s := {y | 0 < -v y})
        (nullMeasurableSet_lt aemeasurable_const hv.neg.aestronglyMeasurable.aemeasurable)
    have hipos := iweighted Gpos hGpos
      (fun y => by dsimp [Gpos]; split_ifs <;> simp [len_zero, len_nonneg])
    have hineg := iweighted Gneg hGneg
      (fun y => by dsimp [Gneg]; split_ifs <;> simp [len_zero, len_neg, len_nonneg])
    have hsplit : (fun y => η y ^ p * len (G y) ^ p) =ᵐ[μ]
        fun y => η y ^ p * len (Gpos y) ^ p + η y ^ p * len (Gneg y) ^ p := by
      filter_upwards [gradient_zero_on_level hsubpos.2.1] with y hy
      rcases lt_trichotomy 0 (v y) with hpos | hzero | hneg
      · simp [Gpos, Gneg, hpos, not_lt.2 hpos.le, len_zero, Real.zero_rpow hp0.ne']
      · simp [Gpos, Gneg, ← hzero, hy hzero.symm, len_zero, Real.zero_rpow hp0.ne']
      · simp [Gpos, Gneg, not_lt.2 hneg.le, hneg, len_zero, len_neg,
          Real.zero_rpow hp0.ne']
    have hiG : Integrable (fun y => η y ^ p * len (G y) ^ p) μ :=
      (hipos.add hineg).congr hsplit.symm
    have hTB : (T : Set (Fin n → ℝ)) ⊆ B := euclidBall_mono x (by linarith)
    have hleft : (∫ y in (T : Set (Fin n → ℝ)), len (Dh y) ^ p) ≤ 2 * A * E := by
      calc
        (∫ y in (T : Set (Fin n → ℝ)), len (Dh y) ^ p) =
            ∫ y in (T : Set (Fin n → ℝ)), len (G y) ^ p :=
          integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hTB hGD).mono
            fun y hy => by simp only [hy])
        _ = ∫ y in (T : Set (Fin n → ℝ)), η y ^ p * len (G y) ^ p := by
          apply setIntegral_congr_fun T.isOpen.measurableSet
          intro y hy
          change len (G y) ^ p = η y ^ p * len (G y) ^ p
          rw [hηeq y (le_of_lt (show len (y - x) < r / 2 from hy)), Real.one_rpow, one_mul]
        _ ≤ ∫ y in (B : Set (Fin n → ℝ)), η y ^ p * len (G y) ^ p :=
          setIntegral_mono_set hiG (Filter.Eventually.of_forall fun y =>
            mul_nonneg (Real.rpow_nonneg (hη0 y) _) (Real.rpow_nonneg (len_nonneg _) _))
            (Filter.Eventually.of_forall hTB)
        _ ≤ 2 * A * E := by
          rw [integral_congr_ae hsplit, integral_add hipos hineg]
          exact (add_le_add hEpos hEneg).trans_eq (by ring)
    have hvol : volume.real (B : Set (Fin n → ℝ)) =
        (2 : ℝ) ^ n * volume.real (T : Set (Fin n → ℝ)) := by
      rw [volume_real_euclidBall x hr, volume_real_euclidBall x (half_pos hr),
        ← mul_assoc, ← mul_pow]
      congr 2
      ring
    have hTpos : 0 < volume.real (T : Set (Fin n → ℝ)) :=
      ENNReal.toReal_pos (volume_euclidBall_ne_zero x (half_pos hr))
        (volume_euclidBall_ne_top x (r / 2))
    let U : ℝ := ⨍ y in (T : Set (Fin n → ℝ)), len (Dh y) ^ p
    have hU : 0 ≤ U := average_nonneg (fun _ => Real.rpow_nonneg (len_nonneg _) _)
    have havg : U ≤ P * ((L * M) * J) ^ p := by
      dsimp only [U]
      rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hTpos]
      rw [Real.mul_rpow hbound0 hJ]
      calc
        _ ≤ 2 * A * E := hleft
        _ = _ := by dsimp only [P, E]; rw [hvol]; ring
    have hroot := Real.rpow_le_rpow hU havg (show 0 ≤ 1 / p by positivity)
    rw [Real.mul_rpow hP (Real.rpow_nonneg (mul_nonneg hbound0 hJ) _),
      one_div, Real.rpow_rpow_inv (mul_nonneg hbound0 hJ) hp0.ne'] at hroot
    change r * U ^ (1 / p) ≤ max 1 (P ^ (1 / p) * (8 * N * L)) * M
    have hscale : r * (P ^ (1 / p) * ((L * M) * J)) =
        (P ^ (1 / p) * (8 * N * L)) * M := by dsimp only [J]; field_simp
    calc
      _ ≤ r * (P ^ (1 / p) * ((L * M) * J)) :=
        mul_le_mul_of_nonneg_left (by simpa only [one_div] using hroot) hr.le
      _ = _ := hscale
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM
  · refine ⟨1, le_rfl, ?_⟩
    intro Q b hb
    exact (hdata ⟨hb.2.1, (one_le_div hb.2.1).2 (hb.2.2.1.trans hb.2.2.2.1)⟩).elim

end PLaplace.Paper

end
