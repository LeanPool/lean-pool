/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StepTemporal
public import LeanPool.SchrodingerPoissonConvergence.StepForce

/-! # Controlling the outgoing live step from the incoming energy -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset Filter LeanDirac Stage1Native.SharedAction
open scoped Topology
noncomputable section

namespace SpatialBound

theorem of_tsum {p : ℕ} {f : Profile CubicSite} {K : ℝ} (hK : 0 ≤ K)
    (hs : Summable (fun i => ‖f i‖ ^ p)) (h : (∑' i, ‖f i‖ ^ p) ≤ K ^ p) : SpatialBound p f K :=
  ⟨hK, fun s => (hs.sum_le_tsum s (fun _ _ => pow_nonneg (norm_nonneg _) _)).trans h⟩

theorem summable_power {p : ℕ} {f : Profile CubicSite} {K : ℝ} (h : SpatialBound p f K) :
    Summable (fun i => ‖f i‖ ^ p) :=
  summable_of_sum_le (fun _ => pow_nonneg (norm_nonneg _) _) h.2

end SpatialBound

private theorem unit_phase_bond (z : ℂ) (hz : ‖z‖ = 1) (a : Profile CubicSite) (i : CubicSite) :
    bondPair infiniteC19 (fun j => z * a j) (fun j => z * a j) i = bondPair infiniteC19 a a i := by
  rw [bondPair_self, bondPair_self]
  apply sum_congr rfl
  intro d _
  simp only [edgeDifference, ← mul_sub, norm_mul, hz, one_mul]

/-- Norms available at the middle layer from a single incoming link. -/
structure IncomingEnergyBounds (h eps : ℝ) (z : ℂ) (u v : ℕ → Profile CubicSite) (n : ℕ) (K : ℝ) :
  Prop where
  matterIncrement : SpatialBound 2 (fun i => u (n + 1) i - z * u n i) (2 * h * K)
  regulatorIncrement : SpatialBound 2 (fun i => v (n + 1) i - v n i) (2 * h * K)
  matterMiddle : SpatialBound 2 (u (n + 1)) (2 * K / eps)
  matterBonds : Summable (fun i => bondPair infiniteC19 (u (n + 1)) (u (n + 1)) i) ∧
    totalBondSq (u (n + 1)) ≤ (5 * K) ^ 2
  regulatorBonds : Summable (fun i => bondPair infiniteC19 (v (n + 1)) (v (n + 1)) i) ∧
    totalBondSq (v (n + 1)) ≤ (5 * K) ^ 2
  matterSixth : SpatialBound 6 (u (n + 1)) (15 * K)
  regulatorSixth : SpatialBound 6 (v (n + 1)) (15 * K)

/-- The incoming compensated energy supplies middle-layer spatial and
    time-increment norms. No bounds on the next layer are premises. -/
theorem incoming_energy_controls_middle (h eps : ℝ) (z : ℂ) (a b u v : ℕ → Profile CubicSite)
    (n : ℕ) {K : ℝ} (hh : 0 < h) (hstep : h ≤ 1 / 32) (he : 0 < eps) (he₁ : eps ≤ 1)
    (hz : ‖z‖ = 1) (hphase : 1 / 2 ≤ z.re) (hgap : 4 * h ≤ |z.im|) (hK : 0 ≤ K)
    (ha : ∀ j ∈ ({n, n + 1} : Finset ℕ), Summable (fun i => ‖a j i‖ ^ 3) ∧ (∑' i,
      ‖a j i‖ ^ 3) ≤ (eps / 4864) ^ 3)
    (hb : ∀ j ∈ ({n, n + 1} : Finset ℕ), ∀ i, ‖b j i + v j i‖ ≤ eps ^ 2 / 608)
    (hfar : ∀ j ∈ ({n, n + 1} : Finset ℕ), Tendsto (v j) cofinite (𝓝 0))
    (hfu : Tendsto (u (n + 1)) cofinite (𝓝 0))
    (hu : Summable (fun i => ‖u n i‖ ^ 2))
    (huB : Summable (fun i => bondPair infiniteC19 (u n) (u n) i))
    (hvB : Summable (fun i => bondPair infiniteC19 (v n) (v n) i))
    (hdu : Summable (fun i => ‖carrierMismatch u z n i‖ ^ 2))
    (hdv : Summable (fun i => ‖v (n + 1) i - v n i‖ ^ 2))
    (hE : coupledRelativeEnergy h eps z a b u v n ≤ K ^ 2) :
    IncomingEnergyBounds h eps z u v n K := by
  let P := ∑' i, ‖carrierMismatch u z n i‖ ^ 2
  let Q := ∑' i, ‖v (n + 1) i - v n i‖ ^ 2
  let Up := totalBondSq (u n)
  let Uc := totalBondSq (v n)
  let A := ∑' i, ‖u n i‖ ^ 2
  have hP : 0 ≤ P := tsum_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ Q := tsum_nonneg fun _ => sq_nonneg _
  have hp : 0 ≤ Up := tsum_nonneg (native_bond_energy_nonneg _)
  have hc : 0 ≤ Uc := tsum_nonneg (native_bond_energy_nonneg _)
  have ha₀ : 0 ≤ A := tsum_nonneg fun _ => sq_nonneg _
  have hre := (coupled_relative_energy_coercive h eps z hh hstep he he₁ hz hphase hgap
    a b u v n ha hb hfar hu huB hvB hdu hdv).trans hE
  change (1 / 4) * ((P + Q) / h ^ 2) + (1 / 8) * (Up + Uc) + eps ^ 2 * A ≤ K ^ 2 at hre
  have hvel : 0 ≤ (P + Q) / h ^ 2 := by positivity
  have hAmp : 0 ≤ eps ^ 2 * A := by positivity
  have hPQ : P + Q ≤ 4 * K ^ 2 * h ^ 2 := (div_le_iff₀ (sq_pos_of_pos hh)).mp (by linarith only
    [hre, hp, hc, hAmp])
  have hPl : P ≤ (2 * h * K) ^ 2 := by nlinarith only [hPQ, hQ]
  have hQl : Q ≤ (2 * h * K) ^ 2 := by nlinarith only [hPQ, hP]
  have hUp : Up ≤ 8 * K ^ 2 := by linarith only [hre, hc, hvel, hAmp]
  have hUc : Uc ≤ 8 * K ^ 2 := by linarith only [hre, hp, hvel, hAmp]
  have hAa : A ≤ (K / eps) ^ 2 := by
    rw [div_pow]
    exact (le_div_iff₀ (sq_pos_of_pos he)).mpr (by linarith only [hre, hp, hc, hvel])
  have hdp : SpatialBound 2 (fun i => u (n + 1) i - z * u n i) (2 * h * K) :=
    SpatialBound.of_tsum (by positivity) hdu hPl
  have hdc : SpatialBound 2 (fun i => v (n + 1) i - v n i) (2 * h * K) :=
    SpatialBound.of_tsum (by positivity) hdv hQl
  have hup0 := (SpatialBound.of_tsum (div_nonneg hK he.le) hu hAa).mul_const z
  have hup1 : SpatialBound 2 (u (n + 1)) (‖z‖ * (K / eps) + 2 * h * K) := by
    refine (hup0.add_sq hdp).of_site_norm_le ?_
    intro i
    change ‖u (n + 1) i‖ ≤ ‖z * u n i + (u (n + 1) i - z * u n i)‖
    rw [show z * u n i + (u (n + 1) i - z * u n i) = u (n + 1) i by ring]
  have hs : 2 * h * eps ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he₁ (show 0 ≤ 2 * h by positivity)
    linarith only [h, hstep]
  have huM : SpatialBound 2 (u (n + 1)) (2 * K / eps) := hup1.mono (by
    rw [hz, one_mul]
    apply (le_div_iff₀ he).mpr
    rw [add_mul, div_mul_cancel₀ _ he.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hs hK])
  have hphaseB : Summable (fun i => bondPair infiniteC19 (fun j => z * u n j) (fun j => z * u n j)
    i) := by
    simp_rw [unit_phase_bond z hz]
    exact huB
  have huN := bond_next_bound (fun i => z * u n i) (u (n + 1)) hphaseB hdu
  have hvN := bond_next_bound (v n) (v (n + 1)) hvB hdv
  have hOld (W D : ℝ) (hW : W ≤ 8 * K ^ 2) (hD : D ≤ (2 * h * K) ^ 2) :
      2 * (W + 96 * D) ≤ (5 * K) ^ 2 := by
    have hh₂ : h ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hh.le hstep 2
    have hhK := mul_le_mul_of_nonneg_right hh₂ (sq_nonneg K)
    nlinarith only [hhK, hW, hD, sq_nonneg K]
  have hUB : totalBondSq (u (n + 1)) ≤ (5 * K) ^ 2 := by
    refine huN.2.trans ?_
    unfold totalBondSq
    simp_rw [unit_phase_bond z hz]
    exact hOld Up P hUp hPl
  have hVB := hvN.2.trans (hOld Uc Q hUc hQl)
  refine ⟨hdp, hdc, huM, ⟨huN.1, hUB⟩, ⟨hvN.1, hVB⟩, ?_, ?_⟩
  · simpa only [show 3 * (5 * K) = 15 * K by ring] using
      sixth_bound_from_energy (show 0 ≤ 5 * K by positivity) hfu huN.1 hUB
  · simpa only [show 3 * (5 * K) = 15 * K by ring] using
      sixth_bound_from_energy (show 0 ≤ 5 * K by positivity) (hfar (n + 1) (by simp)) hvN.1 hVB

/-- The actual live recurrence uses the incoming-link bounds and the
    force inputs at its middle layer to bound the next increments and
    the next χ deviation pointwise. -/
theorem live_outgoing_from_incoming (h eps : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ) {K Fp Fc : ℝ} (hK : 0 ≤ K) :
    let live := polarizedHistory h p0 c0 p1 c1
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    IncomingEnergyBounds h eps z u v n K →
    SpatialBound 2 (matterErrorInput h live ref n) Fp → SpatialBound 2 (regulatorErrorInput h live
      ref n) Fc →
    SpatialBound 2 (fun i => u (n + 2) i - z * u (n + 1) i) (2 * h * K + h ^ 2 * (240 * K) + Fp) ∧
    SpatialBound 2 (fun i => v (n + 2) i - v (n + 1) i) (2 * h * K + h ^ 2 * (240 * K) + Fc) ∧
    (∀ i, ‖v (n + 2) i‖ ≤ 15 * K + (2 * h * K + h ^ 2 * (240 * K) + Fc)) := by
  intro live u v hin hp hc
  have hUp := bond_bound_from_energy (show 0 ≤ 5 * K by positivity) hin.matterBonds.1
    hin.matterBonds.2
  have hUc := bond_bound_from_energy (show 0 ≤ 5 * K by positivity) hin.regulatorBonds.1
    hin.regulatorBonds.2
  have ⟨hp', hc'⟩ := live_forward_increment_l2 h z mu carrier p0 c0 p1 c1 ref n
    hin.matterIncrement hin.regulatorIncrement hUp hUc hp hc
  rw [show 48 * (5 * K) = 240 * K by ring] at hp' hc'
  refine ⟨hp', hc', fun i => ?_⟩
  have he : v (n + 1) i + (v (n + 2) i - v (n + 1) i) = v (n + 2) i := by ring
  rw [← he]
  exact (norm_add_le _ _).trans (add_le_add (hin.regulatorSixth.site_le (by decide) i)
    (hc'.site_le (by decide) i))

private theorem leading_regulator_norm (p u : Profile CubicSite) {P U : ℝ}
    (hP : 0 ≤ P) (hp : ∀ i, ‖p i‖ ≤ P) (hu : ∀ i, ‖u i‖ ≤ P)
    (hU : SpatialBound 2 u U) :
    SpatialBound 2 (fun i => leadingRegulatorForce (p i) (u i)) (57 * P * U) := by
  refine (hU.scale_real (c := 57 * P) (by positivity)).of_site_norm_le ?_
  intro i
  have hd : (‖p i + u i‖ + ‖p i‖) ≤ 3 * P := by
    have h := norm_add_le (p i) (u i)
    linarith only [h, hp i, hu i]
  have he : |normSq (p i + u i) - normSq (p i)| ≤ (‖p i + u i‖ + ‖p i‖) * ‖u i‖ := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq,
      show ‖p i + u i‖ ^ 2 - ‖p i‖ ^ 2 = (‖p i + u i‖ - ‖p i‖) * (‖p i + u i‖ + ‖p i‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p i + u i‖ + ‖p i‖), mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (p i + u i) (p i)
  simp only [leadingRegulatorForce, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hP,
    show ‖(-19 : ℂ)‖ = 19 by norm_num]
  calc
    _ ≤ 19 * ((3 * P) * ‖u i‖) := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (by norm_num)
    _ = _ := by ring

/-- Bound the next live link using incoming energy and reference-only
    source and defect budgets. The norms of the actual outgoing forces
    are derived from the two native equations rather than assumed. -/
theorem live_outgoing_from_reference (h eps : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ) {K P A B Dp Dc : ℝ}
    (hh : 0 < h) (hK : 0 < K) (hKP : 15 * K ≤ P) (hP₁ : P ≤ 1) (hA : 0 < A) (hB : 0 < B) :
    let live := polarizedHistory h p0 c0 p1 c1
    let u := fun j i => (live j).1 i - (ref j).1 i
    let v := fun j i => (live j).2 i - (ref j).2 i
    let p := (ref (n + 1)).1
    let b := fun i => (ref (n + 1)).2 i - 19
    let S := 15 * K
    let U := 2 * K / eps
    let Jp := 2 * h * K + h ^ 2 * (240 * K) + h ^ 2 * (38 * (2 * P * U + A * S) +
      (22 * P * S + (11 * P ^ 2 * U + 3 * P * (A * S)) + Dp))
    let Jc := 2 * h * K + h ^ 2 * (240 * K) + h ^ 2 * (57 * P * U +
      (7 * P * S + (6 * P ^ 2 * U + P * (A * S)) + 20 * P ^ 2 * (B ^ 2 * S + S ^ 2 * S) + Dc))
    IncomingEnergyBounds h eps z u v n K →
    (∀ i, ‖p i‖ ≤ P) → (∀ i, ‖b i‖ ≤ P) → BondBound 3 p P → BondBound 3 b P →
    SpatialBound 3 (stencil infiniteC19 (fun i => (19 + b i) * p i)) P →
    SpatialBound 3 p A → SpatialBound 6 b B →
    Tendsto (u (n + 1)) cofinite (𝓝 0) → Tendsto (v (n + 1)) cofinite (𝓝 0) →
    SpatialBound 2 (fun i => matterStepDefect h ref n i / (h : ℂ) ^ 2) Dp →
    SpatialBound 2 (fun i => regulatorStepDefect h ref n i / (h : ℂ) ^ 2) Dc →
    SpatialBound 2 (fun i => u (n + 2) i - z * u (n + 1) i) Jp ∧
    SpatialBound 2 (fun i => v (n + 2) i - v (n + 1) i) Jc ∧ (∀ i, ‖v (n + 2) i‖ ≤ S + Jc) := by
  intro live u v p b S U Jp Jc hin hp hb hdp hdb harea hp₃ hb₆ hfu hfv hDp hDc
  have hS : 0 < S := by dsimp only [S]; positivity
  have hP : 0 < P := hS.trans_le hKP
  have h₁ : totalBondSq (u (n + 1)) ≤ (S / 3) ^ 2 := by
    rw [show S / 3 = 5 * K by dsimp only [S]; ring]
    exact hin.matterBonds.2
  have h₂ : totalBondSq (v (n + 1)) ≤ (S / 3) ^ 2 := by
    rw [show S / 3 = 5 * K by dsimp only [S]; ring]
    exact hin.regulatorBonds.2
  obtain ⟨hmat, hchi⟩ := live_middle_force_from_bonds h hh.ne' live ref n hP hP₁ hA hB hS hKP
    hp hb hdp hdb harea hp₃ hb₆ hin.matterMiddle hfu hfv hin.matterBonds.1 hin.regulatorBonds.1 h₁
      h₂ hDp hDc
  have hsu (i : CubicSite) : ‖u (n + 1) i‖ ≤ P := (hin.matterSixth.site_le (by decide) i).trans hKP
  have hsv (i : CubicSite) : ‖v (n + 1) i‖ ≤ P := (hin.regulatorSixth.site_le (by decide) i).trans
    hKP
  have hLp := leading_matter_spatial p b (u (n + 1)) (v (n + 1)) (show 0 ≤ 2 * P by positivity) hA
    hS
    (fun i => (norm_add_le _ _).trans (by linarith only [hb i, hsv i])) hp₃ hin.matterMiddle
      hin.regulatorSixth
  have hLc := leading_regulator_norm p (u (n + 1)) hP.le hp hsu hin.matterMiddle
  have hp' := ((hLp.add_sq hmat).scale_real (sq_nonneg h))
  have hc' := ((hLc.add_sq hchi).scale_real (sq_nonneg h))
  have he (x l : ℂ) : (↑(h ^ 2) : ℂ) * (l + (x / (h : ℂ) ^ 2 - l)) = x := by
    rw [show l + (x / (h : ℂ) ^ 2 - l) = x / (h : ℂ) ^ 2 by ring, ofReal_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh.ne'))]
  refine live_outgoing_from_incoming h eps z mu carrier p0 c0 p1 c1 ref n hK.le hin
    (hp'.of_site_norm_le ?_) (hc'.of_site_norm_le ?_)
  · intro i
    exact (congrArg norm (he (matterErrorInput h live ref n i)
      (leadingMatterForce (p i) (b i) (u (n + 1) i) (v (n + 1) i)))).ge
  · intro i
    exact (congrArg norm (he (regulatorErrorInput h live ref n i)
      (leadingRegulatorForce (p i) (u (n + 1) i)))).ge

end
end C19SchrodingerPoisson
