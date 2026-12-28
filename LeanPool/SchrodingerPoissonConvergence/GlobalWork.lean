/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.LiveContinuation

/-! # Global work on the exact relative energy of the prepared history -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset LeanDirac Stage1Native.SharedAction
open LeanGauge.Matter (cross)
noncomputable section

private def linkCompensatedDensity (h : ℝ) (z : ℂ) (live ref : History) (n : ℕ)
    (i : CubicSite) : ℝ :=
  let P := fun j x => (live j).1 x - (ref j).1 x
  let C := fun j x => (live j).2 x - (ref j).2 x
  linkEnergy infiniteC19 h z (P n) (P (n + 1)) i +
  linkEnergy infiniteC19 h 1 (C n) (C (n + 1)) i +
  onsiteCompensator live ref n i + onsiteCompensator live ref (n + 1) i

/-- The non-flux work left after compensating the leading onsite
    interaction. Its first two terms retain the full native forces and
    reference defects, with only the centered leading pieces removed. -/
def compensatedWorkDensity (h : ℝ) (z : ℂ) (live ref : History) (n : ℕ) (i : CubicSite) : ℝ :=
  let P := fun j x => (live j).1 x - (ref j).1 x
  let C := fun j x => (live j).2 x - (ref j).2 x
  let A := fun j x => (ref j).1 x
  let B := fun j x => (ref j).2 x - 19
  let a := centeredAlignedMean z A n i
  let b := centeredAlignedMean 1 B n i
  let u := centeredAlignedMean z P n i
  let v := centeredAlignedMean 1 C n i
  let da := centeredAlignedIncrement z A n i
  let db := centeredAlignedIncrement 1 B n i
  let du := centeredAlignedIncrement z P n i
  let dv := centeredAlignedIncrement 1 C n i
  let Wψ := rotatingTest z (P n) (P (n + 1)) (P (n + 2)) i
  let Wχ := rotatingTest 1 (C n) (C (n + 1)) (C (n + 2)) i
  realPair Wψ (matterErrorInput h live ref n i / (h : ℂ) ^ 2 - leadingMatterForce a b u v) +
  realPair Wχ (regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 - leadingRegulatorForce a u) +
  realPair (Wψ - 2 * du) (leadingMatterForce a b u v) +
  2 * (19 * db.re * normSq u + 38 * v.re * realPair da u) +
  2 * (19 * ((db.re + dv.re) * normSq du + 2 * dv.re * realPair da du))

/-- Spatial integrability on a link. This keeps the summation step
    separate from the smallness estimates and does not require an L²
    regulator displacement. -/
structure RelativeLinkSummable (h : ℝ) (z : ℂ) (live ref : History) (n : ℕ) : Prop where
  matter : let P := fun j x => (live j).1 x - (ref j).1 x
    Summable (linkEnergy infiniteC19 h z (P n) (P (n + 1)))
  regulator : let C := fun j x => (live j).2 x - (ref j).2 x
    Summable (linkEnergy infiniteC19 h 1 (C n) (C (n + 1)))
  onsiteOld : Summable (onsiteCompensator live ref n)
  onsiteNext : Summable (onsiteCompensator live ref (n + 1))
  charge : let P := fun j x => (live j).1 x - (ref j).1 x
    Summable (linkCharge P n)

private theorem link_density_summable {h : ℝ} {z : ℂ} {live ref : History} {n : ℕ}
    (hs : RelativeLinkSummable h z live ref n) :
    Summable (linkCompensatedDensity h z live ref n) :=
  ((hs.matter.add hs.regulator).add hs.onsiteOld).add hs.onsiteNext

private theorem total_relative_from_density (h eps : ℝ) (z : ℂ) (live ref : History) (n : ℕ)
    (hs : RelativeLinkSummable h z live ref n) :
    liveRelativeEnergy h eps z live ref n = (∑' i, linkCompensatedDensity h z live ref n i) +
      (4 * eps ^ 2 / z.im) * ∑' i, linkCharge (fun j x => (live j).1 x - (ref j).1 x) n i := by
  let P := fun j x => (live j).1 x - (ref j).1 x
  let C := fun j x => (live j).2 x - (ref j).2 x
  let Eψ := linkEnergy infiniteC19 h z (P n) (P (n + 1))
  let Eχ := linkEnergy infiniteC19 h 1 (C n) (C (n + 1))
  let R₀ := onsiteCompensator live ref n
  let R₁ := onsiteCompensator live ref (n + 1)
  let Q := linkCharge P n
  change (∑' i, Eψ i) + (∑' i, Eχ i) + 4 * eps ^ 2 * (∑' i, Q i / z.im) +
      (∑' i, R₀ i) + (∑' i, R₁ i) =
    (∑' i, (Eψ i + Eχ i + R₀ i + R₁ i)) + (4 * eps ^ 2 / z.im) * (∑' i, Q i)
  have hψ : Summable Eψ := hs.matter
  have hχ : Summable Eχ := hs.regulator
  have h₀ : Summable R₀ := hs.onsiteOld
  have h₁ : Summable R₁ := hs.onsiteNext
  rw [((hψ.add hχ).add h₀).tsum_add h₁, (hψ.add hχ).tsum_add h₀, hψ.tsum_add hχ,
    tsum_div_const]
  ring

/-- The exact increment of the combined energy on the infinite lattice.
    All three free fluxes cancel. Only the local compensated work and the
    nonlinear charge input survive, on the same unrestricted live history. -/
theorem live_total_compensated_work (h eps : ℝ) (hh : h ≠ 0)
    (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ) :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j x => (live j).1 x - (ref j).1 x
    let C := fun j x => (live j).2 x - (ref j).2 x
    let Wψ := rotatingTest z (P n) (P (n + 1)) (P (n + 2))
    let Wχ := rotatingTest 1 (C n) (C (n + 1)) (C (n + 2))
    RelativeLinkSummable h z live ref n →
    RelativeLinkSummable h z live ref (n + 1) →
    Summable (fun e : CubicSite × C19Neighbor => pairFlux infiniteC19 Wψ (P (n + 1)) e.1 e.2) →
    Summable (fun e : CubicSite × C19Neighbor => pairFlux infiniteC19 Wχ (C (n + 1)) e.1 e.2) →
    Summable (fun e : CubicSite × C19Neighbor =>
      pairFlux infiniteC19 (fun j => I * P (n + 1) j) (P (n + 1)) e.1 e.2) →
    liveRelativeEnergy h eps z live ref (n + 1) - liveRelativeEnergy h eps z live ref n =
      (∑' i, compensatedWorkDensity h z live ref n i) +
      (4 * eps ^ 2 / z.im) * ∑' i, cross (P (n + 1) i) (matterErrorInput h live ref n i) := by
  intro live P C Wψ Wχ hold hnext hfψ hfχ hfQ
  let Fψ i := ∑ d : C19Neighbor, pairFlux infiniteC19 Wψ (P (n + 1)) i d
  let Fχ i := ∑ d : C19Neighbor, pairFlux infiniteC19 Wχ (C (n + 1)) i d
  let W := compensatedWorkDensity h z live ref n
  let E := linkCompensatedDensity h z live ref
  have hFψ : Summable Fψ := by simpa only [Fψ, tsum_fintype] using hfψ.prod
  have hFχ : Summable Fχ := by simpa only [Fχ, tsum_fintype] using hfχ.prod
  have hzeroψ : (∑' i, Fψ i) = 0 := total_pair_flux_zero infiniteC19 Wψ (P (n + 1)) hfψ
  have hzeroχ : (∑' i, Fχ i) = 0 := total_pair_flux_zero infiniteC19 Wχ (C (n + 1)) hfχ
  have hl (i : CubicSite) : E (n + 1) i - E n i = Fψ i + Fχ i + W i := by
    have hL := compensated_live_onsite_balance h hh z mu carrier p0 c0 p1 c1 ref n i
    -- Collect the compensated terms before summing the site balance.
    dsimp only [E, Fψ, Fχ, W, linkCompensatedDensity, compensatedWorkDensity, Wψ, Wχ, P, C, live]
    linarith only [hL]
  have hE₀ : Summable (E n) := link_density_summable hold
  have hE₁ : Summable (E (n + 1)) := link_density_summable hnext
  have hW : Summable W := by
    have hs := (hE₁.sub hE₀).sub (hFψ.add hFχ)
    convert hs using 1
    funext i
    rw [hl]
    ring
  have hlink : (∑' i, E (n + 1) i) - (∑' i, E n i) = ∑' i, W i := by
    rw [← hE₁.tsum_sub hE₀]
    simp_rw [hl]
    rw [(hFψ.add hFχ).tsum_add hW, hFψ.tsum_add hFχ, hzeroψ, hzeroχ, zero_add, zero_add]
  have hQ := live_total_relative_charge_step h p0 c0 p1 c1 ref n hold.charge hnext.charge hfQ
  rw [total_relative_from_density h eps z live ref (n + 1) hnext,
    total_relative_from_density h eps z live ref n hold]
  change ((∑' i, E (n + 1) i) + (4 * eps ^ 2 / z.im) * (∑' i, linkCharge P (n + 1) i)) -
    ((∑' i, E n i) + (4 * eps ^ 2 / z.im) * (∑' i, linkCharge P n i)) = _
  calc
    _ = ((∑' i, E (n + 1) i) - (∑' i, E n i)) +
      (4 * eps ^ 2 / z.im) * ((∑' i, linkCharge P (n + 1) i) - (∑' i, linkCharge P n i)) := by ring
    _ = _ := by rw [hlink, hQ]

/-- A residual-budget formulation of the initial-value stability problem.
    Prove the local budget only while the preceding link has admissible
    energy. All later bounds then follow from the two Poisson-prepared
    layers, without a hypothesis that the full history stays small. -/
theorem poisson_prepared_from_feedback_budget (h eps : ℝ) (z : ℂ) (mu : ℝ)
    (carrier : Carrier h z mu) (s0 s1 : Finset CubicSite) (p0 p1 : Profile CubicSite)
    (ref : History) {c f T R : ℝ} {N : ℕ}
    (hh : 0 < h) (hc : 0 ≤ c) (hf : 0 ≤ f) (hsmall : c * (h * eps ^ 2) ≤ 1 / 2)
    (hT : (N : ℝ) * (h * eps ^ 2) ≤ T) (hbudget : (2 * f * T) * Real.exp (4 * c * T) ≤ R)
    (h0 : ref 0 = (p0, instantaneousRegulator s0 p0))
    (h1 : ref 1 = (p1, instantaneousRegulator s1 p1)) :
    let live := poissonPreparedHistory h s0 s1 p0 p1
    let E := liveRelativeEnergy h eps z live ref
    let P := fun j x => (live j).1 x - (ref j).1 x
    let C := fun j x => (live j).2 x - (ref j).2 x
    (∀ n < N, E n ≤ R →
      let Wψ := rotatingTest z (P n) (P (n + 1)) (P (n + 2))
      let Wχ := rotatingTest 1 (C n) (C (n + 1)) (C (n + 2))
      let J := fun i => cross (P (n + 1) i) (matterErrorInput h live ref n i)
      RelativeLinkSummable h z live ref n ∧ RelativeLinkSummable h z live ref (n + 1) ∧
      Summable (fun e : CubicSite × C19Neighbor => pairFlux infiniteC19 Wψ (P (n + 1)) e.1 e.2) ∧
      Summable (fun e : CubicSite × C19Neighbor => pairFlux infiniteC19 Wχ (C (n + 1)) e.1 e.2) ∧
      Summable (fun e : CubicSite × C19Neighbor =>
        pairFlux infiniteC19 (fun j => I * P (n + 1) j) (P (n + 1)) e.1 e.2) ∧
      Summable (fun i => |compensatedWorkDensity h z live ref n i|) ∧
      Summable (fun i => |J i|) ∧
      (∑' i, |compensatedWorkDensity h z live ref n i|) + (4 * eps ^ 2/|z.im|) * (∑' i, |J i|) ≤
        c * (h * eps ^ 2) * (E n + E (n + 1)) + (h * eps ^ 2) * f) →
    ∀ n ≤ N, E n ≤ (2 * f * ((n : ℝ) * (h * eps ^ 2))) * Real.exp (4 * c * ((n : ℝ) * (h * eps ^
      2))) ∧ E n ≤ R := by
  intro live E P C hlocal
  apply poisson_prepared_from_local_work h eps z s0 s1 p0 p1 ref hh.le hc hf hsmall hT hbudget h0 h1
  intro n hn he
  obtain ⟨hold, hnext, hψ, hχ, hQ, hW, hJ, hb⟩ := hlocal n hn he
  let W := compensatedWorkDensity h z live ref n
  let J := fun i => cross (P (n + 1) i) (matterErrorInput h live ref n i)
  have hw : Summable W := Summable.of_norm (by simpa only [W, Real.norm_eq_abs] using hW)
  have hj : Summable J := Summable.of_norm (by simpa only [J, Real.norm_eq_abs] using hJ)
  have hWle := Summable.tsum_le_tsum (fun i => le_abs_self (W i)) hw hW
  have hJle : (4 * eps ^ 2 / z.im) * (∑' i, J i) ≤ (4 * eps ^ 2/|z.im|) * (∑' i, |J i|) := by
    have hjpt (i : CubicSite) : (4 * eps ^ 2 / z.im) * J i ≤ (4 * eps ^ 2/|z.im|) * |J i| :=
      (le_abs_self _).trans_eq (by
        rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * eps ^ 2)])
    have hs := Summable.tsum_le_tsum hjpt (hj.mul_left _) (hJ.mul_left _)
    simpa only [tsum_mul_left] using hs
  have hE : E (n + 1) - E n = (∑' i, W i) + (4 * eps ^ 2 / z.im) * (∑' i, J i) :=
    live_total_compensated_work h eps hh.ne' z mu carrier p0 (instantaneousRegulator s0 p0)
      p1 (instantaneousRegulator s1 p1) ref n hold hnext hψ hχ hQ
  rw [hE]
  exact (add_le_add hWle hJle).trans hb

end
end C19SchrodingerPoisson
