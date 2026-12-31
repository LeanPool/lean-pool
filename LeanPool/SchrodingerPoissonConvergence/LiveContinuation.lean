/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.CoupledCoercivity
public import LeanPool.SchrodingerPoissonConvergence.SlowBootstrap
public import LeanPool.SchrodingerPoissonConvergence.SlowHistory

/-! # Starting the compensated energy at the two prepared native layers -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex LeanGauge.Matter
noncomputable section

/-- The complete relative energy along one freely evolving native history. -/
def liveRelativeEnergy (h eps : ℝ) (z : ℂ) (live ref : History) (n : ℕ) : ℝ :=
  coupledRelativeEnergy h eps z (fun j => (ref j).1) (fun j i => (ref j).2 i - 19)
    (fun j i => (live j).1 i - (ref j).1 i) (fun j i => (live j).2 i - (ref j).2 i) n

/-- Exact agreement of both prepared layers makes every initial
    compensated energy term vanish, including the staggered charge. -/
theorem live_relative_energy_init (h eps : ℝ) (z : ℂ) (live ref : History)
    (h0 : live 0 = ref 0) (h1 : live 1 = ref 1) :
    liveRelativeEnergy h eps z live ref 0 = 0 := by
  have h0ψ : (live 0).1 = (ref 0).1 := congrArg Prod.fst h0
  have h0χ : (live 0).2 = (ref 0).2 := congrArg Prod.snd h0
  have h1ψ : (live 1).1 = (ref 1).1 := congrArg Prod.fst h1
  have h1χ : (live 1).2 = (ref 1).2 := congrArg Prod.snd h1
  simp only [liveRelativeEnergy, coupledRelativeEnergy, linkEnergy, bondPair, edgeDifference,
    carrierDensity, linkCharge, cross, leadingRelativePotential, realPair,
    Nat.zero_add, h0ψ, h0χ, h1ψ, h1χ, sub_self, mul_zero, star_zero, zero_re, zero_im,
    normSq_zero, zero_div, add_zero, Finset.sum_const_zero, tsum_zero]

/-- Continuation for the exact Poisson-prepared history. Only a local
    estimate on a step whose old energy is admissible is needed. The
    initial link is exactly zero, and no later energy cap is assumed.
    The local work estimate is an explicit pending analytic premise. -/
theorem poisson_prepared_from_local_work (h eps : ℝ) (z : ℂ)
    (s0 s1 : Finset Stage1Native.SharedAction.CubicSite) (p0 p1 : Profile
      Stage1Native.SharedAction.CubicSite)
    (ref : History) {c f T R : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hf : 0 ≤ f) (hsmall : c * (h * eps ^ 2) ≤ 1 / 2)
    (hT : (N : ℝ) * (h * eps ^ 2) ≤ T) (hbudget : (2 * f * T) * Real.exp (4 * c * T) ≤ R)
    (h0 : ref 0 = (p0, instantaneousRegulator s0 p0))
    (h1 : ref 1 = (p1, instantaneousRegulator s1 p1)) :
    let live := poissonPreparedHistory h s0 s1 p0 p1
    let E := liveRelativeEnergy h eps z live ref
    (∀ n < N, E n ≤ R → E (n + 1) - E n ≤ c * (h * eps ^ 2) * (E n + E (n + 1)) + (h * eps ^ 2) *
      f) →
    ∀ n ≤ N, E n ≤ (2 * f * ((n : ℝ) * (h * eps ^ 2))) * Real.exp (4 * c * ((n : ℝ) * (h * eps ^
      2))) ∧ E n ≤ R := by
  intro live E hwork n hn
  have hinit : E 0 = 0 := live_relative_energy_init h eps z live ref h0.symm h1.symm
  have hb : (E 0 + 2 * f * T) * Real.exp (4 * c * T) ≤ R := by
    simpa only [hinit, zero_add] using hbudget
  simpa only [hinit, zero_add] using
    slow_time_energy_bootstrap E (show 0 ≤ h * eps ^ 2 by positivity) hc hf hsmall hT
      (by simp only [hinit, le_rfl]) hb hwork n hn

/-- Poisson preparation determines χ from the density and leaves the
    relative Ψ launch phase free. Reversing the second matter layer
    leaves both prepared χ profiles identical but gives a leading-size
    carrier mismatch. This does not assert an instability of a
    carrier-matched launch. -/
theorem poisson_preparation_alone_allows_carrier_mismatch (h : ℝ) (z : ℂ)
    (hz : 0 ≤ z.re) (s : Finset Stage1Native.SharedAction.CubicSite)
    (p : Profile Stage1Native.SharedAction.CubicSite) (i : Stage1Native.SharedAction.CubicSite) :
    let live := poissonPreparedHistory h s s p (fun j => -p j)
    (live 0).2 = (live 1).2 ∧
      ‖p i‖ ≤ ‖carrierMismatch (fun n => (live n).1) z 0 i‖ := by
  have hr : instantaneousRegulator s p = instantaneousRegulator s (fun j => -p j) := by
    have hm : (fun j => normSq (-p j)) = fun j => normSq (p j) :=
      funext fun j => normSq_neg _
    unfold instantaneousRegulator
    rw [hm]
  refine ⟨hr, ?_⟩
  change ‖p i‖ ≤ ‖ - p i - z * p i‖
  rw [show -p i - z * p i = (-1 - z) * p i by ring, norm_mul]
  have hz₁ : 1 ≤ ‖(-1 : ℂ) - z‖ := by
    have he : ((-1 : ℂ) - z).re = -1 - z.re := by simp
    have hs : |(-1 : ℝ) - z.re| ≥ 1 := by
      have hn : (-1 : ℝ) - z.re ≤ 0 := by linarith only [hz]
      rw [abs_of_nonpos hn]
      linarith only [hz]
    exact hs.trans (by rw [← he]; exact Complex.abs_re_le_norm _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hz₁ (norm_nonneg _)

/-- Choosing the second matter layer with the canonical carrier phase
    gives zero launch mismatch and the same Poisson-prepared regulator. -/
theorem poisson_preparation_carrier_matched (h : ℝ) (z : ℂ) (hz : normSq z = 1)
    (s : Finset Stage1Native.SharedAction.CubicSite)
    (p : Profile Stage1Native.SharedAction.CubicSite) (i : Stage1Native.SharedAction.CubicSite) :
    let live := poissonPreparedHistory h s s p (fun j => z * p j)
    (live 0).2 = (live 1).2 ∧ carrierMismatch (fun n => (live n).1) z 0 i = 0 := by
  have hr : instantaneousRegulator s p = instantaneousRegulator s (fun j => z * p j) := by
    have hm : (fun j => normSq (z * p j)) = fun j => normSq (p j) := by
      funext j
      rw [normSq_mul, hz, one_mul]
    unfold instantaneousRegulator
    rw [hm]
  exact ⟨hr, sub_self _⟩

end
end C19SchrodingerPoisson
