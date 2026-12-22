/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153PhysicalSpectra
/-! # Exact quadratic correction in the physical witness of (21) -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal Topology
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- The sum of the fast transition rates in the physical family. -/
def attemptRate (s : ℝ≥0) : ℝ := (s : ℝ) + ((s ^ 3 : ℝ≥0) : ℝ)

/-- The variance of one stationary fast Bernoulli bit. -/
def familyU (s : ℝ≥0) : ℝ := familyP s * (1 - familyP s)

/-- The printed differential variance constant in D.9. -/
def varianceDefect (s : ℝ≥0) : ℝ :=
  (1 - Real.exp (-2 * Real.pi)) / 8 -
    2 * familyU s * (1 - 4 * familyU s) * (1 - Real.exp (-attemptRate s))

/-- The principal slow root used in the local near-one expansion. -/
def slowRoot (z : ℂ) : ℂ := Complex.sqrt z

@[simp] theorem slowRoot_one : slowRoot 1 = 1 := Complex.sqrt_one

theorem slowRoot_sq (z : ℂ) : slowRoot z ^ 2 = z := by
  unfold slowRoot Complex.sqrt
  exact Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)

/-- The leading expression in the fast amplitude calculation. -/
def fastNumerator (p : ℝ) (z : ℂ) : ℂ := 1 + 4 * (p * (1 - p) : ℂ) * (z - 1)

/-- The quadratic coefficient of the slow correction amplitude near the Fourier origin. -/
def slowCoeff₂ (z : ℂ) : ℂ := (4 * slowRoot z * (slowRoot z + 1) ^ 2)⁻¹

/-- The quadratic coefficient of the fast correction amplitude near the Fourier origin. -/
def fastCoeff₂ (p : ℝ) (z : ℂ) : ℂ :=
  -2 * (p * (1 - p) : ℂ) * (1 - 4 * (p * (1 - p) : ℂ)) /
    (fastRoot p z * (fastNumerator p z + fastRoot p z))

theorem slowEta_factor {z : ℂ} (hw : slowRoot z ≠ 0) (hsum : slowRoot z + 1 ≠ 0) :
    slowEta z (slowRoot z) = (z - 1) ^ 2 * slowCoeff₂ z := by
  have h := slowRoot_sq z
  unfold slowEta slowCoeff₂
  generalize slowRoot z = w at hw hsum h ⊢
  -- Expose the same square root in both factors before replacing z by w².
  rw [← h]
  field_simp
  ring

/-- Exact factorization of the true fast spectral weight (D.6). -/
theorem fastEta_factor (p : ℝ) {z : ℂ} (hw : fastRoot p z ≠ 0)
    (hsum : fastNumerator p z + fastRoot p z ≠ 0) :
    fastEta p z (fastRoot p z) = (z - 1) ^ 2 * fastCoeff₂ p z := by
  let w := fastRoot p z
  let x := fastNumerator p z
  let u : ℂ := p * (1 - p)
  have hx : x ^ 2 - w ^ 2 = -4 * u * (1 - 4 * u) * (z - 1) ^ 2 := by
    dsimp only [x, w, u]
    rw [fastRoot_sq]
    unfold fastNumerator
    ring
  change (x / w - 1) / 2 = (z - 1) ^ 2 * (-2 * u * (1 - 4 * u) / (w * (x + w)))
  have hw₀ : w ≠ 0 := hw
  have hxw : x + w ≠ 0 := hsum
  calc
    _ = (x - w) / (2 * w) := by field_simp [hw₀]
    _ = ((x - w) * (x + w)) / ((2 * w) * (x + w)) := (mul_div_mul_right _ _ hxw).symm
    _ = (x ^ 2 - w ^ 2) / (2 * w * (x + w)) := by rw [sq_sub_sq, mul_comm (x + w) (x - w)]
    _ = _ := by rw [hx]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The spectral separation between the slow leading and secondary exponents. -/
def slowGap (z : ℂ) : ℂ := 2 * (Real.pi : ℂ) * slowRoot z

/-- The spectral separation between the fast leading and secondary exponents. -/
def fastGap (s : ℝ≥0) (z : ℂ) : ℂ := (attemptRate s : ℂ) * fastRoot (familyP s) z

/-- The sum of the leading slow and fast tilted exponents. -/
def jointLead (s : ℝ≥0) (z : ℂ) : ℂ :=
  slowLead (slowRoot z) + fastLead (attemptRate s) (fastRoot (familyP s) z)

/-- The time-dependent quadratic amplitude correction from the slow factor. -/
def slowCorrection (t : ℝ≥0) (z : ℂ) : ℂ :=
  slowCoeff₂ z * (1 - Complex.exp (-((t : ℝ) : ℂ) * slowGap z))

/-- The time-dependent quadratic amplitude correction from the fast factor. -/
def fastCorrection (s t : ℝ≥0) (z : ℂ) : ℂ :=
  fastCoeff₂ (familyP s) z * (1 - Complex.exp (-((t : ℝ) : ℂ) * fastGap s z))

/-- After factoring the dominant exponential, this is the coefficient of
(z−1)² in the literal physical two-factor observation. -/
def physicalCorrection (s t : ℝ≥0) (z : ℂ) : ℂ :=
  slowCorrection t z + fastCorrection s t z +
    (z - 1) ^ 2 * slowCorrection t z * fastCorrection s t z

private theorem spectral_factor (t L G η : ℂ) :
    (1 + η) * Complex.exp (t * L) - η * Complex.exp (t * (L - G)) =
      Complex.exp (t * L) * (1 + η * (1 - Complex.exp (-t * G))) := by
  have h : t * (L - G) = t * L + (-t * G) := by ring
  rw [h, Complex.exp_add]
  ring

/-- Exact normalized observation of the original joint process. The
nonzero denominators hold in an open neighborhood of z = 1. -/
theorem jointLaw_physical_normalized {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hsw : slowRoot z ≠ 0) (hsplus : slowRoot z + 1 ≠ 0)
    (hfw : fastRoot (familyP s) z ≠ 0)
    (hfplus : fastNumerator (familyP s) z + fastRoot (familyP s) z ≠ 0) :
    massFourier z hz (jointLaw s t) =
      Complex.exp ((t : ℝ) * jointLead s z) * (1 + (z - 1) ^ 2 * physicalCorrection s t z) := by
  have hslow := slowLaw_physical_spectra t hz hsw (slowRoot_sq z)
  have hfast := fastLaw_physical_spectra hs (pow_pos hs 3) t hz hfw (by
    simpa [familyP, mul_assoc] using fastRoot_sq (familyP s) z)
  change massFourier z hz (fastLaw s (s ^ 3) t) =
      (1 + fastEta (familyP s) z (fastRoot (familyP s) z)) *
        Complex.exp ((t : ℝ) * fastLead (attemptRate s) (fastRoot (familyP s) z)) -
      fastEta (familyP s) z (fastRoot (familyP s) z) *
        Complex.exp ((t : ℝ) *
          (fastLead (attemptRate s) (fastRoot (familyP s) z) - fastGap s z)) at hfast
  change massFourier z hz (slowLaw t) =
    (1 + slowEta z (slowRoot z)) * Complex.exp ((t : ℝ) * slowLead (slowRoot z)) -
      slowEta z (slowRoot z) *
        Complex.exp ((t : ℝ) * (slowLead (slowRoot z) - slowGap z)) at hslow
  have he : Complex.exp ((t : ℝ) * jointLead s z) =
      Complex.exp ((t : ℝ) * slowLead (slowRoot z)) *
        Complex.exp ((t : ℝ) * fastLead (attemptRate s) (fastRoot (familyP s) z)) := by
    rw [jointLead, mul_add, Complex.exp_add]
  rw [jointLaw, fourier_conv hz, hslow, hfast, spectral_factor, spectral_factor,
    slowEta_factor hsw hsplus, fastEta_factor (familyP s) hfw hfplus, he,
    physicalCorrection, slowCorrection, fastCorrection]
  ring

theorem slowRoot_continuousAt_one : ContinuousAt slowRoot 1 := by
  exact Complex.continuousAt_sqrt (.inl (by norm_num))

theorem fastRoot_continuousAt_one (p : ℝ) : ContinuousAt (fastRoot p) 1 := by
  let f : ℂ → ℂ := fun z ↦ 1 + 4 * (p * (1 - p) : ℂ) * (z ^ 2 - 1)
  have hf : ContinuousAt f 1 := by dsimp [f]; fun_prop
  have hg : ContinuousAt Complex.sqrt (f 1) := by
    have h : f 1 = 1 := by simp [f]
    rw [h]
    exact Complex.continuousAt_sqrt (.inl (by norm_num))
  exact hg.comp hf

theorem slowCoeff₂_continuousAt_one : ContinuousAt slowCoeff₂ 1 := by
  have hw := slowRoot_continuousAt_one
  unfold slowCoeff₂
  exact ((continuousAt_const.mul hw).mul ((hw.add continuousAt_const).pow 2)).inv₀ (by simp)

theorem fastCoeff₂_continuousAt_one (p : ℝ) : ContinuousAt (fastCoeff₂ p) 1 := by
  have hw := fastRoot_continuousAt_one p
  have hn : ContinuousAt (fastNumerator p) 1 := by unfold fastNumerator; fun_prop
  unfold fastCoeff₂
  exact continuousAt_const.div (hw.mul (hn.add hw)) (by simp [fastNumerator])

theorem physicalCorrection_continuousAt_one (s t : ℝ≥0) :
    ContinuousAt (physicalCorrection s t) 1 := by
  have hl : ContinuousAt (slowGap) 1 := continuousAt_const.mul slowRoot_continuousAt_one
  have hr : ContinuousAt (fastGap s) 1 := continuousAt_const.mul (fastRoot_continuousAt_one _)
  have hs : ContinuousAt (slowCorrection t) 1 :=
    slowCoeff₂_continuousAt_one.mul (continuousAt_const.sub (continuousAt_const.mul hl).cexp)
  have hf : ContinuousAt (fastCorrection s t) 1 :=
    (fastCoeff₂_continuousAt_one _).mul (continuousAt_const.sub (continuousAt_const.mul hr).cexp)
  unfold physicalCorrection
  exact (hs.add hf).add (((continuousAt_id.sub continuousAt_const).pow 2).mul hs |>.mul hf)

theorem physicalCorrection_one (s : ℝ≥0) :
    physicalCorrection s 1 1 = (varianceDefect s : ℂ) / 2 := by
  simp only [physicalCorrection, slowCorrection, fastCorrection, slowCoeff₂, fastCoeff₂, slowGap,
    fastGap, slowRoot_one, fastRoot_one, fastNumerator, sub_self,
      zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_mul, add_zero, NNReal.coe_one, Complex.ofReal_one, one_mul, mul_one, neg_mul,
    varianceDefect, familyU, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem spectral_domain_eventually (p : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 1,
      slowRoot z ≠ 0 ∧ slowRoot z + 1 ≠ 0 ∧
      fastRoot p z ≠ 0 ∧ fastNumerator p z + fastRoot p z ≠ 0 := by
  have hslow := slowRoot_continuousAt_one
  have hfast := fastRoot_continuousAt_one p
  have hnum : ContinuousAt (fastNumerator p) 1 := by unfold fastNumerator; fun_prop
  have h₁ : ∀ᶠ z in 𝓝 1, slowRoot z ≠ 0 :=
    hslow.eventually_ne (y := 0) (by simp)
  have h₂ : ∀ᶠ z in 𝓝 1, slowRoot z + 1 ≠ 0 :=
    (hslow.add (continuousAt_const (y := (1 : ℂ)))).eventually_ne (y := 0) (by norm_num)
  have h₃ : ∀ᶠ z in 𝓝 1, fastRoot p z ≠ 0 :=
    hfast.eventually_ne (y := 0) (by simp)
  have h₄ : ∀ᶠ z in 𝓝 1, fastNumerator p z + fastRoot p z ≠ 0 :=
    (hnum.add hfast).eventually_ne (y := 0) (by norm_num [fastNumerator])
  exact h₁.and (h₂.and (h₃.and h₄))

/-- Exact local quadratic limit of the normalized physical time-one
Fourier observation, through nontrivial points of the original unit circle. -/
theorem actual_timeOne_quadratic_defect {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun z : {w : ℂ // ‖w‖ = 1} ↦
      (massFourier z.val z.property (jointLaw s 1) * Complex.exp (-jointLead s z.val) - 1) /
        (z.val - 1) ^ 2)
      (𝓝[≠] (⟨1, norm_one⟩ : {w : ℂ // ‖w‖ = 1})) (𝓝 ((varianceDefect s : ℂ) / 2)) := by
  let x : {w : ℂ // ‖w‖ = 1} := ⟨1, norm_one⟩
  have hm : Tendsto (fun z : {w : ℂ // ‖w‖ = 1} ↦ z.val) (𝓝[≠] x) (𝓝 1) :=
    continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq := ((physicalCorrection_continuousAt_one s 1).tendsto.comp hm)
  rw [physicalCorrection_one] at hq
  apply hq.congr'
  filter_upwards [hm.eventually (spectral_domain_eventually (familyP s)),
    self_mem_nhdsWithin (a := x) (s := {x}ᶜ)] with z hz hz₀
  rcases hz with ⟨ha, hb, hc, hd⟩
  have hne : z.val - 1 ≠ 0 := by
    intro h
    apply hz₀
    exact Set.mem_singleton_iff.mpr (Subtype.ext (sub_eq_zero.mp h))
  rw [jointLaw_physical_normalized hs 1 z.property ha hb hc hd]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]
  rw [mul_comm (Complex.exp (jointLead s z.val)), mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero _ hne)]
  rfl

end C153.SharpWitness
