/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ReferenceDipole
public import LeanPool.SchrodingerPoissonConvergence.IncomingEnergy

/-! # A nonzero localized reference with uniform absolute defect budgets -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Finset Filter LeanDirac Stage1Native.SharedAction
open scoped Topology
noncomputable section

namespace SpatialBound

theorem third_of_sq {f : Profile CubicSite} {M : ℝ} (hf : SpatialBound 2 f M) :
    SpatialBound 3 f M := by
  refine ⟨hf.1, fun s => ?_⟩
  calc
    _ ≤ ∑ i ∈ s, M * ‖f i‖ ^ 2 := sum_le_sum fun i _ => by
      rw [show ‖f i‖ ^ 3 = ‖f i‖ * ‖f i‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (hf.site_le (by decide) i) (sq_nonneg _)
    _ ≤ M ^ 3 := by
      rw [← mul_sum, show M ^ 3 = M * M ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (hf.2 s) hf.1

theorem bonds_of_sq {f : Profile CubicSite} {M : ℝ} (hf : SpatialBound 2 f M) :
    BondBound 2 f (2 * M) := by
  intro d
  simpa only [edgeDifference, two_mul] using (hf.neighbor d).sub_sq hf

theorem stencil_of_sq {f : Profile CubicSite} {M : ℝ} (hf : SpatialBound 2 f M) :
    SpatialBound 2 (stencil infiniteC19 f) (96 * M) := by
  simpa only [show 48 * (2 * M) = 96 * M by ring] using stencil_bound_of_bonds hf.bonds_of_sq

end SpatialBound

/-- A nonzero single-site carrier for every positive amplitude. This
    reference is a comparison function for a small-data estimate. -/
def pointCarrier (a : ℝ) (z : ℂ) (n : ℕ) (i : CubicSite) : ℂ :=
  if i = 0 then (a : ℂ) * z ^ n else 0

/-- Reference density supported at the lattice origin with total weight `a ^ 2`. -/
def pointSource (a : ℝ) (i : CubicSite) : ℝ := if i = 0 then a ^ 2 else 0

/-- Carrier history paired with the static Green response to the origin density. -/
def pointCarrierReference (a : ℝ) (z : ℂ) : History :=
  poissonReferenceHistory {0} (pointCarrier a z) (fun _ => pointSource a)

private def fixedGreen : Profile CubicSite := fun i => LeanEinstein.c19SliceKernel i

/-- Uniform Green-kernel bound used by the point-source reference. -/
def greenSize : ℝ := 10 * (1 + Real.sqrt (12 * |LeanEinstein.c19SliceKernel 0|))

private theorem greenSize_one : 1 ≤ greenSize := by
  unfold greenSize
  linarith only [Real.sqrt_nonneg (12 * |LeanEinstein.c19SliceKernel 0|)]

theorem point_carrier_sq (a : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) (i : CubicSite) :
    normSq (pointCarrier a z n i) = pointSource a i := by
  classical
  by_cases hi : i = 0
  · simp [pointCarrier, pointSource, hi, normSq_eq_norm_sq, norm_pow, hz, norm_real,
    Real.norm_eq_abs, sq_abs]
  · simp [pointCarrier, pointSource, hi]

theorem point_carrier_norm (a : ℝ) (ha : 0 ≤ a) (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    SpatialBound 2 (pointCarrier a z n) a := by
  classical
  refine ⟨ha, fun s => ?_⟩
  simp_rw [← normSq_eq_norm_sq, point_carrier_sq a z hz n, pointSource]
  rw [Finset.sum_ite_eq']
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem point_reference_initial (a : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    pointCarrierReference a z n =
      (pointCarrier a z n, instantaneousRegulator {0} (pointCarrier a z n)) := by
  unfold pointCarrierReference poissonReferenceHistory instantaneousRegulator
  simp only [point_carrier_sq a z hz n]

theorem point_carrier_advances (a : ℝ) (z : ℂ) (n : ℕ) (i : CubicSite) :
    pointCarrier a z (n + 1) i = z * pointCarrier a z n i := by
  classical
  by_cases hi : i = 0
  · simp only [pointCarrier, hi, ite_true, pow_succ]; ring
  · simp [pointCarrier, hi]

private theorem point_deviation (a : ℝ) (z : ℂ) (n : ℕ) (i : CubicSite) :
    (pointCarrierReference a z n).2 i - 19 = (↑(-(19 / 12) * a ^ 2 : ℝ) : ℂ) * fixedGreen i := by
  simp only [pointCarrierReference, poissonReferenceHistory, finiteSourcePotential, sum_singleton,
    pointSource,
    ite_true, sub_zero, fixedGreen, Complex.ofReal_mul]
  ring

theorem point_reference_far_field (a : ℝ) (z : ℂ) (n : ℕ) :
    Tendsto (pointCarrier a z n) cofinite (𝓝 0) ∧
    Tendsto (pointCarrierReference a z n).2 cofinite (𝓝 19) := by
  have haway : ∀ᶠ i : CubicSite in cofinite, i ≠ 0 := by
    refine eventually_cofinite.2 ((Set.finite_singleton (0 : CubicSite)).subset ?_)
    intro i hi
    simpa only [Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff] using hi
  have hm : (fun _ : CubicSite => (0 : ℂ)) =ᶠ[cofinite] pointCarrier a z n := by
    filter_upwards [haway] with i hi
    simp [pointCarrier, hi]
  refine ⟨tendsto_const_nhds.congr' hm, ?_⟩
  have hg : Tendsto fixedGreen cofinite (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ LeanEinstein.c19SliceKernel) cofinite (𝓝 0)
    simpa only [ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp LeanEinstein.Stage2.kernel_decay
  have he : (fun i => (19 : ℂ) + (↑(-(19 / 12) * a ^ 2 : ℝ) : ℂ) * fixedGreen i) =
      (pointCarrierReference a z n).2 := by
    funext i
    rw [← point_deviation a z n i]
    ring
  rw [← he]
  simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hg.const_mul (↑(-(19 / 12) * a ^ 2
    : ℝ) : ℂ))

private theorem point_deviation_norms (a : ℝ) (z : ℂ) (n : ℕ) :
    let b := fun i => (pointCarrierReference a z n).2 i - 19
    SpatialBound 6 b (greenSize * a ^ 2) ∧ BondBound 3 b (greenSize * a ^ 2) := by
  intro b
  let E := 12 * |LeanEinstein.c19SliceKernel 0|
  let r : ℝ := -(19 / 12) * a ^ 2
  have hnorm : ‖(r : ℂ)‖ = (19 / 12) * a ^ 2 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num : -(19 / 12 : ℝ) ≤ 0) (sq_nonneg a))]
    ring
  have hg : Tendsto fixedGreen cofinite (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ LeanEinstein.c19SliceKernel) cofinite (𝓝 0)
    simpa only [ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp LeanEinstein.Stage2.kernel_decay
  have hFin : Summable (fun i => bondPair infiniteC19 fixedGreen fixedGreen i) :=
    green_finite_dirichlet.1
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hB : totalBondSq fixedGreen ≤ (Real.sqrt E) ^ 2 := green_finite_dirichlet.2.trans_eq
    (Real.sq_sqrt hE).symm
  have hx : (19 / 12) * a ^ 2 * (3 * Real.sqrt E) ≤ greenSize * a ^ 2 := by
    have hr : 19 / 12 * (3 * Real.sqrt E) ≤ greenSize := by
      dsimp only [greenSize, E]; linarith only [Real.sqrt_nonneg (12 * |LeanEinstein.c19SliceKernel
        0|)]
    nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg a)]
  have he (i : CubicSite) : b i = (r : ℂ) * fixedGreen i := point_deviation a z n i
  constructor
  · apply ((sixth_bound_from_energy (Real.sqrt_nonneg E) hg hFin hB).mul_const (r : ℂ)).mono
      (by rw [hnorm]; exact hx) |>.of_site_norm_le
    intro i
    exact (congrArg norm (he i)).le
  · intro d
    have hy : (19 / 12) * a ^ 2 * Real.sqrt E ≤ greenSize * a ^ 2 := by
      have hy' : Real.sqrt E ≤ 3 * Real.sqrt E := by linarith only [Real.sqrt_nonneg E]
      exact (mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ (19 / 12) * a ^ 2)).trans hx
    refine ((((bond_bound_from_energy (Real.sqrt_nonneg E) hFin hB d).mul_const (r : ℂ)).mono
      (by rw [hnorm]; exact hy)).third_of_sq).of_site_norm_le ?_
    intro i
    have hh : edgeDifference infiniteC19 b i d = (r : ℂ) * edgeDifference infiniteC19 fixedGreen i
      d := by
      unfold edgeDifference
      rw [he, he, mul_sub]
    exact (congrArg norm hh).le

private theorem point_matter_defect (a : ℝ) (z : ℂ) (h : ℝ) (hh : 0 < h) (mu : ℝ)
    (carrier : Carrier h z mu) (n : ℕ) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hc : ∀ i, ‖(pointCarrierReference a z (n + 1)).2 i‖ ≤ 20) :
    SpatialBound 2 (fun i => matterStepDefect h (pointCarrierReference a z) n i / (h : ℂ) ^ 2)
      (1000 * a) := by
  let p := pointCarrier a z (n + 1)
  let c := (pointCarrierReference a z (n + 1)).2
  let F i := (361 - ((normSq (p i) + normSq (c i) : ℝ) : ℂ)) * p i
  let A i := star (c i) * stencil infiniteC19 (fun j => c j * p j) i / 361
  have hP : SpatialBound 2 p a := point_carrier_norm a ha z carrier.unit (n + 1)
  have hF : SpatialBound 2 F (762 * a) := by
    apply SpatialBound.mul_bounded_left (by norm_num) _ hP
    intro i
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)),
      normSq_eq_norm_sq, normSq_eq_norm_sq, show ‖(361 : ℂ)‖ = 361 by norm_num]
    have hp := pow_le_pow_left₀ (norm_nonneg _) ((hP.site_le (by decide) i).trans ha₁) 2
    have hc' := pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
    linarith only [hp, hc']
  have hA : SpatialBound 2 A (20 * (96 * (20 * a)) / 361) := by
    have ht := (SpatialBound.mul_bounded_left (by norm_num : (0 : ℝ) ≤ 20) hc hP).stencil_of_sq
    have hs := SpatialBound.mul_bounded_left (by norm_num : (0 : ℝ) ≤ 20)
      (fun i => by rw [norm_star]; exact hc i) ht
    simpa only [ofReal_ofNat] using hs.div_real (show (0 : ℝ) < 361 by norm_num)
  have hNorm : SpatialBound 2 (F + A) (1000 * a) := (hF.add_sq hA).mono (by nlinarith only [ha])
  refine hNorm.of_site_norm_le ?_
  intro i
  have hTrace : centerDifference (fun j => pointCarrier a z j i) n = -(h : ℂ) ^ 2 * 361 * p i := by
    have hOld := point_carrier_advances a z n i
    have hNext := point_carrier_advances a z (n + 1) i
    have hUnit : star z * z = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, carrier.unit,
        one_pow, ofReal_one]
    have hBack : pointCarrier a z n i = star z * p i := by
      dsimp only [p]
      rw [hOld, ← mul_assoc, hUnit, one_mul]
    unfold centerDifference
    dsimp only [p] at hBack ⊢
    rw [hNext, hBack]
    linear_combination (pointCarrier a z (n + 1) i) * carrier.trace
  have he : matterStepDefect h (pointCarrierReference a z) n i / (h : ℂ) ^ 2 = -((F + A) i) := by
    change (centerDifference (fun j => pointCarrier a z j i) n - (h : ℂ) ^ 2 * psiForce
      infiniteC19 p c i) /
      (h : ℂ) ^ 2 = _
    rw [hTrace, psiForce_explicit]
    simp only [Pi.add_apply, F, A]
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
    ring
  rw [he, norm_neg]

/-- Uniform reference norms on any number of centered updates. Amplitude
    is explicit, and all defects use the same exact v40.5 forces. -/
structure UniformPointReference (h a : ℝ) (z : ℂ) (R : ℝ) : Prop where
  matter : ∀ n, SpatialBound 3 (pointCarrier a z n) R
  tail : ∀ n, SpatialBound 6 (fun i => (pointCarrierReference a z n).2 i - 19) R
  matterBonds : ∀ n, BondBound 3 (pointCarrier a z n) R
  tailBonds : ∀ n, BondBound 3 (fun i => (pointCarrierReference a z n).2 i - 19) R
  area : ∀ n, SpatialBound 3 (stencil infiniteC19
    (fun i => (pointCarrierReference a z n).2 i * pointCarrier a z n i)) R
  matterDefect : ∀ n, SpatialBound 2
    (fun i => matterStepDefect h (pointCarrierReference a z) n i / (h : ℂ) ^ 2) R
  tailDefect : ∀ n, SpatialBound 2
    (fun i => regulatorStepDefect h (pointCarrierReference a z) n i / (h : ℂ) ^ 2) R

/-- A uniform comparison bound for a nonzero carrier matched to its own
    Poisson source. The source is constant, so its temporal defect is
    exactly zero and only the native χ force correction remains. -/
theorem point_reference_uniform (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : 0 < a) (z : ℂ) (mu : ℝ)
    (carrier : Carrier h z mu) (hsmall : greenSize * a ≤ 1) :
    UniformPointReference h a z (10000 * greenSize * a) := by
  let R := 10000 * greenSize * a
  let P := greenSize * a
  have hP : 0 < P := mul_pos (lt_of_lt_of_le zero_lt_one greenSize_one) ha
  have hAP : a ≤ P := by
    dsimp only [P]
    nlinarith only [mul_le_mul_of_nonneg_right greenSize_one ha.le]
  have ha₁ := hAP.trans hsmall
  have htail (n : ℕ) := point_deviation_norms a z n
  have ht : greenSize * a ^ 2 ≤ P := by
    have h := mul_le_of_le_one_right ha.le ha₁
    dsimp only [P]
    have hGreen : 0 ≤ greenSize := zero_le_one.trans greenSize_one
    nlinarith only [mul_le_mul_of_nonneg_left h hGreen]
  have hnorm (n : ℕ) := point_carrier_norm a ha.le z carrier.unit n
  have hR₁ : P ≤ R := by dsimp only [R, P] at *; linarith only [hP]
  have hR₂ : 2000 * a ≤ R := by
    dsimp only [R]
    nlinarith only [mul_le_mul_of_nonneg_right greenSize_one ha.le, ha]
  have hc (n : ℕ) (i : CubicSite) : ‖(pointCarrierReference a z n).2 i‖ ≤ 20 := by
    let b := (pointCarrierReference a z n).2 i - 19
    have h := (((htail n).1.site_le (by decide) i).trans ht).trans hsmall
    change ‖b‖ ≤ 1 at h
    have he : (pointCarrierReference a z n).2 i = 19 + b := by dsimp only [b]; ring
    rw [he]
    exact (norm_add_le _ _).trans (by rw [show ‖(19 : ℂ)‖ = 19 by norm_num]; linarith only [h])
  have harea (n : ℕ) : SpatialBound 2 (stencil infiniteC19
      (fun i => (pointCarrierReference a z n).2 i * pointCarrier a z n i)) (1920 * a) := by
    have h := (SpatialBound.mul_bounded_left (by norm_num : (0 : ℝ) ≤ 20) (hc n) (hnorm
      n)).stencil_of_sq
    exact h.mono (by ring_nf; rfl)
  refine ⟨fun n => (hnorm n).third_of_sq.mono (hAP.trans hR₁),
    fun n => (htail n).1.mono (ht.trans hR₁),
    fun n d => ((hnorm n).bonds_of_sq d).third_of_sq.mono (by linarith only [hR₂, ha]),
    fun n d => ((htail n).2 d).mono (ht.trans hR₁),
    fun n => (harea n).third_of_sq.mono (by linarith only [hR₂, ha]),
    fun n => (point_matter_defect a z h hh mu carrier n ha.le ha₁ (hc (n + 1))).mono (by linarith
      only [hR₂, ha]),
    ?_⟩
  intro n
  let b := fun i => (pointCarrierReference a z (n + 1)).2 i - 19
  have hB : SpatialBound 6 b P := (htail (n + 1)).1.mono ht
  have hC := reference_regulator_correction_l2 (pointCarrier a z (n + 1)) b hP.le hsmall hP
    (fun i => ((hnorm (n + 1)).site_le (by decide) i).trans hAP)
    (fun i => hB.site_le (by decide) i) (hnorm (n + 1)) hB
    (show SpatialBound 2 (stencil infiniteC19 (fun i => (19 + b i) * pointCarrier a z (n + 1) i))
      (1920 * a) by
      have he (i : CubicSite) : 19 + b i = (pointCarrierReference a z (n + 1)).2 i := by
        dsimp only [b]
        ring
      simp_rw [he]
      exact harea _)
  have he : (fun i => 19 + b i) = (pointCarrierReference a z (n + 1)).2 := by
    funext i
    dsimp only [b]; ring
  rw [he] at hC
  have hm : SpatialBound 2 (fun i => ((pointSource a i - normSq (pointCarrier a z (n + 1) i) : ℝ)
    : ℂ)) 0 := by
    simp [point_carrier_sq a z carrier.unit, SpatialBound]
  have hhD := reference_regulator_defect_bound h hh {0} (pointCarrier a z) (fun _ => pointSource
    a) n
    (fun j => greenDipoleBound (-j)) rfl rfl (fun j _ => green_dipole_bound j)
    (fun i hi => by simp [pointSource, show i ≠ 0 by simpa only [mem_singleton] using hi]) hm hC
  have hres : SpatialBound 2 (fun i => regulatorStepDefect h (pointCarrierReference a z) n i / (h
    : ℂ) ^ 2)
      (P ^ 2 * a + 20 * P ^ 2 * (P ^ 2 * P + P ^ 2 * P) + P * (1920 * a) / 361) := by
    unfold pointCarrierReference
    have hzero (j : CubicSite) : pointSource a j - 2 * pointSource a j + pointSource a j = 0 := by
      ring
    simpa only [hzero, mul_zero, abs_zero, zero_mul, sum_const_zero, zero_div, zero_add] using hhD
  refine hres.mono ?_
  have hP₂ : P ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hP.le hsmall 2
  have h₁ := mul_le_mul_of_nonneg_right hP₂ ha.le
  have h₂ := mul_le_mul_of_nonneg_right hP₂ hP.le
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 40 * P ^ 2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hP₂ (show 0 ≤ 40 * P by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 1920 * a / 361 by positivity)
  dsimp only [R, P] at *
  nlinarith only [h₁, h₃, h₄, h₅, hAP, hP]

/-- For each positive budget up to one, choose a strictly positive
    amplitude once, before any Euler–Lagrange update is taken. -/
theorem exists_point_reference_budget (h : ℝ) (hh : 0 < h) (z : ℂ) (mu : ℝ)
    (carrier : Carrier h z mu) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) :
    ∃ a > 0, UniformPointReference h a z R := by
  have hG : 0 < greenSize := zero_lt_one.trans_le greenSize_one
  let a := R / (10000 * greenSize)
  have ha : 0 < a := div_pos hR (by positivity)
  have hEq : 10000 * greenSize * a = R := mul_div_cancel₀ _ (ne_of_gt (by positivity : 0 < 10000 *
    greenSize))
  have hSa : greenSize * a ≤ 1 := by
    have hp := mul_nonneg hG.le ha.le
    linarith only [hEq, hR₁, hp]
  exact ⟨a, ha, hEq ▸ point_reference_uniform h hh a ha z mu carrier hSa⟩

end
end C19SchrodingerPoisson
