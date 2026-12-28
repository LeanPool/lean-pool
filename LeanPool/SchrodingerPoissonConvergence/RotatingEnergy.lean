/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChargeFeedback
public import LeanPool.SchrodingerPoissonConvergence.Spectrum

/-! # Carrier-adjusted centered work for the exact v40.5 error equations -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

/-- Real part of the scalar Hermitian pairing. -/
def realPair (a b : ℂ) : ℝ := (star a * b).re

theorem realPair_comm (a b : ℂ) : realPair a b = realPair b a := by
  simp [realPair, Complex.mul_re]
  ring

theorem realPair_add_left (a b c : ℂ) :
    realPair (a + b) c = realPair a c + realPair b c := by
  simp [realPair, star_add, Complex.mul_re]
  ring

theorem realPair_sub_left (a b c : ℂ) :
    realPair (a - b) c = realPair a c - realPair b c := by
  simp [realPair, star_sub, Complex.mul_re]
  ring

theorem realPair_real_mul_right (a b : ℂ) (x : ℝ) :
    realPair a ((x : ℂ) * b) = x * realPair a b := by
  simp [realPair, Complex.mul_re, Complex.mul_im]
  ring

theorem realPair_add_right (a b c : ℂ) :
    realPair a (b + c) = realPair a b + realPair a c := by
  rw [realPair_comm a, realPair_add_left, realPair_comm b, realPair_comm c]

theorem realPair_neg_right (a b : ℂ) : realPair a (-b) = -realPair a b := by
  simp [realPair]

theorem realPair_symmetric_square (a b : ℂ) :
    realPair (a + b) (a - b) = normSq a - normSq b := by
  simp [realPair, Complex.mul_re, Complex.normSq_apply]
  ring

theorem abs_realPair_le (a b : ℂ) : |realPair a b| ≤ ‖a‖ * ‖b‖ := by
  unfold realPair
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])

/-- Forward profile difference on one directed C19 bond. -/
def edgeDifference {S : Type} (g : C19Lattice S) (p : Profile S) (i : S)
    (d : LeanDirac.C19Neighbor) : ℂ :=
  p (g.neighbor i d) - p i

/-- Weighted real pairing of two profile differences on all bonds from a site. -/
def bondPair {S : Type} (g : C19Lattice S) (p q : Profile S) (i : S) : ℝ :=
  ∑ d : LeanDirac.C19Neighbor, LeanDirac.c19Weight d *
    realPair (edgeDifference g p i d) (edgeDifference g q i d)

/-- Boundary term in summation by parts using the endpoint sum on one bond. -/
def pairFlux {S : Type} (g : C19Lattice S) (p q : Profile S) (i : S)
    (d : LeanDirac.C19Neighbor) : ℝ :=
  LeanDirac.c19Weight d * realPair (p i + p (g.neighbor i d)) (edgeDifference g q i d)

theorem pair_flux_reverse {S : Type} (g : C19Lattice S) (p q : Profile S) (i : S)
    (d : LeanDirac.C19Neighbor) :
    pairFlux g p q (g.neighbor i d) (LeanDirac.c19Reverse d) = -pairFlux g p q i d := by
  unfold pairFlux edgeDifference
  rw [g.neighbor_reverse, LeanDirac.c19_reverse_weight, add_comm (p (g.neighbor i d)),
    ← neg_sub (q (g.neighbor i d)) (q i), realPair_neg_right, mul_neg]

/-- No boundary power remains on the full lattice when the flux is
    summable on directed bonds. This does not assume compact χ support. -/
theorem total_pair_flux_zero {S : Type} (g : C19Lattice S) (p q : Profile S)
    (hs : Summable (fun x : S × LeanDirac.C19Neighbor => pairFlux g p q x.1 x.2)) :
    (∑' i, ∑ d : LeanDirac.C19Neighbor, pairFlux g p q i d) = 0 := by
  let turn (x : S × LeanDirac.C19Neighbor) :=
    (g.neighbor x.1 x.2, LeanDirac.c19Reverse x.2)
  have ht : Function.Involutive turn := fun x =>
    Prod.ext (g.neighbor_reverse x.1 x.2) (LeanDirac.c19_reverse_involutive x.2)
  let e : (S × LeanDirac.C19Neighbor) ≃ (S × LeanDirac.C19Neighbor) :=
    ⟨turn, turn, ht, ht⟩
  let flux (x : S × LeanDirac.C19Neighbor) := pairFlux g p q x.1 x.2
  have he : (fun x => flux (e x)) = fun x => -flux x := by
    funext x
    exact pair_flux_reverse g p q x.1 x.2
  have hzero : (∑' x, flux x) = -(∑' x, flux x) := by
    calc
      (∑' x, flux x) = ∑' x, flux (e x) := (e.tsum_eq flux).symm
      _ = -(∑' x, flux x) := by rw [he, tsum_neg]
  have hf := hs.tsum_prod' (fun i => (hasSum_fintype fun d => pairFlux g p q i d).summable)
  simp only [tsum_fintype] at hf
  rw [← hf]
  change (∑' x, flux x) = 0
  linarith only [hzero]

private theorem pair_sum {A : Type*} (s : Finset A) (a : ℂ) (b : A → ℂ) :
    realPair a (∑ d ∈ s, b d) = ∑ d ∈ s, realPair a (b d) := by
  simp [realPair, Finset.mul_sum, Complex.re_sum]

/-- Pointwise C19 summation by parts. The boundary flux is explicit even
on the infinite lattice. -/
theorem pair_stencil_flux {S : Type} (g : C19Lattice S) (p q : Profile S) (i : S) :
    realPair (p i) (stencil g q i) + bondPair g p q i =
      ∑ d : LeanDirac.C19Neighbor, pairFlux g p q i d := by
  simp only [stencil, spectralRulerForce, Complex.real_smul, pair_sum, realPair_real_mul_right]
  unfold bondPair pairFlux edgeDifference
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [realPair_sub_left, realPair_add_left]
  ring

private theorem bond_pair_increment {S : Type} (g : C19Lattice S)
    (a b c : Profile S) (z : ℂ) (i : S) :
    bondPair g b c i - bondPair g a b i =
      bondPair g (fun j => c j - a j + (star z - z) * b j) b i := by
  unfold bondPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp [edgeDifference, realPair, Complex.mul_re, Complex.mul_im]
  ring

/-- Three-layer test profile adjusted by the carrier and its conjugate. -/
def rotatingTest {S : Type} (z : ℂ) (old now next : Profile S) : Profile S :=
  fun i => next i - old i + (star z - z) * now i

/-- Exact difference between the phase-aligned segment center and the
    native update layer. The right-hand side retains the actual force
    input, including any reference defect. -/
theorem aligned_midpoint_error (z a b c F : ℂ) (hz : Complex.normSq z = 1)
    (step : c = (z + star z) * b - a + F) :
    (star z * c + z * a) / 2 - b =
      star z * ((star z - z) * (b - z * a) + F) / 2 := by
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  simp only [Complex.star_def] at hu step ⊢
  linear_combination ((starRingEnd ℂ) z / 2) * step +
    (b + ((starRingEnd ℂ) z - z) * a / 2) * hu

/-- The adjustment from the symmetric mean to the native layer carries
    an extra timestep in front of the backward carrier increment. -/
theorem aligned_midpoint_error_norm (h mu : ℝ) (hh : 0 ≤ h) (z a b c F : ℂ)
    (carrier : Carrier h z mu) (step : c = (z + star z) * b - a + F) :
    ‖(star z * c + z * a) / 2 - b‖ ≤ h * |mu| * ‖b - z * a‖ + ‖F‖ / 2 := by
  have hz : normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, carrier.unit, one_pow]
  have hgap : ‖star z - z‖ = 2 * h * |mu| := by
    have he : star z - z = -((h : ℂ) * (-2 * I * (mu : ℂ))) := by
      rw [← carrier.skew, neg_sub]
    rw [he, norm_neg, norm_mul, norm_mul, norm_mul, norm_neg, norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh]
    norm_num
    ring
  rw [aligned_midpoint_error z a b c F hz step, norm_div, norm_mul, norm_star,
    carrier.unit, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (‖(star z - z) * (b - z * a)‖ + ‖F‖) / 2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = _ := by rw [norm_mul, hgap]; ring

/-- Carrier-adjusted kinetic energy plus spatial pairing across one time link. -/
def linkEnergy {S : Type} (g : C19Lattice S) (h : ℝ) (z : ℂ)
    (old now : Profile S) (i : S) : ℝ :=
  normSq (now i - z * old i) / h ^ 2 + bondPair g old now i

private theorem link_energy_kinetic (h : ℝ) (hh : h ≠ 0) (z : ℂ)
    (hz : normSq z = 1) (a b c D f : ℂ)
    (step : c = (z + star z) * b - a + (h : ℂ) ^ 2 * D + f) :
    normSq (c - z * b) / h ^ 2 - normSq (b - z * a) / h ^ 2 =
      realPair (c - a + (star z - z) * b) D +
        realPair (c - a + (star z - z) * b) f / h ^ 2 := by
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  have hs : normSq (star z * (b - z * a)) = normSq (b - z * a) := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (star z), norm_star,
      ← Complex.normSq_eq_norm_sq, hz, one_mul]
  have hd : (c - z * b) - star z * (b - z * a) = (h : ℂ) ^ 2 * D + f := by
    linear_combination step + a * hu
  have hsum : (c - z * b) + star z * (b - z * a) = c - a + (star z - z) * b := by
    linear_combination -a * hu
  have he := realPair_symmetric_square (c - z * b) (star z * (b - z * a))
  rw [hd, hsum, hs, realPair_add_right, ← Complex.ofReal_pow,
    realPair_real_mul_right] at he
  rw [← sub_div, ← he, add_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hh)]

/-- Exact carrier-adjusted work. A free centered step has only bond flux.
The input here is the actual difference forcing of the error row. -/
theorem link_energy_balance {S : Type} (g : C19Lattice S) (h : ℝ) (hh : h ≠ 0)
    (z : ℂ) (hz : normSq z = 1) (old now next source : Profile S)
    (step : ∀ i, next i = (z + star z) * now i - old i +
      (h : ℂ) ^ 2 * stencil g now i + source i) (i : S) :
    linkEnergy g h z now next i - linkEnergy g h z old now i =
      (∑ d : LeanDirac.C19Neighbor, pairFlux g (rotatingTest z old now next) now i d) +
        realPair (rotatingTest z old now next i) (source i) / h ^ 2 := by
  have hk := link_energy_kinetic h hh z hz (old i) (now i) (next i) (stencil g now i)
    (source i) (step i)
  have hb := bond_pair_increment g old now next z i
  have hp := pair_stencil_flux g (rotatingTest z old now next) now i
  unfold rotatingTest at hp ⊢
  unfold linkEnergy
  linarith only [hk, hb, hp]

/-- The work direction is exactly a sum of two adjacent carrier-adjusted
increments, so it carries no direct order-one rest oscillation. -/
theorem rotating_test_norm {S : Type} (z : ℂ) (hz : normSq z = 1)
    (a b c : Profile S) (i : S) :
    ‖rotatingTest z a b c i‖ ≤ ‖c i - z * b i‖ + ‖b i - z * a i‖ := by
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  have hn : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  have he : rotatingTest z a b c i = (c i - z * b i) + star z * (b i - z * a i) := by
    unfold rotatingTest
    linear_combination (a i) * hu
  rw [he]
  simpa only [norm_mul, norm_star, hn, one_mul] using
    norm_add_le (c i - z * b i) (star z * (b i - z * a i))

private theorem carrier_real_trace {h : ℝ} {z : ℂ} {mu : ℝ} (carrier : Carrier h z mu) :
    z.re + z.re = 2 - h ^ 2 * 361 := by
  have htrace := congrArg Complex.re carrier.trace
  have h361 : (361 : ℂ) = ((361 : ℝ) : ℂ) := by norm_num
  rw [h361, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at htrace
  have htwo : (2 : ℂ).re = 2 := by norm_num
  simpa only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.sub_re,
    htwo, Complex.ofReal_re] using htrace

/-- Aligning both endpoint phases with the middle layer differs from the
    native work direction by at most one rest-phase increment times the two
    adjusted changes. -/
theorem rotating_test_centered_alignment (h : ℝ) (hh : 0 ≤ h)
    (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu) (a b c : ℂ) :
    let right := star z * c - b
    let left := z * a - b
    ‖(c - a + (star z - z) * b) - (right - left)‖ ≤
      19 * h * (‖right‖ + ‖left‖) := by
  let right := star z * c - b
  let left := z * a - b
  have hz : normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, carrier.unit, one_pow]
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  have hd : (c - a + (star z - z) * b) - (right - left) =
      (z - 1) * right - (star z - 1) * left := by
    dsimp [right, left]
    simp only [Complex.star_def] at hu ⊢
    linear_combination (a - c) * hu
  have htrace := carrier_real_trace carrier
  have hnorm : ‖z - 1‖ = 19 * h := by
    have he : normSq (z - 1) = (19 * h) ^ 2 := by
      simp only [Complex.normSq_apply] at hz ⊢
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      nlinarith only [hz, htrace]
    rw [Complex.normSq_eq_norm_sq] at he
    exact (le_of_sq_le_sq he.le (by positivity)).antisymm
      (le_of_sq_le_sq he.ge (norm_nonneg _))
  have hstar : ‖star z - 1‖ = 19 * h := by rw [← star_one, ← star_sub, norm_star, hnorm]
  change ‖(c - a + (star z - z) * b) - (right - left)‖ ≤ _
  rw [hd]
  calc
    _ ≤ ‖(z - 1) * right‖ + ‖(star z - 1) * left‖ := norm_sub_le _ _
    _ = _ := by rw [norm_mul, norm_mul, hnorm, hstar, mul_add]

/-- Carrier-adjusted link energy for a Fourier component with stiffness `K`. -/
def modalLinkEnergy (h : ℝ) (z : ℂ) (K : ℝ) (a b : ℂ) : ℝ :=
  normSq (b - z * a) / h ^ 2 + K * realPair a b

/-- A quantitative free-energy lower bound, uniform down to zero
spatial momentum. The derivative is measured after carrier removal. -/
theorem modal_link_energy_coercive {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hmax : h ^ 2 * K ≤ 1 / 4) (z : ℂ) (hz : 1 / 2 ≤ z.re) (a b : ℂ) :
    (3 / 4) * (normSq (b - z * a) / h ^ 2) + (1 / 4) * K * normSq a ≤
      modalLinkEnergy h z K a b := by
  let d := b - z * a
  let X := ‖d‖ / h
  let Y := Real.sqrt K * ‖a‖
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hhalf : h * Real.sqrt K ≤ 1 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt hK]
    norm_num
    exact hmax
  have hXY : K * (‖a‖ * ‖d‖) = (h * Real.sqrt K) * (X * Y) := by
    dsimp [X, Y]
    conv_lhs => rw [← Real.sq_sqrt hK]
    field_simp
  have hcross : K * (‖a‖ * ‖d‖) ≤ (X ^ 2 + Y ^ 2) / 4 := by
    rw [hXY]
    exact (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hX hY)).trans
      (by nlinarith only [sq_nonneg (X - Y)])
  have hr : realPair a (z * a) = z.re * normSq a := by
    simp [realPair, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  have hd : realPair a b = z.re * normSq a + realPair a d := by
    rw [show b = z * a + d by unfold d; ring, realPair_add_right, hr]
  have hab := (abs_le.mp (abs_realPair_le a d)).1
  have hkabs := mul_le_mul_of_nonneg_left hab hK
  have hzne := mul_le_mul_of_nonneg_right hz
    (show 0 ≤ K * normSq a by exact mul_nonneg hK (normSq_nonneg _))
  have hXX : X ^ 2 = normSq (b - z * a) / h ^ 2 := by
    simp only [X, d, div_pow, Complex.normSq_eq_norm_sq]
  have hYY : Y ^ 2 = K * normSq a := by
    simp only [Y, mul_pow, Real.sq_sqrt hK, Complex.normSq_eq_norm_sq]
  rw [hXX, hYY] at hcross
  unfold modalLinkEnergy
  rw [hd]
  linarith only [hcross, hkabs, hzne]

/-- Coercivity for every native C19 mode, including zero momentum. The exact
    massive rest carrier is allowed along with the constant χ carrier. -/
theorem native_modal_link_energy_coercive {h : ℝ} (hh : 0 < h) (hstep : h ≤ 1 / 32)
    (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu) (k : Momentum) (a b : ℂ) :
    let K := regulatorSymbol k
    ((3 / 4) * (normSq (b - z * a) / h ^ 2) + (1 / 4) * K * normSq a ≤
      modalLinkEnergy h z K a b) ∧
    ((3 / 4) * (normSq (b - a) / h ^ 2) + (1 / 4) * K * normSq a ≤
      modalLinkEnergy h 1 K a b) := by
  have hK : 0 ≤ regulatorSymbol k := LeanDirac.c19_transport_symbol_nonnegative k
  have hsq := pow_le_pow_left₀ hh.le hstep 2
  have hmax : h ^ 2 * regulatorSymbol k ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (regulator_symbol_upper k) (sq_nonneg h)).trans
      (by linarith only [hsq])
  have htrace := carrier_real_trace carrier
  have hz : 1 / 2 ≤ z.re := by linarith only [htrace, hsq]
  constructor
  · exact modal_link_energy_coercive hh hK hmax z hz a b
  · simpa only [one_mul] using modal_link_energy_coercive hh hK hmax 1 (by norm_num) a b

/-- The two carrier-adjusted work laws apply directly to the difference
between the fully coupled native history and an arbitrary reference.
In particular, the regulator input is its live force and reference
defect, including the reciprocal response to the matter field. -/
theorem live_coupled_link_energy_balance (h : ℝ) (hh : h ≠ 0)
    (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j x => (live j).1 x - (ref j).1 x
    let C := fun j x => (live j).2 x - (ref j).2 x
    let ψTest := rotatingTest z (P n) (P (n + 1)) (P (n + 2))
    let χTest := rotatingTest 1 (C n) (C (n + 1)) (C (n + 2))
    let energy := fun j => linkEnergy infiniteC19 h z (P j) (P (j + 1)) i +
      linkEnergy infiniteC19 h 1 (C j) (C (j + 1)) i
    energy (n + 1) - energy n =
      (∑ d : LeanDirac.C19Neighbor, pairFlux infiniteC19 ψTest (P (n + 1)) i d) +
      (∑ d : LeanDirac.C19Neighbor, pairFlux infiniteC19 χTest (C (n + 1)) i d) +
      (realPair (ψTest i) (matterErrorInput h live ref n i) +
        realPair (χTest i) (regulatorErrorInput h live ref n i)) / h ^ 2 := by
  let live := polarizedHistory h p0 c0 p1 c1
  let P := fun j x => (live j).1 x - (ref j).1 x
  let C := fun j x => (live j).2 x - (ref j).2 x
  have hz : normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, carrier.unit, one_pow]
  have hm (x : CubicSite) : P (n + 2) x = (z + star z) * P (n + 1) x - P n x +
      (h : ℂ) ^ 2 * stencil infiniteC19 (P (n + 1)) x + matterErrorInput h live ref n x := by
    have hstep := (live_error_updates h p0 c0 p1 c1 ref n x).1
    change P (n + 2) x = 2 * P (n + 1) x - P n x +
      (h : ℂ) ^ 2 * matterFree (P (n + 1)) x + matterErrorInput h live ref n x at hstep
    rw [carrier.trace]
    unfold matterFree at hstep
    linear_combination hstep
  have hc (x : CubicSite) : C (n + 2) x = ((1 : ℂ) + star 1) * C (n + 1) x - C n x +
      (h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) x + regulatorErrorInput h live ref n x := by
    simpa only [star_one, one_add_one_eq_two] using
      (live_error_updates h p0 c0 p1 c1 ref n x).2
  have hψ := link_energy_balance infiniteC19 h hh z hz (P n) (P (n + 1)) (P (n + 2))
    (matterErrorInput h live ref n) hm i
  have hχ := link_energy_balance infiniteC19 h hh 1 normSq_one
    (C n) (C (n + 1)) (C (n + 2)) (regulatorErrorInput h live ref n) hc i
  dsimp only
  change
    (linkEnergy infiniteC19 h z (P (n + 1)) (P (n + 2)) i +
      linkEnergy infiniteC19 h 1 (C (n + 1)) (C (n + 2)) i) -
    (linkEnergy infiniteC19 h z (P n) (P (n + 1)) i +
      linkEnergy infiniteC19 h 1 (C n) (C (n + 1)) i) = _
  simp only [add_div]
  linarith only [hψ, hχ]

/-- The centering offsets on one exact two-field history. The χ offset
    contains its live stencil, reciprocal nonlinear response and reference
    defect. The Ψ offset also contains the carrier-adjusted backward increment. -/
theorem live_midpoint_error (h : ℝ) (z : ℂ) (mu : ℝ) (carrier : Carrier h z mu)
    (p0 c0 p1 c1 : Profile CubicSite) (ref : History) (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let P := fun j x => (live j).1 x - (ref j).1 x
    let C := fun j x => (live j).2 x - (ref j).2 x
    (star z * P (n + 2) i + z * P n i) / 2 - P (n + 1) i =
      star z * ((star z - z) * (P (n + 1) i - z * P n i) +
        ((h : ℂ) ^ 2 * stencil infiniteC19 (P (n + 1)) i + matterErrorInput h live ref n i)) / 2 ∧
    (C (n + 2) i + C n i) / 2 - C (n + 1) i =
      ((h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i + regulatorErrorInput h live ref n i) / 2
        := by
  let live := polarizedHistory h p0 c0 p1 c1
  let P := fun j x => (live j).1 x - (ref j).1 x
  let C := fun j x => (live j).2 x - (ref j).2 x
  have hz : normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, carrier.unit, one_pow]
  obtain ⟨hm, hc⟩ := live_error_updates h p0 c0 p1 c1 ref n i
  change P (n + 2) i = 2 * P (n + 1) i - P n i +
    (h : ℂ) ^ 2 * matterFree (P (n + 1)) i + matterErrorInput h live ref n i at hm
  change C (n + 2) i = 2 * C (n + 1) i - C n i +
    (h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i + regulatorErrorInput h live ref n i at hc
  refine ⟨aligned_midpoint_error z (P n i) (P (n + 1) i) (P (n + 2) i) _ hz ?_, ?_⟩
  · rw [carrier.trace]
    unfold matterFree at hm
    linear_combination hm
  · change (C (n + 2) i + C n i) / 2 - C (n + 1) i =
      ((h : ℂ) ^ 2 * stencil infiniteC19 (C (n + 1)) i + regulatorErrorInput h live ref n i) / 2
    linear_combination hc / 2

end
end C19SchrodingerPoisson
