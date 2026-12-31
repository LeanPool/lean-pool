/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.NativeErrors
public import LeanPool.SchrodingerPoissonConvergence.Adiabatic
public import LeanPool.LatticeDiracDerivation.Gauge.MatterPhase

/-! # Native matter transport and the source of the live regulator -/

@[expose] public section

namespace C19SchrodingerPoisson

open LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
open LeanGauge.Matter (cross)
noncomputable section

/-- Weighted oriented phase pairing on a directed exterior-area bond. -/
def areaCurrent (a : Profile CubicSite) (i : CubicSite) (d : LeanDirac.C19Neighbor) : ℝ :=
  (2 * LeanDirac.c19Weight d / 361) * cross (a i) (a (infiniteC19.neighbor i d))

/-- Unnormalized matter charge on the time link between layers `n` and `n + 1`. -/
def linkCharge (p : ℕ → Profile CubicSite) (n : ℕ) (i : CubicSite) : ℝ :=
  cross (p n i) (p (n + 1) i)

private theorem cross_swap (x y : ℂ) : cross y x = -(cross x y) := by
  simp [cross, Complex.mul_im]
  ring

private theorem cross_self (x : ℂ) : cross x x = 0 := by
  simp [cross, Complex.mul_im]
  ring

private theorem cross_sub (x y z : ℂ) : cross x (y - z) = cross x y - cross x z := by
  simp [cross, mul_sub, Complex.sub_im]

private theorem cross_real_mul (x y : ℂ) (r : ℝ) :
    cross x ((r : ℂ) * y) = r * cross x y := by
  simp [cross, Complex.mul_re, Complex.mul_im]
  ring

private theorem cross_sum {D : Type*} (s : Finset D) (x : ℂ) (f : D → ℂ) :
    cross x (∑ d ∈ s, f d) = ∑ d ∈ s, cross x (f d) := by
  simp [cross, Finset.mul_sum, Complex.im_sum]

private theorem cross_force (p c : Profile CubicSite) (i : CubicSite) :
    cross (p i) (psiForce infiniteC19 p c i) =
      ∑ d : LeanDirac.C19Neighbor, areaCurrent (fun x => c x * p x) i d := by
  rw [psiForce_explicit]
  have ht (x r s : ℂ) (B : ℝ) :
      cross x (-(B : ℂ) * x + star r * s / 361) = cross (r * x) s / 361 := by
    simp [cross, Complex.mul_re, Complex.mul_im]
    ring
  rw [ht]
  simp only [stencil, spectralRulerForce, cross_sum, Complex.real_smul, cross_real_mul,
    cross_sub, cross_self, sub_zero, areaCurrent]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The staggered charge balance on the infinite lattice. It uses the
complete live force, whose on-site term drops out of the imaginary part. -/
theorem live_link_continuity (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let p := fun j => (live j).1
    let a := fun x => (live (n + 1)).2 x * p (n + 1) x
    linkCharge p (n + 1) i - linkCharge p n i =
      h ^ 2 * ∑ d : LeanDirac.C19Neighbor, areaCurrent a i d := by
  let live := polarizedHistory h p0 c0 p1 c1
  let p := fun j => (live j).1
  let c := fun j => (live j).2
  have hp := (polarized_history_zero_defects h p0 c0 p1 c1 n i).1
  change p (n + 2) i - 2 * p (n + 1) i + p n i -
    (h : ℂ) ^ 2 * psiForce infiniteC19 (p (n + 1)) (c (n + 1)) i = 0 at hp
  have hnext : p (n + 2) i = 2 * p (n + 1) i - p n i +
      (h : ℂ) ^ 2 * psiForce infiniteC19 (p (n + 1)) (c (n + 1)) i := by
    linear_combination hp
  change cross (p (n + 1) i) (p (n + 2) i) - cross (p n i) (p (n + 1) i) = _
  rw [← cross_force (p (n + 1)) (c (n + 1)) i, hnext]
  simp [cross, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, pow_two]
  ring

private theorem current_swap (a : Profile CubicSite)
    (i : CubicSite) (d : LeanDirac.C19Neighbor) :
    areaCurrent a (infiniteC19.neighbor i d) (LeanDirac.c19Reverse d) =
      -areaCurrent a i d := by
  unfold areaCurrent
  rw [infiniteC19.neighbor_reverse, LeanDirac.c19_reverse_weight, cross_swap, mul_neg]

private theorem current_target_zero (a : Profile CubicSite)
    (i : CubicSite) (d : LeanDirac.C19Neighbor) (h : a (infiniteC19.neighbor i d) = 0) :
    areaCurrent a i d = 0 := by simp [areaCurrent, h, cross]

/-- Pairing reverse bonds gives the exact weak divergence identity. The
test function enters by its bond difference, including on the live χ-weighted
area current. No boundary term is dropped outside the finite support. -/
theorem weighted_current_sum (s : Finset CubicSite) (a : Profile CubicSite)
    (ha : ∀ i ∉ s, a i = 0) (test : CubicSite → ℝ) :
    2 * (∑ i ∈ s, test i * ∑ d : LeanDirac.C19Neighbor, areaCurrent a i d) =
      ∑ i ∈ s, ∑ d : LeanDirac.C19Neighbor,
        (test i - test (infiniteC19.neighbor i d)) * areaCurrent a i d := by
  classical
  let b := s ×ˢ (Finset.univ : Finset LeanDirac.C19Neighbor)
  let E := b.filter (fun x => infiniteC19.neighbor x.1 x.2 ∈ s)
  let R (x : CubicSite × LeanDirac.C19Neighbor) :=
    (infiniteC19.neighbor x.1 x.2, LeanDirac.c19Reverse x.2)
  let v (x : CubicSite × LeanDirac.C19Neighbor) := areaCurrent a x.1 x.2
  have invol (x : CubicSite × LeanDirac.C19Neighbor) : R (R x) = x := by
    rcases x with ⟨i, d⟩
    exact Prod.ext (infiniteC19.neighbor_reverse i d) (LeanDirac.c19_reverse_involutive d)
  have hR (x) (hx : x ∈ E) : R x ∈ E := by
    rcases x with ⟨i, d⟩
    simpa [E, b, R, infiniteC19.neighbor_reverse, and_comm] using hx
  have hreverse : (∑ x ∈ E, test x.1 * v x) =
      -(∑ x ∈ E, test (R x).1 * v x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => R x) hR ?_ ?_ ?_
    · intro x _ y _ he
      simpa only [invol] using congrArg R he
    · intro y hy
      exact ⟨R y, hR y hy, invol y⟩
    · intro x _
      have hv : v (R x) = -v x := current_swap a x.1 x.2
      rw [invol, hv, mul_neg, neg_neg]
  have hrestrict (w : (CubicSite × LeanDirac.C19Neighbor) → ℝ) :
      (∑ x ∈ E, w x * v x) = ∑ x ∈ b, w x * v x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxe
    have hm : infiniteC19.neighbor x.1 x.2 ∉ s := fun h => hxe (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hv : v x = 0 := current_target_zero a x.1 x.2 (ha _ hm)
    rw [hv, mul_zero]
  rw [hrestrict _, hrestrict _] at hreverse
  simp only [b, Finset.sum_product] at hreverse
  change (∑ i ∈ s, ∑ d : LeanDirac.C19Neighbor, test i * areaCurrent a i d) =
    -(∑ i ∈ s, ∑ d : LeanDirac.C19Neighbor,
      test (infiniteC19.neighbor i d) * areaCurrent a i d) at hreverse
  have hleft : (∑ i ∈ s, test i * ∑ d : LeanDirac.C19Neighbor, areaCurrent a i d) =
      ∑ i ∈ s, ∑ d : LeanDirac.C19Neighbor, test i * areaCurrent a i d := by
    simp only [Finset.mul_sum]
  rw [hleft]
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith only [hreverse]

/-- The transport law for a finite test on the actual native history. -/
theorem live_weak_charge_step (h : ℝ) (p0 c0 p1 c1 : Profile CubicSite)
    (n : ℕ) (s : Finset CubicSite) (test : CubicSite → ℝ)
    (hnow : ∀ i ∉ s, (polarizedHistory h p0 c0 p1 c1 (n + 1)).1 i = 0) :
    let live := polarizedHistory h p0 c0 p1 c1
    let p := fun j => (live j).1
    let a := fun x => (live (n + 1)).2 x * p (n + 1) x
    (∑ i ∈ s, test i * (linkCharge p (n + 1) i - linkCharge p n i)) =
      (h ^ 2 / 2) * ∑ i ∈ s, ∑ d : LeanDirac.C19Neighbor,
        (test i - test (infiniteC19.neighbor i d)) * areaCurrent a i d := by
  let live := polarizedHistory h p0 c0 p1 c1
  let p := fun j => (live j).1
  let a := fun x => (live (n + 1)).2 x * p (n + 1) x
  have ha : ∀ i ∉ s, a i = 0 := by
    intro i hi
    change (live (n + 1)).2 i * (live (n + 1)).1 i = 0
    rw [hnow i hi, mul_zero]
  change (∑ i ∈ s, test i * (linkCharge p (n + 1) i - linkCharge p n i)) = _
  have hloc (i) : linkCharge p (n + 1) i - linkCharge p n i =
      h ^ 2 * ∑ d : LeanDirac.C19Neighbor, areaCurrent a i d :=
    live_link_continuity h p0 c0 p1 c1 n i
  simp_rw [hloc, mul_left_comm _ (h ^ 2), ← Finset.mul_sum]
  have hv := congrArg (fun r : ℝ => (h ^ 2 / 2) * r) (weighted_current_sum s a ha test)
  linear_combination hv

/-- Matter link charge summed over the finite propagation support. -/
def totalLinkCharge (s0 s1 : Finset CubicSite) (p : ℕ → Profile CubicSite) (n : ℕ) : ℝ :=
  ∑ i ∈ matterSupport s0 s1 n, linkCharge p n i

/-- The total native charge of compact matter is constant at every
finite layer, including on the entire slow-time interval. No finite-box
boundary condition is imposed on χ or Ψ. -/
theorem live_total_link_charge (h : ℝ) {p0 p1 : Profile CubicSite}
    (c0 c1 : Profile CubicSite) {s0 s1 : Finset CubicSite}
    (h0 : ∀ i ∉ s0, p0 i = 0) (h1 : ∀ i ∉ s1, p1 i = 0) (n : ℕ) :
    let p := fun j => (polarizedHistory h p0 c0 p1 c1 j).1
    totalLinkCharge s0 s1 p n = totalLinkCharge s0 s1 p 0 := by
  let p := fun j => (polarizedHistory h p0 c0 p1 c1 j).1
  have hs (j : ℕ) (i : CubicSite) (hi : i ∉ matterSupport s0 s1 j) : p j i = 0 :=
    polarized_matter_supported h c0 c1 h0 h1 j i hi
  change totalLinkCharge s0 s1 p n = totalLinkCharge s0 s1 p 0
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := matterSupport s0 s1 n ∪ matterSupport s0 s1 (n + 1)
    have hnow : ∀ i ∉ s, p (n + 1) i = 0 :=
      fun i hi => hs (n + 1) i fun hx => hi (Finset.mem_union_right _ hx)
    have hw := live_weak_charge_step h p0 c0 p1 c1 n s (fun _ => 1) hnow
    change (∑ i ∈ s, (1 : ℝ) * (linkCharge p (n + 1) i - linkCharge p n i)) =
      (h ^ 2 / 2) * ∑ i ∈ s, ∑ d : LeanDirac.C19Neighbor,
        ((1 : ℝ) - 1) * areaCurrent (fun x =>
          (polarizedHistory h p0 c0 p1 c1 (n + 1)).2 x * p (n + 1) x) i d at hw
    simp only [one_mul, Finset.sum_sub_distrib, sub_self, zero_mul,
      Finset.sum_const_zero, mul_zero] at hw
    have hsum (j : ℕ) (hj : matterSupport s0 s1 j ⊆ s) :
        totalLinkCharge s0 s1 p j = ∑ i ∈ s, linkCharge p j i := by
      unfold totalLinkCharge
      apply Finset.sum_subset hj
      intro i _ hi
      simp [linkCharge, hs j i hi, cross]
    rw [hsum (n + 1) Finset.subset_union_right,
      sub_eq_zero.mp hw, ← hsum n Finset.subset_union_left, ih]

/-- Deviation of two successive matter samples from a single carrier rotation. -/
def carrierMismatch (p : ℕ → Profile CubicSite) (z : ℂ) (n : ℕ) (i : CubicSite) : ℂ :=
  p (n + 1) i - z * p n i

/-- Link charge divided by the imaginary part of the carrier step. -/
def carrierDensity (p : ℕ → Profile CubicSite) (z : ℂ) (n : ℕ) (i : CubicSite) : ℝ :=
  linkCharge p n i / z.im

/-- The local one-layer density differs from the conserved source readout
by an explicit interference term involving the carrier mismatch. -/
theorem carrier_density_split (p : ℕ → Profile CubicSite) (z : ℂ)
    (hz : z.im ≠ 0) (n : ℕ) (i : CubicSite) :
    carrierDensity p z n i - Complex.normSq (p n i) =
      cross (p n i) (carrierMismatch p z n i) / z.im := by
  have hmix : cross (p n i) (z * p n i) = z.im * Complex.normSq (p n i) := by
    simp [cross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  unfold carrierDensity linkCharge carrierMismatch
  rw [cross_sub, hmix, sub_div, mul_comm z.im, mul_div_cancel_right₀ _ hz]

theorem carrier_density_error_bound (p : ℕ → Profile CubicSite) (z : ℂ)
    (hz : z.im ≠ 0) (n : ℕ) (i : CubicSite) :
    |carrierDensity p z n i - Complex.normSq (p n i)| ≤
      ‖p n i‖ * ‖carrierMismatch p z n i‖ / |z.im| := by
  rw [carrier_density_split p z hz n i, abs_div, cross]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star])

/-- The carrier mismatch obeys an exact first-order recurrence driven by
the spatial transport and the full live nonlinear matter force. -/
theorem live_carrier_mismatch_step (h : ℝ) {z : ℂ} {mu : ℝ} (hz : Carrier h z mu)
    (p0 c0 p1 c1 : Profile CubicSite) (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let p := fun j => (live j).1
    carrierMismatch p z (n + 1) i =
      star z * carrierMismatch p z n i + (h : ℂ) ^ 2 *
        (psiForce infiniteC19 (p (n + 1)) (live (n + 1)).2 i + 361 * p (n + 1) i) := by
  let live := polarizedHistory h p0 c0 p1 c1
  let p := fun j => (live j).1
  have hp := (polarized_history_zero_defects h p0 c0 p1 c1 n i).1
  change p (n + 2) i - 2 * p (n + 1) i + p n i -
    (h : ℂ) ^ 2 * psiForce infiniteC19 (p (n + 1)) (live (n + 1)).2 i = 0 at hp
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.unit]
    norm_num
  change p (n + 2) i - z * p (n + 1) i = star z * (p (n + 1) i - z * p n i) +
    (h : ℂ) ^ 2 * (psiForce infiniteC19 (p (n + 1)) (live (n + 1)).2 i + 361 * p (n + 1) i)
  linear_combination hp - p (n + 1) i * hz.trace + p n i * hu

/-- At a stable timestep the conversion from link charge to density has
an explicit denominator of order h for the canonical C19 rest carrier. -/
theorem canonical_carrier_im_lower (h : ℝ) (hh : 0 < h) (hhmax : h ≤ 1 / 16) :
    15 * h ≤ |(carrierStep h).im| := by
  have ht := pow_le_pow_left₀ hh.le hhmax 2
  have hr : 225 ≤ centeredPhaseRateSq h 361 := by
    unfold centeredPhaseRateSq
    linarith
  have hroot : (15 : ℝ) ≤ Real.sqrt (centeredPhaseRateSq h 361) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by linarith only [hr])]
    norm_num
    exact hr
  have him : (carrierStep h).im = -(h * Real.sqrt (centeredPhaseRateSq h 361)) := by
    simp [carrierStep, harmonicPhaseStep]
  rw [him, abs_neg, abs_of_nonneg (by positivity), mul_comm 15]
  exact mul_le_mul_of_nonneg_left hroot hh.le

theorem area_current_rotate (a : Profile CubicSite) (z : ℂ) (hz : Complex.normSq z = 1)
    (i : CubicSite) (d : LeanDirac.C19Neighbor) :
    areaCurrent (fun x => z * a x) i d = areaCurrent a i d := by
  have hu : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  have hc (x y : ℂ) : star (z * x) * (z * y) = star x * y := by
    rw [star_mul, show star x * star z * (z * y) = star x * y * (star z * z) by ring,
      hu, mul_one]
  simp only [areaCurrent, cross, hc]

/-- The first difference of a live exterior area after removing the
common matter phase. Its two terms expose both advancing fields. -/
theorem area_carrier_mismatch (p : ℕ → Profile CubicSite) (c : ℕ → Profile CubicSite)
    (z : ℂ) (n : ℕ) (x : CubicSite) :
    c (n + 1) x * p (n + 1) x - z * (c n x * p n x) =
      c (n + 1) x * carrierMismatch p z n x + z * p n x * (c (n + 1) x - c n x) := by
  unfold carrierMismatch
  ring

/-- A common carrier cancels before taking the current difference. The
remaining variation is controlled by the change in the live exterior area
at the two bond endpoints. -/
theorem area_current_variation_bound (a b : Profile CubicSite) (z : ℂ)
    (hz : Complex.normSq z = 1) (i : CubicSite) (d : LeanDirac.C19Neighbor) :
    let j := infiniteC19.neighbor i d
    |areaCurrent b i d - areaCurrent a i d| ≤
      (2 * LeanDirac.c19Weight d / 361) *
        (‖b i - z * a i‖ * ‖b j‖ + ‖a i‖ * ‖b j - z * a j‖) := by
  let j := infiniteC19.neighbor i d
  have hz' : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  have hc : cross (b i) (b j) - cross (z * a i) (z * a j) =
      cross (b i - z * a i) (b j) + cross (z * a i) (b j - z * a j) := by
    simp [cross, Complex.mul_im, Complex.mul_re]
    ring
  have hb (x y : ℂ) : |cross x y| ≤ ‖x‖ * ‖y‖ := by
    exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have hw : 0 ≤ 2 * LeanDirac.c19Weight d / 361 :=
    div_nonneg (mul_nonneg (by norm_num) (LeanDirac.c19_weight_positive d).le) (by norm_num)
  change |areaCurrent b i d - areaCurrent a i d| ≤ _
  rw [← area_current_rotate a z hz i d]
  unfold areaCurrent
  change |(2 * LeanDirac.c19Weight d / 361) * cross (b i) (b j) -
      (2 * LeanDirac.c19Weight d / 361) * cross (z * a i) (z * a j)| ≤ _
  rw [← mul_sub, hc, abs_mul, abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  refine (abs_add_le _ _).trans (add_le_add (hb _ _) ?_)
  simpa only [norm_mul, hz', one_mul] using hb (z * a i) (b j - z * a j)

/-- The full torque on the carrier mismatch after rotating out the
prepared rest phase. This is computed from the live native fields. -/
def carrierInput (h : ℝ) (z : ℂ) (live : History) (i : CubicSite) (n : ℕ) : ℂ :=
  (star z) ^ (n + 1) * ((h : ℂ) ^ 2 *
    (psiForce infiniteC19 (live (n + 1)).1 (live (n + 1)).2 i + 361 * (live (n + 1)).1 i))

/-- The opposite carrier oscillation turns accumulation of the live force
into an endpoint and total-variation estimate on every finite interval. -/
theorem live_carrier_variation_bound (h : ℝ) (hh : 0 < h) (hhmax : h ≤ 1 / 16)
    (p0 c0 p1 c1 : Profile CubicSite) (n : ℕ) (i : CubicSite) :
    let live := polarizedHistory h p0 c0 p1 c1
    let z := carrierStep h
    let p := fun j => (live j).1
    let f := carrierInput h z live i
    ‖carrierMismatch p z n i‖ ≤ ‖carrierMismatch p z 0 i‖ +
      (‖f 0‖ + ‖f n‖ + inputVariation f n) / (30 * h) := by
  let live := polarizedHistory h p0 c0 p1 c1
  let z := carrierStep h
  let p := fun j => (live j).1
  let f := carrierInput h z live i
  let w := (star z) ^ 2
  let g := fun j => (star z) ^ j * carrierMismatch p z j i
  have hst : 0 ≤ centeredPhaseRateSq h 361 := by
    have hh2 := pow_le_pow_left₀ hh.le hhmax 2
    unfold centeredPhaseRateSq
    linarith
  have hz : Carrier h z (carrierFrequency h) := carrier_exact h hst
  have hw : ‖w‖ = 1 := by simp only [w, norm_pow, norm_star, hz.unit, one_pow]
  have ht (j : ℕ) : g (j + 1) = w * g j + f j := by
    have hr := live_carrier_mismatch_step h hz p0 c0 p1 c1 j i
    change carrierMismatch p z (j + 1) i =
      star z * carrierMismatch p z j i + (h : ℂ) ^ 2 *
        (psiForce infiniteC19 (p (j + 1)) (live (j + 1)).2 i + 361 * p (j + 1) i) at hr
    dsimp only [g, w, f, carrierInput]
    rw [hr, pow_succ]
    ring
  have hprod : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz.unit]
    norm_num
  have hgap : 30 * h ≤ ‖1 - w‖ := by
    have hx : 1 - w = (z - star z) * star z := by
      change 1 - (star z) ^ 2 = (z - star z) * star z
      rw [sub_mul, hprod, pow_two]
    rw [hx, norm_mul, norm_star, hz.unit, mul_one]
    have him : (z - star z).im = 2 * z.im := by simp [Complex.sub_im]; ring
    have ha := Complex.abs_im_le_norm (z - star z)
    rw [him, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha
    exact (show 30 * h ≤ 2 * |z.im| by
      linarith only [canonical_carrier_im_lower h hh hhmax]).trans ha
  let R := ‖f 0‖ + ‖f n‖ + inputVariation f n
  have hR : 0 ≤ R := by
    dsimp [R, inputVariation]
    positivity
  have hg (j : ℕ) : ‖g j‖ = ‖carrierMismatch p z j i‖ := by
    simp only [g, norm_mul, norm_pow, norm_star, hz.unit, one_pow, one_mul]
  have hden : 0 < ‖1 - w‖ := lt_of_lt_of_le (by positivity : 0 < 30 * h) hgap
  change ‖carrierMismatch p z n i‖ ≤ ‖carrierMismatch p z 0 i‖ + R / (30 * h)
  rw [← hg n, ← hg 0]
  calc
    ‖g n‖ ≤ ‖g 0‖ + R / ‖1 - w‖ := by
      have hlinear : ‖1 - w‖ * ‖g n‖ ≤ ‖1 - w‖ * (‖g 0‖ + R / ‖1 - w‖) := by
        rw [mul_add, mul_comm ‖1 - w‖ (R / ‖1 - w‖), div_mul_cancel₀ _ hden.ne']
        exact rotation_input_variation_bound hw ht n
      exact le_of_mul_le_mul_left hlinear hden
    _ ≤ _ := add_le_add_right
      (div_le_div_of_nonneg_left hR (by positivity) hgap) _

/-- The exact density correction has the required order ε⁶ if the live
demodulated force has the stated endpoint and variation budget. This
isolates a sufficient native estimate without assuming the density
correction itself. -/
theorem live_density_error_of_force_variation (h eps P A B : ℝ)
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (p0 c0 p1 c1 : Profile CubicSite) (n : ℕ) (i : CubicSite)
    (hamplitude : ‖(polarizedHistory h p0 c0 p1 c1 n).1 i‖ ≤ eps ^ 2 * P)
    (hlaunch : ‖carrierMismatch (fun j => (polarizedHistory h p0 c0 p1 c1 j).1)
      (carrierStep h) 0 i‖ ≤ h * eps ^ 4 * A)
    (hforce :
      let f := carrierInput h (carrierStep h) (polarizedHistory h p0 c0 p1 c1) i
      ‖f 0‖ + ‖f n‖ + inputVariation f n ≤ (30 * h) * (h * eps ^ 4 * B)) :
    let p := fun j => (polarizedHistory h p0 c0 p1 c1 j).1
    |carrierDensity p (carrierStep h) n i - Complex.normSq (p n i)| ≤
      eps ^ 6 * P * (A + B) / 15 := by
  let live := polarizedHistory h p0 c0 p1 c1
  let p := fun j => (live j).1
  let z := carrierStep h
  let f := carrierInput h z live i
  have hg : 15 * h ≤ |z.im| := canonical_carrier_im_lower h hh hhmax
  have hpos : 0 < |z.im| := (show 0 < 15 * h by positivity).trans_le hg
  have hb : (‖f 0‖ + ‖f n‖ + inputVariation f n) / (30 * h) ≤ h * eps ^ 4 * B :=
    (div_le_iff₀ (show 0 < 30 * h by positivity)).2 (by
      simpa only [mul_comm (30 * h)] using hforce)
  have hv := add_le_add hlaunch hb
  have hd : ‖carrierMismatch p z n i‖ ≤ h * eps ^ 4 * (A + B) := by
    exact (live_carrier_variation_bound h hh hhmax p0 c0 p1 c1 n i).trans (hv.trans_eq (by ring))
  change |carrierDensity p z n i - Complex.normSq (p n i)| ≤ _
  calc
    _ ≤ ‖p n i‖ * ‖carrierMismatch p z n i‖ / |z.im| :=
      carrier_density_error_bound p z (abs_pos.mp hpos) n i
    _ ≤ (eps ^ 2 * P) * (h * eps ^ 4 * (A + B)) / |z.im| :=
      div_le_div_of_nonneg_right
        (mul_le_mul hamplitude hd (norm_nonneg _) (by positivity)) hpos.le
    _ ≤ (eps ^ 2 * P) * (h * eps ^ 4 * (A + B)) / (15 * h) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hg
    _ = _ := by field_simp

end
end C19SchrodingerPoisson
