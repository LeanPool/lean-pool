/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import LeanPool.MandelbrotLocalConnectivity.FlowA
public import LeanPool.MandelbrotLocalConnectivity.ParaJB
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Attracting petals and Fatou coordinates

`P(u) = u + u^(N+1) g(u)` near `0`, `g(0) = A ≠ 0`, `N ≥ 1` (`ParaJ.Par P g N A`). The attraction
vectors are the `v` with `N A v^N = -1`.
* `psi N v Z = v Z^(-1/N)`: the inverse branches of `Zc N A u = -1/(N A u^N)`;
* `Pet N v R = psi N v (V R)`: the petals; they are open and disjoint for different `v`
  (`Pet_open`, `Pet_disj`);
* **`Par.flower`** (Leau-Fatou, attracting half): for some `R` the petals are mapped into
  themselves, their orbits tend to `0` from the direction `v`, every orbit that tends to `0`
  without meeting it enters
  one of them, and on each petal there is an injective holomorphic Fatou coordinate `φ v`, `φ(P u)
  = φ(u) + 1`, with image containing a right half-plane.

The proof is written out in `notes-review/Flower-proof.md`, sections 1-3.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Flw
open MLC.ParaJ (Zc Par inv_pow_near Zc_mul)

variable {P g : ℂ → ℂ} {N : ℕ} {A v v' Z u : ℂ} {R : ℝ}

/-! ## 1. The branches -/

lemma V_slit (hR : 0 ≤ R) (h : Z ∈ V R) : Z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! hc
  have h1 : R < Z.re + |Z.im| := h
  rw [hc.2, abs_zero] at h1; linarith [hc.1]

/-- the angle of the sector -/
lemma V_arg (h : Z ∈ V 0) : |arg Z| < 3 * Real.pi / 4 :=
  by
  have h1 : 0 < Z.re + |Z.im| := h
  have hZ : Z ≠ 0 := slitPlane_ne_zero (V_slit le_rfl h)
  have hn := norm_pos_iff.2 hZ
  have hpi := Real.pi_pos
  by_contra! hc
  have hle : |arg Z| ≤ Real.pi := abs_arg_le_pi Z
  have h2 : Z.re = ‖Z‖ * Real.cos |arg Z| := by
    rw [Real.cos_abs, norm_mul_cos_arg]
  have h3 : |Z.im| = ‖Z‖ * Real.sin |arg Z| := by
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi hle, ← norm_mul_sin_arg Z,
      abs_mul, abs_of_pos hn]
  have h4 : Real.cos |arg Z| ≤ Real.cos (3 * Real.pi / 4) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle hc
  have h5 : Real.sin |arg Z| ≤ Real.sin (Real.pi / 4) := by
    rw [← Real.sin_pi_sub];
    exact
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith)
  have h6 : Real.cos (3 * Real.pi / 4) = -Real.sin (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
  rw [h2, h3] at h1
  have h7 : ‖Z‖ * (Real.cos |arg Z| + Real.sin |arg Z|) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith)
  linarith

/-- the inverse branches of `Zc` -/
noncomputable def psi (N : ℕ) (v Z : ℂ) : ℂ := v * Z ^ (-(1 / (N : ℂ)))

/-- the attraction vectors -/
def Att (N : ℕ) (A v : ℂ) : Prop := N * A * v ^ N = -1

lemma Att.ne (h : Att N A v) (hN : 0 < N) : v ≠ 0 := fun e => by
  unfold Att at h; rw [e, zero_pow hN.ne', mul_zero] at h; norm_num at h

lemma root_pow (hN : 0 < N) (_hZ : Z ≠ 0) : (Z ^ (-(1 / (N : ℂ)))) ^ N = Z⁻¹ := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← cpow_nat_mul, show (N : ℂ) * -(1 / N) = -1 by field_simp, cpow_neg_one]

lemma Zc_psi (hN : 0 < N) (hv : Att N A v) (hZ : Z ≠ 0) : Zc N A (psi N v Z) = Z := by
  unfold Att at hv
  rw [Zc, psi, mul_pow, root_pow hN hZ, ← mul_assoc, hv, neg_one_mul, inv_neg, neg_neg, inv_inv]

lemma psi_ne (hN : 0 < N) (hv : Att N A v) (hZ : Z ≠ 0) : psi N v Z ≠ 0 :=
  mul_ne_zero (hv.ne hN) (by rw [Ne, cpow_eq_zero_iff]; tauto)

lemma psi_norm (_hN : 0 < N) (v : ℂ) (hZ : Z ≠ 0) :
    ‖psi N v Z‖ = ‖v‖ * ‖Z‖ ^ (-(1 / (N : ℝ))) := by
  rw [psi, norm_mul, show (-(1 / (N : ℂ))) = ((-(1 / (N : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_of_ne_zero hZ, ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]

lemma psi_deriv (hN : 0 < N) (v : ℂ) (hZ : Z ∈ slitPlane) :
    HasDerivAt (psi N v) (-(psi N v Z) / (N * Z)) Z :=
  by
  have hZ0 := slitPlane_ne_zero hZ
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := ((hasDerivAt_id Z).cpow_const (c := -(1 / (N : ℂ))) hZ).const_mul v
  refine h.congr_deriv ?_
  rw [psi, id, cpow_sub _ _ hZ0, cpow_one]; field_simp

/-- every point is on one branch -/
lemma exists_att (hN : 0 < N) (hA : A ≠ 0) (hu : u ≠ 0) :
    ∃ v, Att N A v ∧ u = psi N v (Zc N A u) :=
  by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have huN := pow_ne_zero N hu
  have hZ : Zc N A u ≠ 0 := by rw [Zc]; exact neg_ne_zero.2 (inv_ne_zero (mul_ne_zero (mul_ne_zero
      hNc hA) huN))
  have h1 : (Zc N A u) ^ (-(1 / (N : ℂ))) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  refine ⟨u / (Zc N A u) ^ (-(1 / (N : ℂ))), ?_, by rw [psi, div_mul_cancel₀ _ h1]⟩
  rw [Att, div_pow, root_pow hN hZ, div_inv_eq_mul, Zc]; field_simp

/-- a petal -/
noncomputable def Pet (N : ℕ) (v : ℂ) (R : ℝ) : Set ℂ := psi N v '' V R

lemma psi_diff (hN : 0 < N) (v : ℂ) (hR : 0 ≤ R) : DifferentiableOn ℂ (psi N v) (V R) :=
  fun _ hZ => (psi_deriv hN v (V_slit hR hZ)).differentiableAt.differentiableWithinAt

lemma psi_inj (hN : 0 < N) (hv : Att N A v) (hR : 0 ≤ R) : InjOn (psi N v) (V R) :=
  fun Z hZ Z' hZ' h => by
  rw [← Zc_psi hN hv (slitPlane_ne_zero (V_slit hR hZ)), h,
    Zc_psi hN hv (slitPlane_ne_zero (V_slit hR hZ'))]

lemma Pet_open (hN : 0 < N) (hv : Att N A v) (hR : 0 ≤ R) : IsOpen (Pet N v R) :=
  TauCeti.isOpen_image_of_differentiableOn_of_injOn (V_open R) (psi_diff hN v hR)
    (psi_inj hN hv hR)

lemma Pet_disj (hN : 0 < N) (hv : Att N A v) (hv' : Att N A v') (hR : 0 ≤ R)
    (hne : v ≠ v') : Disjoint (Pet N v R) (Pet N v' R) :=
  by
  rw [Set.disjoint_left]
  rintro _ ⟨Z, hZ, rfl⟩ ⟨Z', hZ', h⟩
  have h0 := slitPlane_ne_zero (V_slit hR hZ)
  have h1 : Z' = Z := by
    rw [← Zc_psi hN hv' (slitPlane_ne_zero (V_slit hR hZ')), h, Zc_psi hN hv h0]
  rw [h1, psi, psi] at h
  exact hne (mul_right_cancel₀ (by rw [Ne, cpow_eq_zero_iff]; tauto) h).symm

lemma mem_Pet (hN : 0 < N) (hv : Att N A v) (hR : 0 ≤ R) (h : u ∈ Pet N v R) :
    u ≠ 0 ∧ Zc N A u ∈ V R ∧ psi N v (Zc N A u) = u :=
  by
  obtain ⟨Z, hZ, rfl⟩ := h
  have h0 := slitPlane_ne_zero (V_slit hR hZ)
  rw [Zc_psi hN hv h0]; exact ⟨psi_ne hN hv h0, hZ, rfl⟩

lemma exists_Pet (hN : 0 < N) (hA : A ≠ 0) (hu : u ≠ 0) (h : Zc N A u ∈ V R) :
    ∃ v, Att N A v ∧ u ∈ Pet N v R :=
  by
  obtain ⟨v, h1, h2⟩ := exists_att hN hA hu
  exact ⟨v, h1, _, h, h2.symm⟩

/-- the branch does not change along small steps -/
lemma psi_step (hN : 0 < N) (v : ℂ) :
    ∃ δ > 0,
      ∀ h : ℂ, ‖h‖ < δ → ∀ Z ∈ V 0, psi N v (Z * ((1 + h) ^ N)⁻¹) = psi N v Z * (1 + h) :=
  by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi := Real.pi_pos
  have h1 : ContinuousAt (fun h : ℂ => log (1 + h)) 0 :=
    by
    refine ContinuousAt.clog (by fun_prop) ?_
    rw [add_zero]; exact one_mem_slitPlane
  have h2 : ∀ᶠ h in 𝓝 (0 : ℂ), ‖log (1 + h)‖ < Real.pi / (4 * N) ∧ (1 : ℂ) + h ≠ 0 :=
    by
    have h3 := h1.norm.tendsto
    rw [add_zero, log_one, norm_zero] at h3
    refine (h3.eventually (gt_mem_nhds (by positivity))).and ?_
    have h4 : ContinuousAt (fun h : ℂ => 1 + h) 0 := by fun_prop
    exact h4.eventually_ne (by simp)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨δ, hδ, fun h hh Z hZ => ?_⟩
  obtain ⟨h4, h5⟩ := h3 h (mem_ball_zero_iff.2 hh)
  have hZ0 := slitPlane_ne_zero (V_slit le_rfl hZ)
  set l := log (1 + h) with hl
  have h6 : Z * ((1 + h) ^ N)⁻¹ = exp (log Z - N * l) := by
    rw [exp_sub, exp_log hZ0, exp_natCast_mul, hl, exp_log h5]; rfl
  have h7 : |(N * l).im| < Real.pi / 4 :=
    by
    have h8 := abs_im_le_norm (N * l)
    rw [norm_mul, Complex.norm_natCast] at h8
    have h9 : N * ‖l‖ < N * (Real.pi / (4 * N)) := mul_lt_mul_of_pos_left h4 hN0
    rw [show (N : ℝ) * (Real.pi / (4 * N)) = Real.pi / 4 by field_simp] at h9
    linarith
  have h8 := V_arg hZ
  have h9 : log (Z * ((1 + h) ^ N)⁻¹) = log Z - N * l :=
    by
    have e1 := abs_lt.1 h7; have e2 := abs_lt.1 h8
    rw [h6, log_exp] <;> rw [sub_im, log_im] <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have h10 : Z * ((1 + h) ^ N)⁻¹ ≠ 0 := by rw [h6]; exact exp_ne_zero _
  rw [psi, psi, cpow_def_of_ne_zero h10, cpow_def_of_ne_zero hZ0, h9, mul_assoc]
  congr 1
  conv_rhs => rw [← exp_log h5]
  rw [← exp_add]; congr 1; rw [← hl]; field_simp; ring

/-! ## 2. The error term -/

/-- `Z(P u) = Z(u) + 1 + b(u)` with `b` analytic at `0` and `b(0) = 0` -/
lemma Par.err (E : Par P g N A) :
    ∃ b : ℂ → ℂ,
      AnalyticAt ℂ b 0 ∧ b 0 = 0 ∧ ∀ᶠ u in 𝓝 0, u ≠ 0 → Zc N A (P u) = Zc N A u + 1 + b u :=
  by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast E.hN.ne'
  let q : ℂ → ℂ := fun h => ((1 + h) ^ N)⁻¹
  have hq : AnalyticAt ℂ q 0 := by
    refine AnalyticAt.inv ((analyticAt_const.add analyticAt_id).pow N) (by simp)
  have hqd : deriv q 0 = -N :=
    by
    have h2 : HasDerivAt (fun h : ℂ => (1 + h) ^ N) (N * (1 + 0) ^ (N - 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_add 1).pow N
    have h3 := (h2.inv (by simp)).deriv
    have e : q = (fun h : ℂ => (1 + h) ^ N)⁻¹ := rfl
    rw [e, h3]; simp
  have hk : AnalyticAt ℂ (dslope q 0) 0 :=
    by
    obtain ⟨p, hp⟩ := hq
    exact ⟨_, hp.dslope_fslope⟩
  have hun : AnalyticAt ℂ (fun u : ℂ => u ^ N * g u) 0 := (analyticAt_id.pow N).mul E.an
  have hu0 : (fun u : ℂ => u ^ N * g u) 0 = 0 := by simp [E.hN.ne']
  refine ⟨fun u => -(N * A)⁻¹ * g u * dslope q 0 (u ^ N * g u) - 1, ?_, ?_, ?_⟩
  · exact
      ((analyticAt_const.mul E.an).mul
            (AnalyticAt.comp_of_eq (g := dslope q 0) (f := fun u : ℂ => u ^ N * g u) hk hun
              hu0)).sub
        analyticAt_const
  · change -(N * A)⁻¹ * g 0 * dslope q 0 (0 ^ N * g 0) - 1 = 0
    rw [zero_pow E.hN.ne', zero_mul, dslope_same, hqd, E.g0]
    have := E.hA; field_simp; ring
  · filter_upwards [E.eq] with u hu hu0
    have h1 : P u = u * (1 + u ^ N * g u) := by rw [hu]; ring
    have h2 := sub_smul_dslope q 0 (u ^ N * g u)
    rw [sub_zero, smul_eq_mul, show q 0 = 1 by simp [q]] at h2
    have h3 : ((1 + u ^ N * g u) ^ N)⁻¹ = 1 + u ^ N * g u * dslope q 0 (u ^ N * g u) := by
      rw [h2]; change _ = 1 + (((1 + u ^ N * g u) ^ N)⁻¹ - 1); ring
    have h4 : Zc N A u * u ^ N = -(N * A)⁻¹ :=
      by
      have := pow_ne_zero N hu0; have := E.hA
      rw [Zc]; field_simp
    rw [h1, Zc_mul, h3]
    linear_combination g u * dslope q 0 (u ^ N * g u) * h4

/-! ## 3. The petals -/

/-- `P` is injective near `0` -/
lemma Par.inj (E : Par P g N A) : ∃ ρ > 0, InjOn P (ball 0 ρ) :=
  by
  have h1 : AnalyticAt ℂ (fun u => u + u ^ (N + 1) * g u) 0 :=
    analyticAt_id.add ((analyticAt_id.pow _).mul E.an)
  have h2 : HasStrictDerivAt (fun u => u + u ^ (N + 1) * g u) 1 0 :=
    by
    have h3 := h1.hasStrictDerivAt
    have h4 :
      HasDerivAt (fun u => u + u ^ (N + 1) * g u)
        (1 + (((N + 1 : ℕ) : ℂ) * 0 ^ N * g 0 + 0 ^ (N + 1) * deriv g 0)) 0 :=
      (hasDerivAt_id (0 : ℂ)).add
        ((hasDerivAt_pow (N + 1) (0 : ℂ)).mul E.an.differentiableAt.hasDerivAt)
    rw [h4.deriv] at h3; simpa [E.hN.ne'] using h3
  have h3 : HasStrictDerivAt P 1 0 :=
    h2.congr_of_eventuallyEq (by filter_upwards [E.eq] with u hu using hu.symm)
  have h4 := (h3.hasStrictFDerivAt_equiv one_ne_zero)
  obtain ⟨ρ, hρ, h5⟩ :=
    Metric.nhds_basis_ball.mem_iff.1
      (h4.toOpenPartialHomeomorph P |>.open_source.mem_nhds
        h4.mem_toOpenPartialHomeomorph_source)
  exact ⟨ρ, hρ, (h4.toOpenPartialHomeomorph P).injOn.mono h5⟩

/-- the direction of an orbit -/
def Dr (P : ℂ → ℂ) (N : ℕ) (v u : ℂ) : Prop :=
  Tendsto (fun k : ℕ => (((k : ℝ) ^ (1 / (N : ℝ)) : ℝ) : ℂ) * P^[k] u) atTop (𝓝 v)

/-- the conclusions of the flower theorem for attracting petals of size `R` -/
structure Petals (P : ℂ → ℂ) (N : ℕ) (A : ℂ) (R : ℝ) (φ : ℂ → ℂ → ℂ) : Prop where
  R0 : 0 < R
  maps : ∀ v, Att N A v → MapsTo P (Pet N v R) (Pet N v R)
  dir : ∀ v, Att N A v → ∀ u ∈ Pet N v R, Dr P N v u
  absorb :
    ∀ u : ℕ → ℂ,
      (∀ k, u (k + 1) = P (u k)) →
        (∀ k, u k ≠ 0) →
          Tendsto u atTop (𝓝 0) → ∃ v, Att N A v ∧ ∀ᶠ k in atTop, u k ∈ Pet N v R
  hol : ∀ v, Att N A v → DifferentiableOn ℂ (φ v) (Pet N v R)
  inj : ∀ v, Att N A v → InjOn (φ v) (Pet N v R)
  abel : ∀ v, Att N A v → ∀ u ∈ Pet N v R, φ v (P u) = φ v u + 1
  half : ∃ R' : ℝ, ∀ v, Att N A v → ∀ w : ℂ, R' < w.re → ∃ u ∈ Pet N v R, φ v u = w

/-- **The Leau-Fatou flower theorem**, attracting petals with holomorphic Fatou coordinates, in
any neighbourhood `ball 0 ρ₀`. -/
theorem Par.flower (E : Par P g N A) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : ∃ R φ, Petals P N A R φ ∧ ∀ v,
    Att N A v → Pet N v R ⊆ ball 0 ρ₀ := by
  have hN := E.hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨b, hb, hb0, hbe⟩ := Par.err E
  obtain ⟨ρ₁, hρ₁, hPi⟩ := Par.inj E
  -- the finite set of attraction vectors has one norm
  obtain ⟨ν, hν0, hν⟩ : ∃ ν > 0, ∀ v, Att N A v → ‖v‖ = ν := by
    refine ⟨((N * ‖A‖)⁻¹) ^ (1 / (N : ℝ)), Real.rpow_pos_of_pos (inv_pos.2 E.NA_pos) _,
        fun v hv => ?_⟩
    have h1 : N * ‖A‖ * ‖v‖ ^ N = 1 := by
      have := congrArg norm hv
      rwa [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_neg, norm_one] at this
    rw [show (N * ‖A‖)⁻¹ = ‖v‖ ^ N from inv_eq_of_mul_eq_one_right h1, one_div,
        Real.pow_rpow_inv_natCast (norm_nonneg _) hN.ne']
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ v, ∀ h : ℂ, ‖h‖ < δ → ∀ Z ∈ V 0, psi N v (Z * ((1 + h) ^ N)⁻¹)
      = psi N v Z * (1 + h) := by
    obtain ⟨δ, hδ, h1⟩ := psi_step hN 1
    refine ⟨δ, hδ, fun v h hh Z hZ => ?_⟩
    have := h1 h hh Z hZ
    simp only [psi, one_mul] at this ⊢
    rw [this]; ring
  -- a neighbourhood in which everything holds
  have hh0 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u ^ N * g u‖ < δ := by
    have h1 : ContinuousAt (fun u : ℂ => ‖u ^ N * g u‖) 0 := ((continuousAt_id.pow N).mul
        E.an.continuousAt).norm
    exact h1.tendsto.eventually (gt_mem_nhds (by simpa [hN.ne'] using hδ))
  have hbs : ∀ᶠ u in 𝓝 (0 : ℂ), ‖b u‖ < 1 / 4 := by
    have := hb.continuousAt.norm.tendsto; rw [hb0, norm_zero] at this; exact this.eventually
        (gt_mem_nhds (by norm_num))
  have hbd : ∀ᶠ u in 𝓝 (0 : ℂ), ‖deriv b u‖ < ‖deriv b 0‖ + 1 :=
      hb.deriv.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ρ₂, hρ₂, hall⟩ := Metric.eventually_nhds_iff_ball.1 (hbe.and (E.eq.and (hh0.and (hbs.and
      (hbd.and hb.eventually_analyticAt)))))
  set ρ := min ρ₀ (min ρ₁ ρ₂) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ (lt_min hρ₁ hρ₂)
  have hsub1 : ball (0 : ℂ) ρ ⊆ ball 0 ρ₀ := ball_subset_ball (min_le_left _ _)
  have hsub2 : ball (0 : ℂ) ρ ⊆ ball 0 ρ₁ := ball_subset_ball ((min_le_right _ _).trans
      (min_le_left _ _))
  have hsub3 : ball (0 : ℂ) ρ ⊆ ball 0 ρ₂ := ball_subset_ball ((min_le_right _ _).trans
      (min_le_right _ _))
  -- the coordinate at infinity
  have hsm : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ v, Att N A v → ∀ Z : ℂ, M ≤ ‖Z‖ → ‖psi N v Z‖ < ε :=
      fun ε hε => by
    have h1 : Tendsto (fun x : ℝ => ν * x ^ (-(1 / (N : ℝ)))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < 1 / (N : ℝ) by positivity)).const_mul ν; rwa
          [mul_zero] at this
    obtain ⟨M, hM⟩ := (h1.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max M 1, by positivity, fun v hv Z hZ => ?_⟩
    have hZ0 : Z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le ((le_max_right _ _).trans hZ))
    rw [psi_norm hN v hZ0, hν v hv]; exact hM _ ((le_max_left _ _).trans hZ)
  obtain ⟨M, hM0, hM⟩ := hsm ρ hρ0
  set R₀ := 2 * M with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  have hbig : ∀ Z ∈ V R₀, M ≤ ‖Z‖ := fun Z hZ => by have := V_norm hZ; linarith
  have hball : ∀ v, Att N A v → ∀ Z ∈ V R₀, psi N v Z ∈ ball (0 : ℂ) ρ := fun v hv Z hZ =>
      mem_ball_zero_iff.2 (hM v hv Z (hbig Z hZ))
  -- the conjugacy
  have hF : ∀ v, Att N A v → ∀ Z ∈ V R₀, P (psi N v Z) = psi N v (Fm (fun Z => b (psi N v Z)) Z)
      := fun v hv Z hZ => by
    have hZ0 := slitPlane_ne_zero (V_slit hR₀0.le hZ)
    obtain ⟨e1, e2, e3, -⟩ := hall _ (hsub3 (hball v hv Z hZ))
    have e4 := e1 (psi_ne hN hv hZ0)
    rw [Zc_psi hN hv hZ0] at e4
    have e5 : P (psi N v Z) = psi N v Z * (1 + psi N v Z ^ N * g (psi N v Z)) := by rw [e2]; ring
    rw [show Fm (fun Z => b (psi N v Z)) Z = Zc N A (P (psi N v Z)) from e4.symm, e5, Zc_mul,
        Zc_psi hN hv hZ0, hδs v _ e3 Z (V_mono hR₀0.le hZ)]
  set C := (‖deriv b 0‖ + 1) * (ν / N) with hC
  have hp1 : (1 : ℝ) < 1 + 1 / N := by have : 0 < 1 / (N : ℝ) := by positivity
                                       linarith
  have hAb : ∀ v, Att N A v → Abel (fun Z => b (psi N v Z)) R₀ C (1 + 1 / N) := fun v hv => by
    have hdb : ∀ Z ∈ V R₀, HasDerivAt (fun Z => b (psi N v Z)) (deriv b (psi N v Z)
        * (-(psi N v Z) / (N * Z))) Z := fun Z hZ => by
      obtain ⟨-, -, -, -, -, e⟩ := hall _ (hsub3 (hball v hv Z hZ))
      exact e.differentiableAt.hasDerivAt.comp Z (psi_deriv hN v (V_slit hR₀0.le hZ))
    refine ⟨hR₀0, by positivity, hp1, fun Z hZ => (hdb Z
        hZ).differentiableAt.differentiableWithinAt, fun Z hZ => (hall _ (hsub3 (hball v hv Z
        hZ))).2.2.2.1.le, fun Z hZ => ?_, fun ε hε => ?_⟩
    · have hZ0 := slitPlane_ne_zero (V_slit hR₀0.le hZ)
      have hZn := norm_pos_iff.2 hZ0
      rw [(hdb Z hZ).deriv, norm_mul, norm_div, norm_neg, norm_mul, Complex.norm_natCast,
          psi_norm hN v hZ0, hν v hv, hC, neg_add, Real.rpow_add hZn, Real.rpow_neg_one]
      have := (hall _ (hsub3 (hball v hv Z hZ))).2.2.2.2.1.le
      calc _ ≤ (‖deriv b 0‖ + 1) * (ν * ‖Z‖ ^ (-(1 / (N : ℝ))) / (N * ‖Z‖)) := by gcongr
        _ = _ := by field_simp
    · have h1 := hb.continuousAt.norm.tendsto
      rw [hb0, norm_zero] at h1
      obtain ⟨ε', hε', h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually (gt_mem_nhds hε))
      obtain ⟨M', -, hM'⟩ := hsm ε' hε'
      exact ⟨M', fun Z _ hZ => (h2 _ (mem_ball_zero_iff.2 (hM' v hv Z hZ))).le⟩
  -- one size for all attraction vectors
  have hfin : {v | Att N A v}.Finite := by
    have hp : (Polynomial.C (N * A) * Polynomial.X ^ N + 1 : Polynomial ℂ) ≠ 0 := fun h => by
      have := congrArg (Polynomial.eval 0) h
      simp [hN.ne'] at this
    refine (Polynomial.finite_setOfPred_isRoot hp).subset fun v hv => ?_
    have hv' : N * A * v ^ N = -1 := hv
    simp only [mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hv']; ring
  have hco : ∀ v, ∃ (R : ℝ) (φ : ℂ → ℂ) (R' : ℝ), Att N A v → R₀ ≤ R ∧ DifferentiableOn ℂ φ (V R)
      ∧ (∀ Z ∈ V R, φ (Fm (fun Z => b (psi N v Z)) Z) = φ Z + 1) ∧ InjOn φ (V R) ∧
      ∀ w : ℂ, R' < w.re → ∃ Z ∈ V R, φ Z = w ∧ ‖w‖ / 2 ≤ Z.re + |Z.im| := fun v => by
    by_cases hv : Att N A v
    · obtain ⟨R, hR, φ, h1, h2, h3, R', -, h4⟩ := (hAb v hv).exists_coord
      refine ⟨R, φ, R', fun _ => ⟨hR, h1, h2, h3 fun Z hZ Z' hZ' h => ?_, h4⟩⟩
      have hZ := V_mono hR hZ; have hZ' := V_mono hR hZ'
      have h5 : P (psi N v Z) = P (psi N v Z') := by rw [hF v hv Z hZ, hF v hv Z' hZ', h]
      exact psi_inj hN hv hR₀0.le hZ hZ' (hPi (hsub2 (hball v hv Z hZ)) (hsub2 (hball v hv Z'
          hZ')) h5)
    · exact ⟨0, id, 0, fun h => absurd h hv⟩
  choose Rf φf R'f hco using hco
  obtain ⟨R₁, hR₁⟩ := (hfin.image Rf).bddAbove
  have hR₁' : ∀ v, Att N A v → Rf v ≤ max R₀ R₁ := fun v hv => (hR₁ (mem_image_of_mem _ hv)).trans
      (le_max_right _ _)
  obtain ⟨R₂, hR₂⟩ := (hfin.image fun v => R'f v).bddAbove
  set R := max R₀ R₁ with hR
  have hRR : R₀ ≤ R := le_max_left _ _
  have hR0 : 0 < R := hR₀0.trans_le hRR
  have hVs : ∀ v, Att N A v → V R ⊆ V (Rf v) := fun v hv => V_mono (hR₁' v hv)
  have hiter : ∀ v, Att N A v → ∀ Z ∈ V R, ∀ k, P^[k] (psi N v Z) = psi N v ((Fm (fun Z => b (psi
      N v Z)))^[k] Z) := fun v hv Z hZ k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hF v hv _ ((hAb v hv).iter' (V_mono hRR
        hZ) k), Function.iterate_succ_apply']
  have hφp : ∀ v, Att N A v → ∀ u ∈ Pet N v R, Zc N A u ∈ V R := fun v hv u hu => (mem_Pet hN hv
      hR0.le hu).2.1
  refine ⟨R, fun v u => φf v (Zc N A u), ⟨hR0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro v hv _ ⟨Z, hZ, rfl⟩
    exact ⟨_, V_mono (by linarith) ((hAb v hv).step hRR hZ), (hF v hv Z (V_mono hRR hZ)).symm⟩
  · rintro v hv _ ⟨Z, hZ, rfl⟩
    have hs := (hAb v hv).speed (V_mono hRR hZ)
    have h1 : Tendsto (fun k : ℕ => v * ((Fm (fun Z => b (psi N v Z)))^[k] Z / k)
        ^ (-(1 / (N : ℂ)))) atTop (𝓝 v) := by
      have h2 := ((continuousAt_cpow_const (a := (1 : ℂ)) (b := -(1 / (N : ℂ)))
          one_mem_slitPlane).tendsto.comp hs).const_mul v
      rwa [one_cpow, mul_one] at h2
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    set Zk := (Fm (fun Z => b (psi N v Z)))^[k] Z
    rw [hiter v hv Z hZ k]
    change v * (Zk / k) ^ (-(1 / (N : ℂ))) = _ * (v * Zk ^ (-(1 / (N : ℂ))))
    have h3 : Zk = ((k : ℝ) : ℂ) * (Zk / k) := by push_cast; field_simp
    have h4 : Zk ^ (-(1 / (N : ℂ))) = ((k : ℝ) : ℂ) ^ (-(1 / (N : ℂ))) * (Zk / k)
        ^ (-(1 / (N : ℂ))) := by
      conv_lhs => rw [h3]
      refine mul_cpow ?_ _
      rw [arg_ofReal_of_nonneg hk0.le, zero_add]; exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
    have h5 : (((k : ℝ) ^ (1 / (N : ℝ)) : ℝ) : ℂ) * ((k : ℝ) : ℂ) ^ (-(1 / (N : ℂ))) = 1 := by
      rw [ofReal_cpow hk0.le, cpow_neg, show ((1 / (N : ℝ) : ℝ) : ℂ) = 1 / (N : ℂ)
          by push_cast; rfl]
      exact mul_inv_cancel₀ (by rw [Ne, cpow_eq_zero_iff]; push_cast; tauto)
    rw [h4]; linear_combination (-(v * (Zk / k) ^ (-(1 / (N : ℂ))))) * h5
  · intro u hu hu0 hl
    have h1 := E.absorb R hu hu0 hl
    obtain ⟨K, hK⟩ := h1.exists_forall_of_atTop
    obtain ⟨v, hv, h2⟩ := exists_Pet hN E.hA (hu0 K) (hK K le_rfl)
    refine ⟨v, hv, ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact h2
    | succ k _ ih =>
      obtain ⟨Z, hZ, h3⟩ := ih
      rw [hu, ← h3]; exact ⟨_, V_mono (by linarith) ((hAb v hv).step hRR hZ), (hF v hv Z (V_mono
          hRR hZ)).symm⟩
  · intro v hv u hu
    have h1 : DifferentiableAt ℂ (Zc N A) u := by
      have hu0 := (mem_Pet hN hv hR0.le hu).1
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have h2 : (N : ℂ) * A * u ^ N ≠ 0 := mul_ne_zero (mul_ne_zero hNc E.hA) (pow_ne_zero _ hu0)
      have h3 : DifferentiableAt ℂ (fun u : ℂ => (N : ℂ) * A * u ^ N) u := by fun_prop
      exact (h3.inv h2).neg
    exact ((((hco v hv).2.1.mono (hVs v hv)).differentiableAt ((V_open R).mem_nhds (hφp v hv u
        hu))).comp u h1).differentiableWithinAt
  · intro v hv u hu u' hu' h
    have h1 := (hco v hv).2.2.2.1 (hVs v hv (hφp v hv u hu)) (hVs v hv (hφp v hv u' hu')) h
    rw [← (mem_Pet hN hv hR0.le hu).2.2, h1, (mem_Pet hN hv hR0.le hu').2.2]
  · rintro v hv _ ⟨Z, hZ, rfl⟩
    have h1 := V_mono hRR ((V_mono (by linarith) ((hAb v hv).step hRR hZ)) : _ ∈ V R)
    change φf v (Zc N A (P (psi N v Z))) = φf v (Zc N A (psi N v Z)) + 1
    rw [hF v hv Z (V_mono hRR hZ), Zc_psi hN hv (slitPlane_ne_zero (V_slit hR₀0.le h1)),
        Zc_psi hN hv (slitPlane_ne_zero (V_slit hR0.le hZ))]
    exact (hco v hv).2.2.1 Z (hVs v hv hZ)
  · refine ⟨max R₂ (2 * R), fun v hv w hw => ?_⟩
    obtain ⟨Z, hZ, h1, h2⟩ := (hco v hv).2.2.2.2 w (((hR₂ (mem_image_of_mem (fun v => R'f v)
        hv)).trans (le_max_left _ _)).trans_lt hw)
    have h3 : 2 * R < ‖w‖ := (le_max_right _ _).trans_lt (hw.trans_le ((le_abs_self _).trans
        (abs_re_le_norm w)))
    have hZR : Z ∈ V R := by change R < Z.re + |Z.im|; linarith
    exact ⟨_, ⟨Z, hZR, rfl⟩, by show φf v (Zc N A (psi N v Z)) = w; rw [Zc_psi hN hv
        (slitPlane_ne_zero (V_slit hR0.le hZR)), h1]⟩
  · rintro v hv _ ⟨Z, hZ, rfl⟩
    exact hsub1 (hball v hv Z (V_mono hRR hZ))

end MLC.Flw
