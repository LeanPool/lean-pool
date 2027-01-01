/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEH
public import LeanPool.MandelbrotLocalConnectivity.TnFG

/-! # Continuity of the straightening, IX: the Beltrami disk

Paper proof: `notes-review/TunCont-proof.md`, Lemma 4.
* `disk`: an `f_x`-invariant Beltrami coefficient `μ` that is `0` outside the filled Julia set
  gives a holomorphic family of parameters `c (t)`, `|t| < r₀`, `r₀ > 1`, and quasiconformal
  conjugacies `k t` of `f_x` to `f_{c (t)}` with coefficient `t μ`, holomorphic outside the filled
  Julia set and tangent to the identity at infinity;
* `disc`: for the coefficient of a conjugacy of `f_x` to `f_x'` near the filled Julia sets `c 0 =
  x`, `c 1 = x'`;
* `disc_int`: so `x = x'` or both parameters are in the interior of `M`. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.TnE
open MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit MLC.FinOrb NoWanderingDomains

variable {x x' : ℂ} {μ : ℂ → ℂ} {κ : ℝ}

/-- what holds almost everywhere holds almost everywhere at the image under `f_x` -/
lemma ae_f {P : ℂ → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ z, P (f x z) :=
  by
  have h1 : volume ((fun w : ℂ => w + x) ⁻¹' {w | ¬P w}) = 0 := by
    rw [measure_preimage_add_right]; exact ae_iff.1 h
  exact null_sq h1

lemma df (z : ℂ) : HasDerivAt (f x) (2 * z) z :=
  by
  have : HasDerivAt (fun w : ℂ => w ^ 2 + x) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const x
  exact this

/--
a quasiconformal homeomorphism with coefficient `0` almost everywhere on an open set is
holomorphic there
-/
lemma hol_on {D : ℂ ≃ₜ ℂ} {K : ℝ} (hD : IsQCGeometric D K) {V : Set ℂ} (hV : IsOpen V)
    (h : ∀ᵐ z, z ∈ V → dzbar D z = 0) : DifferentiableOn ℂ D V :=
  by
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hD.1 hD
  obtain ⟨H, hH⟩ := mqc_global hb
  refine hH.holomorphic' hV (subset_univ _) ((ae_restrict_iff' hV.measurableSet).2 ?_)
  filter_upwards [h, ae_det hD] with z a1 a2 hz using hol_of_dz a2.1 (a1 hz)

/--
**the conjugate of `f_x` by a homeomorphism with an invariant coefficient, tangent to the identity
at infinity**
-/
lemma conj_quad {E : ℂ ≃ₜ ℂ} {b : BeltramiCoeff} (hE : IsQCAnalytic E b)
    (hinf : Tendsto (fun z => E z - z) (cocompact ℂ) (𝓝 0))
    (hinv : ∀ᵐ z, b.μ (f x z) * conj (2 * z) = b.μ z * (2 * z)) :
    ∀ z, E (f x z) = (E z - E 0) ^ 2 + E x :=
  by
  obtain ⟨H, hH⟩ := mqc_global hE
  have hEg : ∀ᵐ z, DifferentiableAt ℝ E z ∧ dzbar E z = b.μ z * dz E z := by
    filter_upwards [IsQCAnalytic.ae_differentiableAt hE, hE.2.2] with z a1 a3 using ⟨a1, a3⟩
  have hc : ∀ᵐ z, dzbar (fun u => E (f x u)) z = b.μ z * dz (fun u => E (f x u)) z :=
    by
    filter_upwards [ae_f (x := x) hEg, hinv] with z ⟨a1, a2⟩ a3
    obtain ⟨e1, e2⟩ := comp_right (F := E) (G := f x) a1 (df z)
    rw [e1, e2, a2]; linear_combination dz E (f x z) * a3
  set P : ℂ → ℂ := fun ζ => E (f x (E.symm ζ)) with hP
  have hfc : Continuous (f x) := by unfold f; fun_prop
  have hPd : ∀ ζ, ζ ≠ E.symm.symm 0 → DifferentiableAt ℂ P ζ := fun ζ hζ =>
    by
    set p := E.symm ζ with hp
    have hp0 : p ≠ 0 := fun h =>
      hζ (by rw [Homeomorph.symm_symm, ← h, hp, E.apply_symm_apply])
    obtain ⟨H₂, hH₂⟩ :=
      comp (h := E) (s := f x) hH
        (of_hol (HP_open p) (fun w _ => (df w).differentiableAt.differentiableWithinAt)
          (fun a ha b hb e => HP_inj p ha hb (add_right_cancel e)))
        (mapsTo_univ _ _)
    have h1 := hol_quot hE hH₂ (hc.mono fun z h _ => h)
    exact
      h1.differentiableAt
        ((E.isOpenMap _ (HP_open p)).mem_nhds ⟨p, mem_HP hp0, E.apply_symm_apply ζ⟩)
  obtain ⟨a, β, ha, hab⟩ :=
    quad_of_fold (P := P) (v := E.symm) (E.continuous.comp (hfc.comp E.symm.continuous)) hPd
      fun ζ ζ' => by
      rw [hP]
      simp only [E.injective.eq_iff, f, add_left_inj]
      exact sq_eq_sq_iff_eq_or_eq_neg
  have h1 : ∀ z, E (f x z) = a * (E z - E 0) ^ 2 + β := fun z => by
    have := hab (E z); simp only [hP, E.symm_apply_apply] at this; exact this
  have hβ : β = E x := by
    have := h1 0; rw [show f x 0 = x by simp [f], sub_self] at this
    rw [this];
    ring
      -- the leading coefficient
  have n1 : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have n2 : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cocompact ℂ) :=
    by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  have n3 : Tendsto (fun n : ℕ => f x n) atTop (cocompact ℂ) :=
    by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) - ‖x‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun n => ?_) h2
    have h3 := norm_sub_le (f x n) x
    rw [f, add_sub_cancel_right, norm_pow, Complex.norm_natCast] at h3
    have h4 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    rw [f]; linarith
  have l1 := hinf.comp n2
  have l2 := hinf.comp n3
  have l3 :
    Tendsto
      (fun n : ℕ =>
        a * (1 + (((fun z => E z - z) ∘ fun n : ℕ => (n : ℂ)) n - E 0) * (n : ℂ)⁻¹) ^ 2 +
            β * ((n : ℂ)⁻¹) ^ 2 -
          (x + ((fun z => E z - z) ∘ fun n : ℕ => f x n) n) * ((n : ℂ)⁻¹) ^ 2)
      atTop (𝓝 (a * (1 + (0 - E 0) * 0) ^ 2 + β * 0 ^ 2 - (x + 0) * 0 ^ 2)) :=
    ((((((l1.sub_const (E 0)).mul n1).const_add 1).pow 2).const_mul a).add
          ((n1.pow 2).const_mul β)).sub
      ((l2.const_add x).mul (n1.pow 2))
  have ha1 : a = 1 :=
    by
    have h2 := tendsto_nhds_unique l3 ((tendsto_const_nhds (x := (1 : ℂ))).congr' ?_)
    · linear_combination h2
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h3 := h1 n
    simp only [Function.comp]
    rw [h3]; simp only [f]; field_simp; ring
  intro z; rw [h1, hβ, ha1, one_mul]

/-- **the Beltrami disk** -/
theorem disk (hx : x ∈ M) (hm : Measurable μ) (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hb : ∀ᵐ z, ‖μ z‖ ≤ κ) (h0 : ∀ z ∉ FJ x, μ z = 0)
    (hinv : ∀ᵐ z, μ (f x z) * conj (2 * z) = μ z * (2 * z)) :
    ∃ (r₀ : ℝ) (c : ℂ → ℂ) (k : ℂ → ℂ ≃ₜ ℂ),
      1 < r₀ ∧
        DifferentiableOn ℂ c (ball 0 r₀) ∧
          ∀ t ∈ ball (0 : ℂ) r₀,
            (∃ K, IsQCGeometric (k t) K) ∧
              k t 0 = 0 ∧
                (∀ z, k t (f x z) = f (c t) (k t z)) ∧
                  DifferentiableOn ℂ (k t) (FJ x)ᶜ ∧
                    Tendsto (fun z => k t z / z) (cocompact ℂ) (𝓝 1) ∧
                      ∀ᵐ z,
                        DifferentiableAt ℝ (k t) z ∧
                          0 < (fderiv ℝ (k t) z).det ∧
                            dzbar (k t) z = t * μ z * dz (k t) z :=
  by
  obtain ⟨b, hbμ, hbk⟩ := exists_beltrami hm hκ0 hκ hb
  have hsupp : ∀ z, 3 < ‖z‖ → b.μ z = 0 := fun z hz => by
    rw [hbμ]
    exact h0 z fun h => absurd (fj_bd hx h) (not_le.2 hz)
  obtain ⟨E, hE, hEa⟩ := mrmt_holomorphic_dependence_principal b hsupp
  obtain ⟨r₀, hr1, hr2⟩ : ∃ r₀ : ℝ, 1 < r₀ ∧ ∀ t ∈ ball (0 : ℂ) r₀, ‖t‖ * b.normInf < 1 :=
    by
    have h2 : b.normInf < 1 := b.normInf_lt_one
    have h3 : 0 ≤ b.normInf := b.normInf_nonneg
    refine
      ⟨2 / (1 + b.normInf), by rw [lt_div_iff₀ (by linarith)]; linarith, fun t ht => ?_⟩
    have h4 := mem_ball_zero_iff.1 ht
    rw [lt_div_iff₀ (by linarith)] at h4
    nlinarith [norm_nonneg t]
  have hq :
    ∀ t,
      ∃ D : ℂ ≃ₜ ℂ,
        t ∈ ball (0 : ℂ) r₀ →
          (∀ z, D z = E t z - E t 0) ∧
            (∃ K, IsQCGeometric D K) ∧
              (∀ z, D (f x z) = f (E t x - E t 0) (D z)) ∧
                DifferentiableOn ℂ D (FJ x)ᶜ ∧
                  Tendsto (fun z => D z / z) (cocompact ℂ) (𝓝 1) ∧
                    ∀ᵐ z,
                      DifferentiableAt ℝ D z ∧
                        0 < (fderiv ℝ D z).det ∧ dzbar D z = t * μ z * dz D z :=
    fun t => by
    by_cases ht : t ∈ ball (0 : ℂ) r₀
    swap
    · exact ⟨Homeomorph.refl ℂ, fun h => absurd h ht⟩
    have p1 := hE t (hr2 t ht)
    have p2 := p1.isQCAnalytic
    set D₀ : ℂ ≃ₜ ℂ := p2.1.1.homeomorph _ with hD₀
    have hD₀E : ∀ z, D₀ z = E t z := fun z => rfl
    have p3 : IsQCAnalytic D₀ (b.scale t (hr2 t ht)) := p2
    have p4 : ∀ z, (b.scale t (hr2 t ht)).μ z = t * μ z := fun z => by rw [← hbμ]; rfl
    have hinf : Tendsto (fun z => D₀ z - z) (cocompact ℂ) (𝓝 0) :=
      p1.tendsto_sub_id_cocompact
    have p5 :=
      conj_quad (x := x) p3 hinf
        (by
          filter_upwards [hinv] with z hz
          rw [p4, p4]; linear_combination t * hz)
    have hD : ∀ z, (D₀.trans (Homeomorph.subRight (D₀ 0))) z = affineMap 1 (-D₀ 0) (D₀ z) :=
      fun z => by rw [Homeomorph.trans_apply, affineMap_apply]; change D₀ z - D₀ 0 = _; ring
    have hD' : ∀ z, (D₀.trans (Homeomorph.subRight (D₀ 0))) z = D₀ z - D₀ 0 := fun z => rfl
    have q1 :
      IsQCGeometric (D₀.trans (Homeomorph.subRight (D₀ 0))) (b.scale t (hr2 t ht)).K :=
      by
      have := isQCGeometric_affine_comp (d := -D₀ 0) (geometric p3) one_ne_zero
      convert this using 1; exact funext hD
    have q2 :
      ∀ᵐ z,
        dzbar (D₀.trans (Homeomorph.subRight (D₀ 0))) z =
          t * μ z * dz (D₀.trans (Homeomorph.subRight (D₀ 0))) z :=
      by
      filter_upwards [p3.2.2] with z hz
      have e :
        ∀ v, fderiv ℝ (D₀.trans (Homeomorph.subRight (D₀ 0))) z v = fderiv ℝ D₀ z v :=
        fun v => by
        rw [show
            ((D₀.trans (Homeomorph.subRight (D₀ 0)) : ℂ ≃ₜ ℂ) : ℂ → ℂ) = fun z =>
              D₀ z - D₀ 0
            from funext hD',
          fderiv_sub_const]
      rw [p4] at hz
      simp only [dz, dzbar, e] at hz ⊢; exact hz
    refine
      ⟨D₀.trans (Homeomorph.subRight (D₀ 0)), fun _ =>
        ⟨hD', ⟨_, q1⟩, fun z => ?_, ?_, ?_, ?_⟩⟩
    · rw [hD', hD', p5, ← hD₀E, ← hD₀E, f]; ring
    · refine hol_on q1 (RootActual.Kf_compact x).isClosed.isOpen_compl ?_
      filter_upwards [q2] with z hz hzK
      rw [hz, h0 z hzK, mul_zero, zero_mul]
    · have n1 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
        rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
      have n2 := ((hinf.sub_const (D₀ 0)).mul n1).const_add 1
      rw [mul_zero, add_zero] at n2
      refine n2.congr' ?_
      have n3 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
        (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
      filter_upwards [n3] with z hz
      rw [hD']; field_simp; ring
    · filter_upwards [ae_det q1, q2] with z a1 a2 using ⟨a1.1, a1.2, a2⟩
  choose k hk using hq
  refine ⟨r₀, fun t => E t x - E t 0, k, hr1, ?_, fun t ht => ?_⟩
  · have : ∀ z, DifferentiableOn ℂ (fun t => E t z) (ball 0 r₀) := fun z =>
      ((hEa z).mono fun t ht => hr2 t ht).differentiableOn
    exact (this x).sub (this 0)
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hk t ht
    exact ⟨a2, by rw [a1, sub_self], a3, a4, a5, a6⟩

/-- a global conjugacy takes the filled Julia set to the filled Julia set -/
lemma glob_img {k : ℂ ≃ₜ ℂ} {c : ℂ} (h : ∀ z, k (f x z) = f c (k z)) : k '' FJ x = FJ c :=
  by
  have h1 : ∀ (n : ℕ) z, (f c)^[n] (k z) = k ((f x)^[n] z) := fun n z => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', h]
  have h2 :
    ∀ {A : Set ℂ} (D : ℂ ≃ₜ ℂ), Bornology.IsBounded A → Bornology.IsBounded (D '' A) :=
    fun D hA =>
    ((hA.isCompact_closure.image D.continuous).isBounded).subset (image_mono subset_closure)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine (h2 k hz).subset ?_
    rintro _ ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, (h1 n z).symm⟩
  · intro hw
    refine ⟨k.symm w, (h2 k.symm hw).subset ?_, k.apply_symm_apply w⟩
    rintro _ ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    change k.symm ((f c)^[n] w) = _
    rw [Homeomorph.symm_apply_eq, ← h1, k.apply_symm_apply]

/-- a conjugacy near the filled Julia sets that is conformal almost everywhere on them -/
lemma eq_of_hyb {D : ℂ ≃ₜ ℂ} {K : ℝ} {O : Set ℂ} (hx : x ∈ M) (hx' : x' ∈ M)
    (hD : IsQCGeometric D K) (hO : IsOpen O) (hxO : FJ x ⊆ O)
    (hd : ∀ z ∈ O, D (f x z) = f x' (D z)) (him : D '' FJ x = FJ x')
    (hh : ∀ᵐ z, z ∈ FJ x → DifferentiableAt ℂ D z) : x = x' :=
  by
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hD.1 hD
  obtain ⟨H, hH⟩ := mqc_global hb
  exact
    Trans.eq (Ω := O) (T := D) (H := H)
      ⟨mono hH hO (subset_univ _), hxO, (ae_det hD).mono fun z hz _ => hz, hd, him, hh⟩ hx
      hx'

/-- **the disk through two parameters** -/
theorem disc {T : ℂ ≃ₜ ℂ} {K : ℝ} {O : Set ℂ} (hx : x ∈ M) (hx' : x' ∈ M)
    (hT : IsQCGeometric T K) (hO : IsOpen O) (hxO : FJ x ⊆ O)
    (hd : ∀ z ∈ O, T (f x z) = f x' (T z)) (him : T '' FJ x = FJ x') :
    ∃ (r₀ : ℝ) (c : ℂ → ℂ) (k : ℂ → ℂ ≃ₜ ℂ),
      1 < r₀ ∧
        DifferentiableOn ℂ c (ball 0 r₀) ∧
          c 0 = x ∧
            c 1 = x' ∧
              ∀ t ∈ ball (0 : ℂ) r₀,
                c t ∈ M ∧
                  (∃ K, IsQCGeometric (k t) K) ∧
                    k t 0 = 0 ∧
                      (∀ z, k t (f x z) = f (c t) (k t z)) ∧
                        DifferentiableOn ℂ (k t) (FJ x)ᶜ ∧
                          Tendsto (fun z => k t z / z) (cocompact ℂ) (𝓝 1) ∧
                            ∀ᵐ z,
                              z ∈ FJ x →
                                DifferentiableAt ℂ T z → DifferentiableAt ℂ (k t) z :=
  by
  classical
  have hKm : MeasurableSet (FJ x) := (RootActual.Kf_compact x).measurableSet
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hT.1 hT
  have hTd := ae_det hT
  have hTb := ae_bd hb
  obtain ⟨r₀, c, k, hr, hc, hk⟩ :=
    disk (μ := (FJ x).indicator fun z => dzbar T z / dz T z) hx
      ((coeff_meas T).indicator hKm) b.normInf_nonneg b.normInf_lt_one
      (by
        filter_upwards [hTd, hTb] with z h1 h2
        by_cases hz : z ∈ FJ x
        · rw [indicator_of_mem hz, norm_div,
            div_le_iff₀ (norm_pos_iff.2 (dz_ne_zero h1.2))];
          exact h2
        · rw [indicator_of_notMem hz, norm_zero]; exact b.normInf_nonneg)
      (fun z hz => indicator_of_notMem hz _)
      (by
        filter_upwards [hTd, ae_f (x := x) hTd] with z h1 h2
        by_cases hz : z ∈ FJ x
        · rw [indicator_of_mem hz, indicator_of_mem (fj_iff.2 hz), ← (df (x := x) z).deriv]
          refine
            TnF.coeff_inv (g := f x') (fun w => (df w).differentiableAt)
              (fun w => (df w).differentiableAt) h1.1 h1.2 h2.1 h2.2 ?_
          filter_upwards [hO.mem_nhds (hxO hz)] with u hu using hd u hu
        · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz (fj_iff.1 h),
            zero_mul, zero_mul])
  have hcM : ∀ t ∈ ball (0 : ℂ) r₀, c t ∈ M := fun t ht =>
    by
    obtain ⟨-, a2, a3, -⟩ := hk t ht
    have h1 : k t 0 ∈ k t '' FJ x := mem_image_of_mem _ hx
    rw [glob_img a3, a2] at h1; exact h1
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self (by linarith)
  have h1r : (1 : ℂ) ∈ ball (0 : ℂ) r₀ := by rw [mem_ball_zero_iff, norm_one]; exact hr
  refine ⟨r₀, c, k, hr, hc, ?_, ?_, fun t ht => ⟨hcM t ht, ?_⟩⟩
  · obtain ⟨⟨L, a1⟩, a2, a3, -, -, a6⟩ := hk 0 h0r
    refine
      (eq_of_hyb hx (hcM 0 h0r) a1 isOpen_univ (subset_univ _) (fun z _ => a3 z)
          (glob_img a3) ?_).symm
    filter_upwards [a6] with z hz _ using
      hol_of_dz hz.1 (by rw [hz.2.2, zero_mul, zero_mul])
  · obtain ⟨⟨L, a1⟩, a2, a3, -, -, a6⟩ := hk 1 h1r
    refine
      eq_of_hyb (D := (k 1).symm.trans T) (O := k 1 '' O) (hcM 1 h1r) hx'
        (hT.comp (symm_geometric a1)) ((k 1).isOpenMap _ hO)
        (by rw [← glob_img a3]; exact image_mono hxO) ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Homeomorph.trans_apply]
      rw [← a3, (k 1).symm_apply_apply, (k 1).symm_apply_apply, hd z hz]
    · rw [← glob_img a3, ← him, image_image]; simp
    · filter_upwards [ae_symm a1 a6, ae_symm a1 hTd] with w b1 b2 hw
      rw [← glob_img a3] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [(k 1).symm_apply_apply] at b1 b2
      obtain ⟨b3, b4, b5⟩ := b1
      rw [one_mul, indicator_of_mem hz] at b5
      have hp := prop_of_coeff b4 b5 (h := T) (by rw [div_mul_cancel₀ _ (dz_ne_zero b2.2)])
      exact
        (quot_hol (f := k 1) (h := T) (s := (k 1).symm) (w := k 1 z)
            (by rwa [(k 1).symm_apply_apply]) (by rwa [(k 1).symm_apply_apply])
            (by rw [(k 1).symm_apply_apply]; exact b2.1)
            (by rw [(k 1).symm_apply_apply]; exact hp) (k 1).symm.continuous.continuousAt
            (Eventually.of_forall (k 1).apply_symm_apply)).differentiableAt
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hk t ht
    refine ⟨a1, a2, a3, a4, a5, ?_⟩
    filter_upwards [a6] with z hz hzK hTz
    refine hol_of_dz hz.1 ?_
    rw [hz.2.2, indicator_of_mem hzK, dz_hol hTz, zero_div, mul_zero, zero_mul]

/-- **two parameters with conjugacies of one pair are equal or both in the interior of `M`**
-/
theorem disc_int {p : ℂ → ℂ} {R ρ K K' : ℝ} {h h' : ℂ ≃ₜ ℂ} (P : Pair p R ρ) (hx : x ∈ M)
    (hx' : x' ∈ M) (C : Cj p ρ K h x) (C' : Cj p ρ K' h' x') :
    x = x' ∨ (x ∈ interior M ∧ x' ∈ interior M) :=
  by
  by_cases hne : x = x'
  · exact .inl hne
  obtain ⟨t1, -, t3⟩ := C.pull C'
  obtain ⟨n1, n2⟩ := C.nb P
  obtain ⟨r₀, c, k, hr, hc, c0, c1, hk⟩ :=
    disc hx hx' t1 n1 n2 t3 (by rw [← C.img, ← C'.img, image_image]; simp)
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self (by linarith)
  have h1r : (1 : ℂ) ∈ ball (0 : ℂ) r₀ := by rw [mem_ball_zero_iff, norm_one]; exact hr
  rcases
    (hc.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) r₀).isPreconnected with
    ⟨w, hw⟩ | ho
  · exact absurd (by rw [← c0, ← c1, hw 0 h0r, hw 1 h1r]) hne
  · have h2 : c '' ball 0 r₀ ⊆ interior M :=
      interior_maximal (by rintro _ ⟨t, ht, rfl⟩; exact (hk t ht).1)
        (ho _ subset_rfl isOpen_ball)
    exact .inr ⟨h2 ⟨0, h0r, c0⟩, h2 ⟨1, h1r, c1⟩⟩

end MLC.TnE
