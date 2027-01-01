/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbEA
public import LeanPool.MandelbrotLocalConnectivity.TnEE
public import LeanPool.MandelbrotLocalConnectivity.TnED
public import LeanPool.MandelbrotLocalConnectivity.StrG
public import LeanPool.MandelbrotLocalConnectivity.DhG

/-! # The comparison map I

Local normal forms of quasiconformal maps in package B12 of `notes-review/PartB-blueprint.md`.

* `wind_of_geo`: a quasiconformal map preserves the orientation of all circles;
* `Iv`, `iv_geo`: the conjugate `z ↦ (D z⁻¹)⁻¹` of a quasiconformal homeomorphism with `D 0 = 0`
  is quasiconformal;
* `sc`: multiplication by `c`, `0 < |c| ≤ 1`, on `|w| ≤ ρ` extends to a quasiconformal
  homeomorphism that is the identity for `|w| ≥ r`;
* `loc_lin`, `match_loc`: a quasiconformal homeomorphism `D` with `D 0 = 0` becomes the identity
  on `|w| ≤ ρ` after composition on both sides with
  quasiconformal homeomorphisms that fix `0` and are the identity for `|w| ≥ r`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Rd
open MLC.Gehr MLC.Str MLC.BersR MLC.Mr MLC.Pb MLC.TnE NoWanderingDomains

/-- quasiconformal with some constant -/
def Qc (D : ℂ ≃ₜ ℂ) : Prop := ∃ K, IsQCGeometric D K

lemma Qc.symm {D : ℂ ≃ₜ ℂ} (h : Qc D) : Qc D.symm := h.imp fun _ => symm_geometric
lemma Qc.trans {D E : ℂ ≃ₜ ℂ} (h : Qc D) (h' : Qc E) : Qc (D.trans E) := by
  obtain ⟨K, hK⟩ := h; obtain ⟨L, hL⟩ := h'
  exact ⟨L * K, hL.comp hK⟩
lemma qc_refl : Qc (Homeomorph.refl ℂ) := by
  obtain ⟨K, hK⟩ := geometric_mul (one_ne_zero (α := ℂ))
  refine ⟨K, ?_⟩
  convert hK using 1
  funext z; simp

lemma Qc.mqc {D : ℂ ≃ₜ ℂ} (h : Qc D) : ∃ H, MQc univ D H := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hK.1 hK
  exact mqc_global hb

/-- a quasiconformal map preserves the orientation of all circles -/
theorem wind_of_geo {D : ℂ ≃ₜ ℂ} (h : Qc D) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    PlanarPairs.WindAt D z r := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨z₀, h0⟩ := hK.2.1.2.exists
  obtain ⟨r₀, h1, h2⟩ := (h0.and self_mem_nhdsWithin).exists
  obtain ⟨L, a1, a2, a3⟩ := h1
  exact wind_all D h2 ⟨L, a1, fun t => (a2 t).symm, by linear_combination a3⟩ z hr

/-! ## 1. Conjugation by the inversion -/

/-- `z ↦ (D z⁻¹)⁻¹` -/
def Iv (D : ℂ ≃ₜ ℂ) (h : D 0 = 0) : ℂ ≃ₜ ℂ
    where
  toFun z := (D z⁻¹)⁻¹
  invFun z := (D.symm z⁻¹)⁻¹
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun :=
    by
    have key : ∀ E : ℂ ≃ₜ ℂ, E 0 = 0 → Continuous fun z => (E z⁻¹)⁻¹ := fun E hE =>
      by
      rw [continuous_iff_continuousAt]
      intro z
      rcases eq_or_ne z 0 with rfl | hz
      · rw [continuousAt_iff_punctured_nhds]
        simp only [inv_zero, hE]
        have h1 : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_nhdsNE_zero
        have h2 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
          rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
        exact h2.comp (E.isClosedEmbedding.tendsto_cocompact.comp h1)
      · have h1 : E z⁻¹ ≠ 0 := fun e => inv_ne_zero hz (E.injective (e.trans hE.symm))
        exact (E.continuous.continuousAt.comp (continuousAt_inv₀ hz)).inv₀ h1
    exact key D h
  continuous_invFun :=
    by
    have key : ∀ E : ℂ ≃ₜ ℂ, E 0 = 0 → Continuous fun z => (E z⁻¹)⁻¹ := fun E hE =>
      by
      rw [continuous_iff_continuousAt]
      intro z
      rcases eq_or_ne z 0 with rfl | hz
      · rw [continuousAt_iff_punctured_nhds]
        simp only [inv_zero, hE]
        have h1 : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_nhdsNE_zero
        have h2 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
          rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
        exact h2.comp (E.isClosedEmbedding.tendsto_cocompact.comp h1)
      · have h1 : E z⁻¹ ≠ 0 := fun e => inv_ne_zero hz (E.injective (e.trans hE.symm))
        exact (E.continuous.continuousAt.comp (continuousAt_inv₀ hz)).inv₀ h1
    exact key D.symm (by rw [Homeomorph.symm_apply_eq, h])

lemma iv_apply {D : ℂ ≃ₜ ℂ} {h : D 0 = 0} (z : ℂ) : Iv D h z = (D z⁻¹)⁻¹ := rfl
lemma iv_zero {D : ℂ ≃ₜ ℂ} {h : D 0 = 0} : Iv D h 0 = 0 := by simp [iv_apply, h]

theorem iv_geo {D : ℂ ≃ₜ ℂ} (h : D 0 = 0) (hq : Qc D) : Qc (Iv D h) :=
  by
  obtain ⟨H, hH⟩ := hq.mqc
  have hinv : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z := fun z hz =>
    differentiableAt_inv hz
  have hO : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have h1 : MQc ({0}ᶜ : Set ℂ) (fun z : ℂ => z⁻¹) 2 :=
    of_hol hO (fun z hz => (hinv z hz).differentiableWithinAt) fun a _ b _ e =>
      inv_injective e
  obtain ⟨H₁, h2⟩ := comp hH h1 (mapsTo_univ _ _)
  obtain ⟨H₂, h3⟩ :=
    comp h1 h2
      (fun z hz e => inv_ne_zero hz (D.injective ((mem_singleton_iff.1 e).trans h.symm)))
  refine geo_of (Iv D h) (E := {0}) (finite_singleton 0) h3 (z₀ := 0) one_pos ?_
  obtain ⟨θ, a1, a2, a3⟩ := wind_of_geo hq 0 one_pos
  refine ⟨fun t => -θ (2 * π - t), by fun_prop, fun t => ?_, ?_⟩
  · have h4 := a2 (2 * π - t)
    rw [h, sub_zero, zero_add] at h4
    rw [iv_zero, sub_zero, iv_apply, exp_neg, ← h4, zero_add]
    congr 2
    rw [ofReal_one, one_mul, one_mul, ← exp_neg]
    refine exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
    push_cast; ring
  · simp only [sub_self, sub_zero]
    linear_combination a3

/-! ## 2. Linear maps on a disk -/

/-- multiplication by `c` on `|w| ≤ ρ`, for `c` near `1` -/
lemma sc_near {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ < r) :
    ∃ δ > 0,
      ∀ k : ℂ,
        ‖k‖ < δ →
          ∃ T : ℂ ≃ₜ ℂ, Qc T ∧ (∀ w, ‖w‖ ≤ ρ → T w = exp k * w) ∧ ∀ w, r ≤ ‖w‖ → T w = w :=
  by
  have hl : 0 < Real.log (r / ρ) := Real.log_pos ((one_lt_div hρ).2 h)
  refine ⟨Real.log (r / ρ), hl, fun k hk => ?_⟩
  set δ := Real.log (r / ρ) with hδ
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  obtain ⟨T, ⟨K, hK⟩, h1, h2⟩ :=
    mot_ext (D := closedBall (0 : ℂ) ρ) (F := fun s a => exp (s * δ) * a) (ρ := r) (by simp)
      (fun a _ => by fun_prop) (fun s _ a _ b _ e => mul_left_cancel₀ (exp_ne_zero _) e)
      (fun s hs a ha => by
        have h1 := mem_ball_zero_iff.1 hs
        have h2 := mem_closedBall_zero_iff.1 ha
        rw [norm_mul, norm_exp]
        have h3 : (s * δ).re < δ := by
          rw [re_mul_ofReal]
          have := (re_le_norm s).trans_lt h1
          nlinarith
        have h4 : Real.exp (s * δ).re < r / ρ := by
          rw [← Real.exp_log (div_pos (hρ.trans h) hρ)]; exact Real.exp_lt_exp.2 h3
        calc
          _ ≤ Real.exp (s * δ).re * ρ := by gcongr
          _ < r / ρ * ρ := by gcongr
          _ = r := div_mul_cancel₀ _ hρ.ne')
      (s := k / δ)
      (by
        rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hl.le,
          div_lt_one hl];
        exact hk)
  exact
    ⟨T, ⟨K, hK⟩, fun w hw => by
      rw [h1 w (mem_closedBall_zero_iff.2 hw), div_mul_cancel₀ _ hδ'], h2⟩

/-- **multiplication by `c`, `0 < |c| ≤ 1`, on `|w| ≤ ρ`, and the identity on `|w| ≥ r`** -/
theorem sc {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ < r) {c : ℂ} (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) :
    ∃ T : ℂ ≃ₜ ℂ, Qc T ∧ (∀ w, ‖w‖ ≤ ρ → T w = c * w) ∧ ∀ w, r ≤ ‖w‖ → T w = w :=
  by
  obtain ⟨δ, hδ, key⟩ := sc_near hρ h
  obtain ⟨n, hn⟩ := exists_nat_gt (‖log c‖ / δ)
  have hn0 : (0 : ℝ) < n := (div_nonneg (norm_nonneg _) hδ.le).trans_lt hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  obtain ⟨T, h1, h2, h3⟩ :=
    key (log c / n)
      (by rw [norm_div, norm_natCast, div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith)
  have hre : (log c / n).re ≤ 0 :=
    by
    rw [div_natCast_re, log_re]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) hc1) hn0.le
  have hle : ‖exp (log c / n)‖ ≤ 1 := by rw [norm_exp]; exact Real.exp_le_one_iff.2 hre
  have it :
    ∀ m : ℕ,
      ∃ S : ℂ ≃ₜ ℂ,
        Qc S ∧ (∀ w, ‖w‖ ≤ ρ → S w = exp (log c / n) ^ m * w) ∧ ∀ w, r ≤ ‖w‖ → S w = w :=
    fun m => by
    induction m with
    | zero => exact ⟨Homeomorph.refl ℂ, qc_refl, fun w _ => by simp, fun w _ => rfl⟩
    | succ m ih =>
      obtain ⟨S, a1, a2, a3⟩ := ih
      refine
        ⟨S.trans T, a1.trans h1, fun w hw => ?_, fun w hw => by
          rw [Homeomorph.trans_apply, a3 w hw, h3 w hw]⟩
      rw [Homeomorph.trans_apply, a2 w hw, h2, pow_succ']
      · ring
      · rw [norm_mul, norm_pow]
        exact
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)).trans hw
  obtain ⟨S, a1, a2, a3⟩ := it n
  refine ⟨S, a1, fun w hw => ?_, a3⟩
  rw [a2 w hw, ← exp_natCast_mul, mul_div_cancel₀ _ hn', exp_log hc]

/-! ## 3. A quasiconformal map becomes linear near a fixed point -/

lemma scale_norm (b : BeltramiCoeff) (t : ℂ) (ht : ‖t‖ * b.normInf < 1) :
    (b.scale t ht).normInf = ‖t‖ * b.normInf :=
  by
  have h : (b.scale t ht).μ = t • b.μ := by funext z; rfl
  rw [BeltramiCoeff.normInf, h, MeasureTheory.eLpNormEssSup_const_smul, ENNReal.toReal_mul,
    toReal_eNorm, BeltramiCoeff.normInf]

/-- the principal solution of the coefficient `0` is the identity -/
lemma princ_zero {b : BeltramiCoeff} {F : ℂ → ℂ} (hb : ∀ z, b.μ z = 0)
    (h : IsPrincipalSolution b F) (z : ℂ) : F z = z :=
  by
  obtain ⟨K, hK⟩ := qc_refl
  obtain ⟨b', -, h1⟩ := isQCAnalytic_of_isQCGeometric hK.1 hK
  have h2 : IsQCAnalytic (Homeomorph.refl ℂ) b :=
    ⟨h1.1, h1.2.1,
      .of_forall fun z => by rw [hb, zero_mul]; exact dz_hol differentiableAt_id⟩
  exact
    (congrFun
        (isPrincipalSolution_unique (Dh.princ (R := 0) h2 (fun z _ => rfl) fun z _ => hb z)
          h)
        z).symm

/--
the principal solutions `E t` of `t b.μ`, for `|t| ≤ R`, `R > 1`: a holomorphic family with one
bound
-/
lemma princ_fam {b : BeltramiCoeff} (hs : ∀ z : ℂ, 1 < ‖z‖ → b.μ z = 0) :
    ∃ (E : ℂ → ℂ → ℂ) (R K : ℝ),
      1 < R ∧
        1 ≤ K ∧
          (∀ z, E 0 z = z) ∧
            IsQCAnalytic (E 1) b ∧
              (∀ t : ℂ, ‖t‖ ≤ R → IsQCGeometric (E t) K) ∧
                ∀ (z t : ℂ), ‖t‖ ≤ R → DifferentiableAt ℂ (fun t => E t z) t :=
  by
  obtain ⟨E, hE, hEa⟩ := mrmt_holomorphic_dependence_principal b hs
  have hk0 := b.normInf_nonneg
  have hk1 := b.normInf_lt_one
  obtain ⟨R, hR1, hRκ⟩ : ∃ R : ℝ, 1 < R ∧ R * b.normInf < 1 :=
    ⟨2 / (1 + b.normInf), by rw [lt_div_iff₀ (by linarith)]; linarith, by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith⟩
  have hRκ0 : 0 ≤ R * b.normInf := by positivity
  have hlt : ∀ t : ℂ, ‖t‖ ≤ R → ‖t‖ * b.normInf < 1 := fun t ht =>
    (mul_le_mul_of_nonneg_right ht hk0).trans_lt hRκ
  have h1 := hlt 1 (by rw [norm_one]; exact hR1.le)
  refine
    ⟨E, R, (1 + R * b.normInf) / (1 - R * b.normInf), hR1, by
      rw [le_div_iff₀ (by linarith)]; linarith,
      princ_zero (fun z => by rw [BeltramiCoeff.scale_μ]; simp) (hE 0 (by simp)), ?_,
      fun t ht =>
      geo_le (hE t (hlt t ht)).isQCAnalytic
        (by rw [scale_norm]; exact mul_le_mul_of_nonneg_right ht hk0) hRκ,
      fun z t ht => (hEa z t (hlt t ht)).differentiableAt⟩
  have h2 := (hE 1 h1).isQCAnalytic
  refine ⟨h2.1, h2.2.1, ?_⟩
  filter_upwards [h2.2.2] with z hz
  rw [hz, BeltramiCoeff.scale_μ]
  simp only [one_mul]

/-- one modulus of continuity at `0` -/
lemma fam_small {E : ℂ → ℂ → ℂ} {R K : ℝ} (hK : 1 ≤ K)
    (hE : ∀ t : ℂ, ‖t‖ ≤ R → IsQCGeometric (E t) K)
    (hd : ∀ (z t : ℂ), ‖t‖ ≤ R → DifferentiableAt ℂ (fun t => E t z) t) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ t : ℂ, ‖t‖ ≤ R → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖E t z - E t 0‖ < ε :=
  by
  obtain ⟨Mb, hMb⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn (f := fun t =>
      E t 1 - E t 0)
      (fun t ht =>
        ((hd 1 t (mem_closedBall_zero_iff.1 ht)).continuousAt.sub
            (hd 0 t (mem_closedBall_zero_iff.1 ht)).continuousAt).continuousWithinAt)
  obtain ⟨η, hη, hη1, hsm⟩ := small hK
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ Mb ≤ M :=
    ⟨max Mb 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩
  have it :
    ∀ n : ℕ,
      ∀ t : ℂ, ‖t‖ ≤ R → ∀ z : ℂ, ‖z‖ ≤ η ^ (n + 1) → ‖E t z - E t 0‖ ≤ M / 2 ^ (n + 1) :=
    fun n => by
    induction n with
    | zero =>
      intro t ht z hz
      have h1 := hsm _ (hE t ht) 0 1 z (by simpa using hz)
      have h2 := (hMb t (mem_closedBall_zero_iff.2 ht)).trans hM
      simp only [zero_add, pow_one]
      linarith
    | succ n ih =>
      intro t ht z hz
      have h1 :=
        hsm _ (hE t ht) 0 ((η ^ (n + 1) : ℝ) : ℂ) z
          (by
            rw [sub_zero, sub_zero, norm_real, Real.norm_of_nonneg (by positivity), ←
              pow_succ'];
            exact hz)
      have h2 :=
        ih t ht ((η ^ (n + 1) : ℝ) : ℂ)
          (by rw [norm_real, Real.norm_of_nonneg (by positivity)])
      have h3 : M / 2 ^ (n + 1 + 1) = M / 2 ^ (n + 1) / 2 := by
        rw [pow_succ _ (n + 1)]
        field_simp
      rw [h3]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / ε) (one_lt_two : (1 : ℝ) < 2)
  refine
    ⟨η ^ (n + 1), by positivity, pow_le_one₀ hη.le hη1, fun t ht z hz =>
      (it n t ht z hz).trans_lt ?_⟩
  rw [div_lt_iff₀ hε] at hn
  rw [div_lt_iff₀ (by positivity), pow_succ]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]

/--
the principal solution of a coefficient with support in the unit disk, on a small disk, continued
by the identity
-/
lemma princ_ext {b : BeltramiCoeff} (hs : ∀ z : ℂ, 1 < ‖z‖ → b.μ z = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (G : ℂ → ℂ) (Ω : ℂ ≃ₜ ℂ) (ρ : ℝ),
      IsQCAnalytic G b ∧
        Qc Ω ∧
          0 < ρ ∧
            ρ ≤ 1 ∧
              (∀ a, ‖a‖ ≤ ρ → Ω a = G a - G 0) ∧
                (∀ a, ‖a‖ ≤ ρ → ‖Ω a‖ < ε) ∧ ∀ w, ε ≤ ‖w‖ → Ω w = w :=
  by
  obtain ⟨E, R, K, hR1, hK, hE0, hG, hE, hd⟩ := princ_fam hs
  obtain ⟨ρ, hρ0, hρ1, hsm⟩ := fam_small hK hE hd hε
  have hsR : ∀ s ∈ ball (0 : ℂ) 1, ‖s * R‖ ≤ R := fun s hs =>
    by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (by linarith) (mem_ball_zero_iff.1 hs).le
  obtain ⟨Ω, hΩ, w1, w2⟩ :=
    mot_ext (D := closedBall (0 : ℂ) ρ) (F := fun s a => E (s * R) a - E (s * R) 0) (ρ := ε)
      (fun a _ => by simp only [zero_mul, hE0, sub_zero])
      (fun a _ s hs =>
        by
        have h2 : DifferentiableAt ℂ (fun s : ℂ => s * (R : ℂ)) s := by fun_prop
        exact
          (((hd a _ (hsR s hs)).comp s h2).sub
              ((hd 0 _ (hsR s hs)).comp s h2)).differentiableWithinAt)
      (fun s hs a _ b _ e =>
        (hE _ (hsR s hs)).2.1.isHomeomorph.injective (sub_left_injective e))
      (fun s hs a ha => hsm _ (hsR s hs) a (mem_closedBall_zero_iff.1 ha))
      (s := ((R⁻¹ : ℝ) : ℂ)) (by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_lt_one_of_one_lt₀ hR1)
  have hRR : ((R⁻¹ : ℝ) : ℂ) * R = 1 := by
    rw [← ofReal_mul, inv_mul_cancel₀ (by linarith), ofReal_one]
  simp only [hRR] at w1
  refine
    ⟨E 1, Ω, ρ, hG, hΩ, hρ0, hρ1, fun a ha => w1 a (mem_closedBall_zero_iff.2 ha),
      fun a ha => ?_, w2⟩
  rw [w1 a (mem_closedBall_zero_iff.2 ha)]
  exact hsm 1 (by rw [norm_one]; exact hR1.le) a ha

/-- **A quasiconformal homeomorphism that fixes `0` becomes linear near `0` after composition with
one that is the identity on `|w| ≥ ε`.** -/
theorem loc_lin {D : ℂ ≃ₜ ℂ} (hq : Qc D) (h0 : D 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℂ ≃ₜ ℂ, Qc S ∧ S 0 = 0 ∧ (∀ w, ε ≤ ‖w‖ → S w = w) ∧ ∃ l : ℂ, l ≠ 0 ∧ ∃ δ > 0, ∀ z,
        ‖z‖ < δ → S (D z) = l * z := by
  obtain ⟨K, hK⟩ := hq.symm
  obtain ⟨b₁, -, hb₁⟩ := isQCAnalytic_of_isQCGeometric hK.1 hK
  obtain ⟨b, hb, -⟩ := exists_beltrami (μ := (ball (0 : ℂ) 1).indicator b₁.μ)
      (b₁.measurable.indicator measurableSet_ball) b₁.normInf_nonneg b₁.normInf_lt_one (by
    have h1 : ∀ᵐ z, ‖b₁.μ z‖ₑ ≤ eLpNormEssSup b₁.μ volume := ae_le_eLpNormEssSup
    filter_upwards [h1] with z hz
    by_cases h2 : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem h2, BeltramiCoeff.normInf, ← toReal_eNorm]
      exact ENNReal.toReal_mono (b₁.bound.trans ENNReal.one_lt_top).ne hz
    · rw [indicator_of_notMem h2, norm_zero]; exact b₁.normInf_nonneg)
  obtain ⟨G, Ω, ρ, hG, hΩ, hρ0, hρ1, w1, w3, w2⟩ := princ_ext (b := b) (fun z hz => by
    rw [hb, indicator_of_notMem]; rw [mem_ball_zero_iff]; linarith) hε
  -- after `Ω` the map is holomorphic near `0`
  obtain ⟨HG, hHG⟩ := mqc_global hG
  have hhol : DifferentiableOn ℂ (fun w => G (D w)) (D.symm '' ball 0 1) :=
    hol_quot (D := D.symm) hb₁ (Str.mono hHG isOpen_ball (subset_univ _)) (by
      filter_upwards [hG.2.2] with z hz h1
      rw [hz, hb, indicator_of_mem h1])
  obtain ⟨η', hη', hD⟩ := Metric.continuousAt_iff.1 (D.continuous.continuousAt (x := 0)) ρ hρ0
  simp only [h0, dist_zero_right] at hD
  set τ := η' / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hDt : ∀ t ∈ ball (0 : ℂ) 2, ‖D (τ * t)‖ < ρ := fun t ht => hD (by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hτ0.le]
    have := mem_ball_zero_iff.1 ht
    calc _ < τ * 2 := by gcongr
      _ = η' := by rw [hτ]; ring)
  have hm : ∀ t ∈ ball (0 : ℂ) 2, Ω (D (τ * t)) = G (D (τ * t)) - G 0 := fun t ht => w1 _ (hDt t
      ht).le
  obtain ⟨l, Ω', c, l0, l1, c0, -, hΩ', e1, e2⟩ := extend_linear (R := 2) (ρ := ε) (m :=
      fun t => Ω (D (τ * t))) one_lt_two
    (DifferentiableOn.congr (f := fun t => G (D (τ * t)) - G 0) (by
      refine DifferentiableOn.sub_const (hhol.comp (by fun_prop) fun t ht => ?_) _
      exact ⟨D (τ * t), mem_ball_zero_iff.2 ((hDt t ht).trans_le hρ1), D.symm_apply_apply _⟩) hm)
    (fun a _ b _ e => mul_left_cancel₀ (by exact_mod_cast hτ0.ne' : (τ : ℂ) ≠ 0) (D.injective
        (Ω.injective e)))
    (fun t ht => by
      exact w3 _ (hDt t ht).le)
  have hτl : (τ * l : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hτ0 l0).ne'
  have key : ∀ z, ‖z‖ < τ * l → (Ω.trans Ω'.symm) (D z) = c / (τ * l) * z := fun z hz => by
    have h1 := e1 (z / (τ * l)) (by
      rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hτ0.le,
          Real.norm_of_nonneg l0.le, div_lt_one (mul_pos hτ0 l0)]; exact hz)
    have h2 : (τ : ℂ) * (l * (z / (τ * l))) = z := by rw [← mul_assoc, mul_div_cancel₀ _ hτl]
    simp only [h2] at h1
    rw [Homeomorph.trans_apply, ← h1, Homeomorph.symm_apply_apply]; ring
  refine ⟨Ω.trans Ω'.symm, Qc.trans hΩ (Qc.symm hΩ'), ?_, fun w hw => ?_, c / (τ * l),
      div_ne_zero c0 hτl, τ * l, mul_pos hτ0 l0, key⟩
  · have := key 0 (by rw [norm_zero]; exact mul_pos hτ0 l0)
    rwa [h0, mul_zero] at this
  · rw [Homeomorph.trans_apply, w2 w hw, Homeomorph.symm_apply_eq, e2 w hw]

/-- **The local normal form.** -/
theorem match_loc {D : ℂ ≃ₜ ℂ} (hq : Qc D) (h0 : D 0 = 0) {ρ r ε : ℝ} (hρ : 0 < ρ) (h : ρ < r)
    (hε : 0 < ε) :
    ∃ S S' : ℂ ≃ₜ ℂ, Qc S ∧ Qc S' ∧ S 0 = 0 ∧ S' 0 = 0 ∧ (∀ w, r ≤ ‖w‖ → S w = w) ∧ (∀ w,
        r ≤ ‖w‖ → S' w = w) ∧ ∀ w, ‖w‖ ≤ ρ → ‖S w‖ < ε ∧ S' (D (S w)) = w := by
  obtain ⟨S₁, a1, a2, a3, l, hl, δ, hδ, a4⟩ := loc_lin hq h0 (hρ.trans h)
  have hl' := norm_pos_iff.2 hl
  -- a small factor
  obtain ⟨x, hx0, hx⟩ := exists_between (show 0 < min (min δ ε / ρ) (min 1 (1 / ‖l‖)) by positivity)
  obtain ⟨hx1, hx2⟩ := lt_min_iff.1 hx
  obtain ⟨hx2, hx3⟩ := lt_min_iff.1 hx2
  rw [lt_div_iff₀ hρ] at hx1; rw [lt_div_iff₀ hl'] at hx3
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hxn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg hx0.le]
  obtain ⟨S, b1, b2, b3⟩ := sc hρ h hxc (by rw [hxn]; exact hx2.le)
  obtain ⟨T, c1, c2, c3⟩ := sc hρ h (c := l * x) (mul_ne_zero hl hxc)
      (by rw [norm_mul, hxn]; linarith)
  have z0 : ‖(0 : ℂ)‖ ≤ ρ := by rw [norm_zero]; exact hρ.le
  refine ⟨S, S₁.trans T.symm, b1, a1.trans c1.symm, by rw [b2 0 z0, mul_zero], ?_, b3,
      fun w hw => ?_, fun w hw => ?_⟩
  · rw [Homeomorph.trans_apply, a2, Homeomorph.symm_apply_eq, c2 0 z0, mul_zero]
  · rw [Homeomorph.trans_apply, a3 w hw, Homeomorph.symm_apply_eq, c3 w hw]
  · have hx4 : ‖(x : ℂ) * w‖ < min δ ε := by
      rw [norm_mul, hxn]
      calc _ ≤ x * ρ := by gcongr
        _ < min δ ε := hx1
    refine ⟨by rw [b2 w hw]; exact hx4.trans_le (min_le_right _ _), ?_⟩
    rw [Homeomorph.trans_apply, b2 w hw, a4, Homeomorph.symm_apply_eq, c2 w hw]
    · ring
    · exact hx4.trans_le (min_le_left _ _)

end MLC.Rd
