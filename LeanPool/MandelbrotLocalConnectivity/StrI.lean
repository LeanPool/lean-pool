/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrH
public import LeanPool.MandelbrotLocalConnectivity.Fibers
public import LeanPool.MandelbrotLocalConnectivity.LitRenD

/-! # Existence of the straightening [DH85, Chapter I, Theorem 1]

A quadratic-like map `g : U → V` with Riemann maps `ψ` of `U` and `φ` of `V`, `g (ψ t) = φ (t²)`,
is, in the coordinate `φ`, the restriction of a model map `Q` of the plane (`Mod`): `Q = (L z)²`
with `L = (s/c) Ω⁻¹`, where `Ω (c t) = φ⁻¹ (ψ (s t))` for `|t| < 1` and `Ω z = z` for `|z| ≥ ρ`
(`extend`).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.Str
open MLC.Gehr MLC.Fib
open NoWanderingDomains
open MLC.HC (QL Kf Hyb Cls)

/-- multiplication by a constant is quasiconformal, being a time map of a holomorphic motion
-/
lemma geometric_mul {a : ℂ} (ha : a ≠ 0) :
    ∃ K, IsQCGeometric (Homeomorph.mulLeft₀ a ha) K :=
  by
  have hM : Slod.IsMot univ fun s z => exp (s * (2 * log a)) * z :=
    by
    refine
      ⟨fun z _ => ?_, fun z _ => ?_, fun s _ x _ y _ e =>
        mul_left_cancel₀ (exp_ne_zero _) e⟩
    · rw [zero_mul, Complex.exp_zero, one_mul]
    · exact Differentiable.differentiableOn (by fun_prop)
  have hs : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  obtain ⟨b, -, hb⟩ :=
    BersR.isQCAnalytic (Near.schottky Uz.planeUnif) hM
      (fun s _ w => ⟨(exp (s * (2 * log a)))⁻¹ * w, mul_inv_cancel_left₀ (exp_ne_zero _) w⟩)
      hs
  refine ⟨b.K, ?_⟩
  have h1 := geometric hb
  have h2 : (fun z : ℂ => exp (1 / 2 * (2 * log a)) * z) = Homeomorph.mulLeft₀ a ha :=
    by
    funext z
    rw [show (1 / 2 : ℂ) * (2 * log a) = log a by ring, exp_log ha]; rfl
  rwa [h2] at h1

variable {g : ℂ → ℂ} {U V : Set ℂ}

/-- the model of a quadratic-like map; `φ` is the coordinate -/
structure Model (g : ℂ → ℂ) (U V : Set ℂ) (φ χ : ℂ → ℂ) (L : ℂ ≃ₜ ℂ) (A O : Set ℂ) : Prop where
  mod : Mod L A O
  openV : IsOpen V
  dφ : DifferentiableOn ℂ φ (ball 0 1)
  dχ : DifferentiableOn ℂ χ V
  mφ : MapsTo φ (ball 0 1) V
  mχ : MapsTo χ V (ball 0 1)
  left : ∀ w ∈ ball (0 : ℂ) 1, χ (φ w) = w
  right : ∀ z ∈ V, φ (χ z) = z
  sub : A ⊆ ball 0 1
  into : ∀ w ∈ A, φ w ∈ U
  dyn : ∀ w ∈ A, Qm L w ∈ ball (0 : ℂ) 1 ∧ g (φ w) = φ (Qm L w)
  ret : ∀ z ∈ U, g z ∈ U → χ z ∈ A
  zero : χ 0 = L.symm 0

/-- **every quadratic-like map has a model** -/
theorem exists_model (hQ : QL g U V) : ∃ φ χ L A O, Model g U V φ χ L A O := by
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, hUc, hUV⟩ := hQ
  obtain ⟨χ, c1, c2, c3, c4⟩ := h2.exists_inv
  obtain ⟨κ, k1, k2, k3, k4⟩ := h1.exists_inv
  have hVo : IsOpen V := HC.isOpen_unif h2
  have mφ : MapsTo φ (ball 0 1) V := fun w hw => by rw [← h2.image]; exact mem_image_of_mem φ hw
  have mψ : MapsTo ψ (ball 0 1) U := fun w hw => by rw [← h1.image]; exact mem_image_of_mem ψ hw
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hUV' : U ⊆ V := subset_closure.trans hUV
  have h0U : (0 : ℂ) ∈ U := by rw [← h1.zero]; exact mψ h00
  -- the radii
  obtain ⟨x, hx, hxm⟩ := hUc.exists_isMaxOn ⟨0, subset_closure h0U⟩
      (continuous_norm.comp_continuousOn (c1.continuousOn.mono hUV))
  have hx1 : ‖χ x‖ < 1 := mem_ball_zero_iff.1 (c2 (hUV hx))
  have hχU : ∀ z ∈ U, ‖χ z‖ ≤ ‖χ x‖ := fun z hz => hxm (subset_closure hz)
  obtain ⟨ρ, r1, r2⟩ := exists_between hx1
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt r1
  set s := Real.sqrt ((ρ + 1) / 2) with hs
  have hs2 : s ^ 2 = (ρ + 1) / 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs1 : s < 1 := by nlinarith
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hsn : ∀ t : ℂ, ‖(s : ℂ) * t‖ = s * ‖t‖ := fun t => by rw [norm_mul, norm_real,
      Real.norm_of_nonneg hs0.le]
  have hsm : ∀ t ∈ ball (0 : ℂ) (1 / s), (s : ℂ) * t ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [hsn]; rw [lt_div_iff₀ hs0] at ht; linarith
  obtain ⟨Ω, c, hc, hcρ, ⟨K, hK⟩, e1, e2⟩ := extend (m := fun t => χ (ψ (s * t))) (R := 1 / s)
      (ρ := ρ) ((one_lt_div hs0).2 hs1)
    (c1.comp (h1.diff.comp (by fun_prop) hsm) fun t ht => hUV' (mψ (hsm t ht)))
    (fun a ha b hb e => by
      have h5 : ψ (s * a) = ψ (s * b) := by rw [← c4 _ (hUV' (mψ (hsm a
        ha))), ← c4 _ (hUV' (mψ (hsm b hb)))]; exact congrArg φ e
      exact mul_left_cancel₀ hsc (h1.inj (hsm a ha) (hsm b hb) h5))
    (fun t ht => (hχU _ (mψ (hsm t ht))).trans_lt r1)
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have ha : (s : ℂ) / c ≠ 0 := div_ne_zero hsc hc
  set L : ℂ ≃ₜ ℂ := Ω.symm.trans (Homeomorph.mulLeft₀ _ ha) with hL
  have hLz : ∀ z, L z = s / c * Ω.symm z := fun z => rfl
  have hLn : ∀ z, ‖L z‖ = s / ‖c‖ * ‖Ω.symm z‖ := fun z => by rw [hLz, norm_mul, norm_div,
      norm_real, Real.norm_of_nonneg hs0.le]
  set A : Set ℂ := Ω.symm ⁻¹' ball 0 ‖c‖ with hA
  have hAt : ∀ z ∈ A, ∃ t : ℂ, ‖t‖ < 1 ∧ z = χ (ψ (s * t)) ∧ L z = s * t := fun z hz => by
    have hz' : ‖Ω.symm z‖ < ‖c‖ := mem_ball_zero_iff.1 hz
    refine ⟨Ω.symm z / c, by rw [norm_div, div_lt_one hcn]; exact hz', ?_, by rw [hLz]; field_simp⟩
    rw [← e1 _ (by rw [norm_div, div_lt_one hcn]; exact hz'), mul_div_cancel₀ _ hc,
        Ω.apply_symm_apply]
  have hst : ∀ t : ℂ, ‖t‖ < 1 → (s : ℂ) * t ∈ ball (0 : ℂ) 1 :=
      fun t ht => by rw [mem_ball_zero_iff, hsn]; nlinarith [norm_nonneg t]
  have hAφ : ∀ z ∈ A, L z ∈ ball (0 : ℂ) 1 ∧ φ z = ψ (L z) ∧ ‖z‖ < ρ := fun z hz => by
    obtain ⟨t, t1, t2, t3⟩ := hAt z hz
    have h5 := mψ (hst t t1)
    exact ⟨by rw [t3]; exact hst t t1, by rw [t3, t2, c4 _ (hUV' h5)],
        by rw [t2]; exact (hχU _ h5).trans_lt r1⟩
  have hO : ∀ z ∈ {z : ℂ | ρ < ‖z‖}, L z = s / c * z := fun z hz => by
    rw [hLz, show Ω.symm z = z by rw [Homeomorph.symm_apply_eq]; exact (e2 z (le_of_lt hz)).symm]
  have hκ : 1 < s ^ 2 / ρ := by rw [one_lt_div hρ, hs2]; linarith
  have hgrow : ∀ z ∈ {z : ℂ | ρ < ‖z‖}, s ^ 2 / ρ * ‖z‖ ≤ ‖Qm L z‖ := fun z hz => by
    have hz' : ρ < ‖z‖ := hz
    rw [Qm, hO z hz, norm_pow, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hs0.le]
    calc s ^ 2 / ρ * ‖z‖ = s ^ 2 * (ρ * ‖z‖) / ρ ^ 2 := by field_simp
      _ ≤ s ^ 2 * (‖z‖ * ‖z‖) / ‖c‖ ^ 2 := by gcongr
      _ = _ := by field_simp
  have hOO : MapsTo (Qm L) {z : ℂ | ρ < ‖z‖} {z : ℂ | ρ < ‖z‖} := fun z hz => by
    have hz' : ρ < ‖z‖ := hz
    have := hgrow z hz
    change ρ < ‖Qm L z‖; nlinarith
  have hS : Mod L A {z : ℂ | ρ < ‖z‖} := by
    refine ⟨?_, isOpen_ball.preimage Ω.symm.continuous, isOpen_lt continuous_const
        continuous_norm, ?_, ?_, hOO, fun z hz => ?_, fun z hz h => ?_, ?_, fun z hz => ?_⟩
    · obtain ⟨K', hK'⟩ := geometric_mul ha
      exact ⟨_, hK'.comp (symm_geometric hK)⟩
    · refine (k1.comp (h2.diff.mono fun z hz => mem_ball_zero_iff.2 ((hAφ z hz).2.2.trans r2))
        fun z hz => ?_).congr fun z hz => ?_
      · rw [(hAφ z hz).2.1]; exact mψ (hAφ z hz).1
      · rw [Function.comp, (hAφ z hz).2.1, k3 _ (hAφ z hz).1]
    · exact (Differentiable.differentiableOn (f := fun z : ℂ => (s : ℂ) / c * z) (by
        fun_prop)).congr hO
    · have h5 : ‖c‖ ≤ ‖Ω.symm z‖ := not_lt.1 fun h => hz (mem_ball_zero_iff.2 h)
      have h6 : s ≤ ‖L z‖ := by
        rw [hLn]
        calc s = s / ‖c‖ * ‖c‖ := by field_simp
          _ ≤ _ := by gcongr
      change ρ < ‖L z ^ 2‖
      rw [norm_pow]; nlinarith
    · exact absurd h (not_lt.2 (hAφ z hz).2.2.le)
    · refine isBounded_iff_forall_norm_le.2 ⟨ρ, fun z hz => not_lt.1 hz⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      have h5 : ∀ n : ℕ, (s ^ 2 / ρ) ^ n * ‖z‖ ≤ ‖(Qm L)^[n] z‖ := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', pow_succ']
          refine le_trans ?_ (hgrow _ (hOO.iterate n hz))
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by positivity)
      exact tendsto_atTop_mono h5 ((tendsto_pow_atTop_atTop_of_one_lt hκ).atTop_mul_const
          (hρ.trans hz))
  refine ⟨φ, χ, L, A, _, hS, hVo, h2.diff, c1, mφ, c2, c3, c4, fun z hz => mem_ball_zero_iff.2
      ((hAφ z hz).2.2.trans r2), fun w hw => ?_, fun w hw => ?_, fun z hz hgz => ?_, ?_⟩
  · rw [(hAφ w hw).2.1]; exact mψ (hAφ w hw).1
  · obtain ⟨a1, a2, -⟩ := hAφ w hw
    refine ⟨?_, by rw [a2, h3 _ a1, Qm]⟩
    rw [mem_ball_zero_iff] at a1 ⊢
    rw [Qm, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) a1 two_ne_zero
  · obtain ⟨t, ht, rfl⟩ : z ∈ ψ '' ball 0 1 := by rw [h1.image]; exact hz
    have ht2 : t ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at ht ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _)
          ht two_ne_zero
    have h5 : ‖t‖ ^ 2 < ρ := by
      have := (hχU _ hgz).trans_lt r1
      rwa [h3 t ht, c3 _ ht2, norm_pow] at this
    have h6 : ‖t‖ < s := by
      by_contra! h; nlinarith
    have h7 : ‖t / s‖ < 1 := by rw [norm_div, norm_real, Real.norm_of_nonneg
        hs0.le, div_lt_one hs0]; exact h6
    have h8 := e1 (t / s) h7
    rw [mul_div_cancel₀ _ hsc] at h8
    change Ω.symm (χ (ψ t)) ∈ ball 0 ‖c‖
    rw [← h8, Ω.symm_apply_apply, mem_ball_zero_iff, norm_mul]; nlinarith
  · have h5 := e1 0 (by simp)
    simp only [mul_zero, h1.zero] at h5
    rw [← h5, eq_comm, Homeomorph.symm_apply_eq, hLz, Ω.symm_apply_apply, mul_zero]

variable {φ χ : ℂ → ℂ} {L : ℂ ≃ₜ ℂ} {A O : Set ℂ}

/-- the filled Julia set in the coordinate -/
lemma Model.image_Kf (B : Model g U V φ χ L A O) (hQ : QL g U V) :
    Kf g U = φ '' {w | ∀ n, (Qm L)^[n] w ∈ A} :=
  by
  have hstep : ∀ {w}, w ∈ A → χ (g (φ w)) = Qm L w := fun {w} hw => by
    rw [(B.dyn w hw).2, B.left _ (B.dyn w hw).1]
  ext z
  constructor
  · intro hz
    have h1 : ∀ n, χ (g^[n] z) ∈ A := fun n =>
      B.ret _ (hz n) (by rw [← Function.iterate_succ_apply' g]; exact hz (n + 1))
    have h2 : ∀ n, (Qm L)^[n] (χ z) = χ (g^[n] z) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, ← hstep (h1 n), B.right _ (hQ.subset (hz n)),
          ← Function.iterate_succ_apply' g]
    exact ⟨χ z, fun n => by rw [h2]; exact h1 n, B.right z (hQ.subset (hz 0))⟩
  · rintro ⟨w, hw, rfl⟩ n
    have h2 : g^[n] (φ w) = φ ((Qm L)^[n] w) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, (B.dyn _ (hw n)).2, ←
          Function.iterate_succ_apply' (Qm L)]
    change g^[n] (φ w) ∈ U
    rw [h2]; exact B.into _ (hw n)

/-- what holds almost everywhere in the coordinate holds almost everywhere -/
lemma Model.ae (B : Model g U V φ χ L A O) {p : ℂ → Prop} (h : ∀ᵐ w, p w) :
    ∀ᵐ z, z ∈ V → p (χ z) :=
  by
  have h1 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((B.dφ.restrictScalars ℝ).mono (inter_subset_right (s := {w | ¬p w})))
      (measure_mono_null inter_subset_left (ae_iff.1 h))
  refine measure_mono_null ?_ h1
  intro z hz
  obtain ⟨hzV, hz⟩ := Classical.not_imp.1 hz
  exact ⟨χ z, ⟨hz, B.mχ hzV⟩, B.right z hzV⟩

/--
**existence of the straightening** [DH85, Chapter I, Theorem 1], for quadratic-like maps whose
critical point does not escape
-/
theorem exists_hybrid (hQ : QL g U V) (h0 : 0 ∈ Kf g U) : ∃ y : M, Hyb g (Kf g U) y :=
  by
  obtain ⟨φ, χ, L, A, O, B⟩ := exists_model hQ
  obtain ⟨h, y, ⟨H, hH⟩, hd, hdyn, hz, hhol⟩ := B.mod.straighten
  have hK := B.image_Kf hQ
  have him := B.mod.image_K hdyn
  have hχK : χ '' Kf g U = {w | ∀ n, (Qm L)^[n] w ∈ A} :=
    by
    rw [hK, image_image]
    exact
      (image_congr (s := {w | ∀ n, (Qm L)^[n] w ∈ A}) (g := fun w => w) fun w hw =>
            B.left w (B.sub (hw 0))).trans
        (image_id' _)
  have hhK :
    (fun z => h (χ z)) '' Kf g U =
      {z | Bornology.IsBounded (range fun n : ℕ => (f y)^[n] z)} :=
    by rw [← him, ← hχK, image_image]
  have hy : y ∈ M :=
    by
    have h1 : h (χ 0) ∈ (fun z => h (χ z)) '' Kf g U := ⟨0, h0, rfl⟩
    rw [hhK, B.zero, hz] at h1; exact h1
  have hχi : InjOn χ V := fun a ha b hb e => by rw [← B.right a ha, ← B.right b hb, e]
  set N := V ∩ χ ⁻¹' A with hN
  have hNo : IsOpen N := B.dχ.continuousOn.isOpen_inter_preimage B.openV B.mod.openA
  have hNV : N ⊆ V := inter_subset_left
  have hKN : Kf g U ⊆ N := fun z hz' =>
    ⟨hQ.subset (hz' 0), by
      have h1 := mem_image_of_mem χ hz'
      rw [hχK] at h1; exact h1 0⟩
  obtain ⟨H', hM⟩ := comp hH (of_hol hNo (B.dχ.mono hNV) (hχi.mono hNV)) (mapsTo_univ _ _)
  have hdχ : ∀ z ∈ V, HasDerivAt χ (deriv χ z) z ∧ deriv χ z ≠ 0 := fun z hz' =>
    ⟨(B.dχ.differentiableAt (B.openV.mem_nhds hz')).hasDerivAt,
      Koebe.deriv_ne_zero_of_injOn B.openV B.dχ hχi hz'⟩
  refine
    ⟨⟨y, hy⟩, N, fun z => h (χ z), H', hNo, hKN, hM.cont, hM.inj, hM.met, ?_, fun z hz' _ =>
      ?_, hhK, ?_⟩
  · rw [ae_restrict_iff' hNo.measurableSet]
    filter_upwards [B.ae hd] with z h1 hz'
    obtain ⟨h2, h3⟩ := h1 (hNV hz')
    obtain ⟨h4, h5⟩ := hdχ z (hNV hz')
    obtain ⟨t1, -, t3⟩ := RingD.fderiv_hol h4
    rw [show fderiv ℝ (fun z => h (χ z)) z = _ from
        (h2.hasFDerivAt.comp z t1.hasFDerivAt).fderiv,
      det_comp, t3]
    have := norm_pos_iff.2 h5
    positivity
  · have h1 := (B.dyn _ hz'.2)
    rw [B.right z hz'.1] at h1
    change h (χ (g z)) = f y (h (χ z))
    rw [h1.2, B.left _ h1.1, hdyn]
  · rw [ae_restrict_iff' hQ.isCompact_Kf.measurableSet]
    filter_upwards [B.ae hhol] with z h1 hz'
    have h2 : χ z ∈ {w | ∀ n, (Qm L)^[n] w ∈ A} := by rw [← hχK]; exact mem_image_of_mem χ hz'
    have hzV := hNV (hKN hz')
    exact (h1 hzV h2).comp z (hdχ z hzV).1.differentiableAt

/-- `LitRen.StrExists` is a theorem -/
theorem strExists : LitRen.StrExists := fun _ _ _ hQ h0 _ => exists_hybrid hQ h0

end MLC.Str
