/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrG

/-! # Quasiconformal surgery for maps of degree two

`Mod L A O`: a model map `Q z = (L z)²`, `L` a quasiconformal homeomorphism of `ℂ`, which is
holomorphic on the open sets `A` and `O`, maps `O` into itself and the complement of `A` into `O`;
the orbits in `O` tend to infinity. So every orbit meets the set where `Q` is not holomorphic at
most once.
`Mod.straighten`: `Q` is conjugate to a quadratic polynomial by a quasiconformal homeomorphism
that is conformal at almost every point whose orbit stays in `A`.

The invariant Beltrami coefficient is the limit of the coefficients of the iterates `Qⁿ`; at
almost every point this sequence is eventually constant. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate

namespace MLC.Str
open MLC.Gehr MLC.BersR MLC.Mr
open NoWanderingDomains

/-! ## 1. Null sets and the chain rule -/

/-- `z ↦ z²` pulls null sets back to null sets -/
lemma null_sq {E : Set ℂ} (hE : volume E = 0) : volume {z : ℂ | z ^ 2 ∈ E} = 0 :=
  by
  have h1 : volume {z : ℂ | z.re = 0} = 0 :=
    by
    have h2 : volume ((LinearMap.ker reLm : Submodule ℝ ℂ) : Set ℂ) = 0 :=
      Measure.addHaar_submodule volume _ fun h =>
        by
        have : (1 : ℂ) ∈ LinearMap.ker reLm := by rw [h]; trivial
        simp at this
    exact h2
  have hd : DifferentiableOn ℝ (fun w : ℂ => w ^ (1 / 2 : ℂ)) (E ∩ slitPlane) := fun w hw =>
    ((differentiableAt_id.cpow_const hw.2).restrictScalars ℝ).differentiableWithinAt
  have hE' : volume (E ∩ slitPlane) = 0 := measure_mono_null inter_subset_left hE
  have h3 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hE'
  have h4 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.neg hE'
  refine
    measure_mono_null (t := {z : ℂ | z.re = 0} ∪ (_ '' _ ∪ _ '' _))
      (fun z (hz : z ^ 2 ∈ E) => ?_) (measure_union_null h1 (measure_union_null h3 h4))
  by_cases h0 : z.re = 0
  · exact .inl h0
  refine .inr ?_
  have hs : z ^ 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_cases hi : z.im = 0
    · left; rw [sq, mul_re, hi]; simpa using h0
    · right; rw [sq, mul_im]; intro h; exact mul_ne_zero h0 hi (by linarith)
  have h5 : ((z ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = z ^ 2 := by rw [← cpow_nat_mul]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h | h
  · exact .inl ⟨z ^ 2, ⟨hz, hs⟩, h⟩
  · refine .inr ⟨z ^ 2, ⟨hz, hs⟩, ?_⟩
    simp only [Pi.neg_apply, h, neg_neg]

/-- precomposition with a map that is conformal at the point -/
lemma comp_right {F G : ℂ → ℂ} {z d : ℂ} (hF : DifferentiableAt ℝ F (G z))
    (hG : HasDerivAt G d z) :
    dz (fun u => F (G u)) z = dz F (G z) * d ∧
      dzbar (fun u => F (G u)) z = dzbar F (G z) * conj d :=
  by
  have h1 : HasFDerivAt F (wir (dz F (G z)) (dzbar F (G z))) (G z) := by
    rw [wir_dz]; exact hF.hasFDerivAt
  have h2 :
    HasFDerivAt G ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ)
      z :=
    hG.hasFDerivAt.restrictScalars ℝ
  refine dz_of ((h1.comp z h2).congr_fderiv ?_)
  ext v
  simp [wir_apply]; ring

/-- postcomposition with a map that is conformal at the image point -/
lemma comp_left {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F (G z))
    (hG : DifferentiableAt ℝ G z) (v : ℂ) :
    fderiv ℝ (fun u => F (G u)) z v = deriv F (G z) * fderiv ℝ G z v :=
  by
  have h1 :
    HasFDerivAt F
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F (G z))).restrictScalars ℝ) (G z) :=
    hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [show fderiv ℝ (fun u => F (G u)) z = _ from (h1.comp z hG.hasFDerivAt).fderiv]
  simp [mul_comm]

/-! ## 2. The model map -/

/-- the model map -/
def Qm (L : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ := L z ^ 2

/-- a model for a quadratic-like map -/
structure Mod (L : ℂ ≃ₜ ℂ) (A O : Set ℂ) : Prop where
  qc : ∃ K, IsQCGeometric L K
  openA : IsOpen A
  openO : IsOpen O
  holA : DifferentiableOn ℂ L A
  holO : DifferentiableOn ℂ L O
  maps : MapsTo (Qm L) O O
  out : ∀ z, z ∉ A → Qm L z ∈ O
  disj : ∀ z ∈ A, z ∉ O
  bdd : Bornology.IsBounded Oᶜ
  esc : ∀ z ∈ O, Tendsto (fun n : ℕ => (Qm L)^[n] z) atTop (Bornology.cobounded ℂ)

variable {L : ℂ ≃ₜ ℂ} {A O : Set ℂ}

namespace Mod

/-- `L` and `L⁻¹` in the analytic definition -/
lemma analytic (S : Mod L A O) : (∃ b, IsQCAnalytic L b) ∧ ∃ b, IsQCAnalytic L.symm b := by
  obtain ⟨K, hK⟩ := S.qc
  obtain ⟨b, -, h1⟩ := isQCAnalytic_of_isQCGeometric hK.1 hK
  obtain ⟨b', -, h2⟩ := isQCAnalytic_of_isQCGeometric hK.1 (symm_geometric hK)
  exact ⟨⟨b, h1⟩, b', h2⟩

/-- what holds almost everywhere holds almost everywhere at the image point -/
lemma ae_map (S : Mod L A O) {p : ℂ → Prop} (h : ∀ᵐ z, p z) : ∀ᵐ z, p (Qm L z) := by
  obtain ⟨-, b, hb⟩ := S.analytic
  refine measure_mono_null ?_ (null_global hb (null_sq (ae_iff.1 h)))
  intro z hz
  exact ⟨L z, hz, L.symm_apply_apply z⟩

lemma ae_orbit (S : Mod L A O) {p : ℂ → Prop} (h : ∀ᵐ z, p z) :
    ∀ᵐ z, ∀ n : ℕ, p ((Qm L)^[n] z) :=
  by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply] using S.ae_map ih

/-- the good points -/
def Good (L : ℂ ≃ₜ ℂ) (k : ℝ) (z : ℂ) : Prop :=
  DifferentiableAt ℝ (Qm L) z ∧
    0 < (fderiv ℝ (Qm L) z).det ∧ ‖dzbar (Qm L) z‖ ≤ k * ‖dz (Qm L) z‖

lemma ae_good (S : Mod L A O) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ᵐ z, Good L k z :=
  by
  obtain ⟨⟨b, hb⟩, -⟩ := S.analytic
  obtain ⟨H, hH⟩ := mqc_global hb
  obtain ⟨k, k0, k1, hk⟩ := coeff_le hH (hb.1.2.mono fun z h _ => h)
  refine ⟨k, k0, k1, ?_⟩
  have h0 : ∀ᵐ z : ℂ, z ≠ L.symm 0 :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton (L.symm 0))
  filter_upwards [IsQCAnalytic.ae_differentiableAt hb, hb.1.2, hk, h0] with z a1 a2 a3 a4
  have hL : L z ≠ 0 := fun h => a4 (by rw [← h, L.symm_apply_apply])
  have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * L z) (L z) := by
    simpa using hasDerivAt_pow 2 (L z)
  have h1 : HasFDerivAt (Qm L) _ z :=
    hsq.hasFDerivAt.restrictScalars ℝ |>.comp z a1.hasFDerivAt
  have h2 : ∀ v, fderiv ℝ (Qm L) z v = 2 * L z * fderiv ℝ L z v := fun v =>
    by
    have := comp_left (F := fun w : ℂ => w ^ 2) hsq.differentiableAt a1 v
    rwa [hsq.deriv] at this
  have h3 : HasFDerivAt (Qm L) (wir (2 * L z * dz L z) (2 * L z * dzbar L z)) z :=
    h1.congr_fderiv
      (by rw [← h1.fderiv]; ext v; rw [h2, ← wir_dz L, wir_apply, wir_apply]; ring)
  obtain ⟨h4, h5⟩ := dz_of h3
  have hn : 0 < ‖2 * L z‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero hL)
  refine ⟨h1.differentiableAt, ?_, ?_⟩
  · rw [BersR.det_eq, h4, h5, norm_mul _ (dz L z), norm_mul _ (dzbar L z)]
    rw [BersR.det_eq] at a2
    nlinarith [mul_pos (mul_pos hn hn) a2]
  · rw [h4, h5, norm_mul _ (dz L z), norm_mul _ (dzbar L z)]
    nlinarith [a3 (mem_univ z)]

/-- every point of the orbit is good -/
def Orb (L : ℂ ≃ₜ ℂ) (k : ℝ) (z : ℂ) : Prop := ∀ n : ℕ, Good L k ((Qm L)^[n] z)

variable {k : ℝ} {z : ℂ}

lemma Orb.next (h : Orb L k z) : Orb L k (Qm L z) := fun n => by
  simpa only [Function.iterate_succ_apply] using h (n + 1)

lemma iter_succ (n : ℕ) : (Qm L)^[n + 1] = fun z => (Qm L)^[n] (Qm L z) := Function.iterate_succ _ _
lemma iter_add (n i : ℕ) : (Qm L)^[n + i] = fun z => (Qm L)^[n] ((Qm L)^[i] z) :=
  Function.iterate_add _ _ _

lemma Orb.diff (h : Orb L k z) (n : ℕ) :
    DifferentiableAt ℝ (Qm L)^[n] z ∧ 0 < (fderiv ℝ (Qm L)^[n] z).det := by
  induction n generalizing z with
  | zero =>
    refine ⟨differentiableAt_id, ?_⟩
    rw [Function.iterate_zero, fderiv_id]; simp [ContinuousLinearMap.det]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih h.next
    obtain ⟨g1, g2, -⟩ := h 0
    have h3 := h1.hasFDerivAt.comp z g1.hasFDerivAt
    rw [iter_succ]
    refine ⟨h3.differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun z => (Qm L)^[n] (Qm L z)) z = _ from h3.fderiv, det_comp]
    exact mul_pos h2 g2

lemma holQ (S : Mod L A O) (hz : z ∈ A ∨ z ∈ O) : DifferentiableAt ℂ (Qm L) z := by
  rcases hz with hz | hz
  · exact (S.holA.differentiableAt (S.openA.mem_nhds hz)).pow 2
  · exact (S.holO.differentiableAt (S.openO.mem_nhds hz)).pow 2

/-- the iterates are conformal along an orbit in `A ∪ O` -/
lemma holA_iter (S : Mod L A O) {n : ℕ} (h : ∀ i < n, (Qm L)^[i] z ∈ A ∨ (Qm L)^[i] z ∈ O) :
    DifferentiableAt ℂ (Qm L)^[n] z := by
  induction n generalizing z with
  | zero => exact differentiableAt_id
  | succ n ih =>
    rw [iter_succ]
    refine DifferentiableAt.comp z (ih fun i hi => ?_) (S.holQ (h 0 (by omega)))
    have := h (i + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

lemma iter_O (S : Mod L A O) (hz : z ∈ O) (n : ℕ) : (Qm L)^[n] z ∈ O := S.maps.iterate n hz

lemma holO_iter (S : Mod L A O) (hz : z ∈ O) (n : ℕ) : DifferentiableAt ℂ (Qm L)^[n] z :=
  S.holA_iter fun i _ => .inr (S.iter_O hz i)

/-- the iterates are uniformly quasiconformal: only one step is not conformal -/
lemma bound (S : Mod L A O) (hk : 0 ≤ k) (h : Orb L k z) (n : ℕ) :
    ‖dzbar (Qm L)^[n] z‖ ≤ k * ‖dz (Qm L)^[n] z‖ := by
  induction n generalizing z with
  | zero => rw [dz_hol (h := (Qm L)^[0]) differentiableAt_id, norm_zero]; positivity
  | succ n ih =>
    rw [iter_succ]
    by_cases hz : z ∈ A
    · obtain ⟨h1, h2⟩ := comp_right (h.next.diff n).1 (S.holQ (.inl hz)).hasDerivAt
      rw [h1, h2, norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih h.next) (norm_nonneg _)
    · have hO := S.out z hz
      obtain ⟨g1, g2, g3⟩ : Good L k z := h 0
      have h1 := comp_left (S.holO_iter hO n) g1
      have hd := dz_ne_zero g2
      have h2 :=
        prop_of_coeff (h := fun z => (Qm L)^[n] (Qm L z)) (m :=
          dzbar (Qm L) z / dz (Qm L) z) g2 (by rw [div_mul_cancel₀ _ hd])
          (coeff_of_prop (by rw [div_mul_cancel₀ _ hd]) h1)
      rw [coeff_of_prop (m := dzbar (Qm L) z / dz (Qm L) z) (by rw [div_mul_cancel₀ _ hd])
          h1,
        norm_mul, norm_div]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (norm_pos_iff.2 hd)]; exact g3

/-- the invariant coefficient -/
noncomputable def mu (L : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => dzbar (Qm L)^[n] z / dz (Qm L)^[n] z

lemma mu_meas : Measurable (mu L) :=
  (StronglyMeasurable.limUnder fun _n => (coeff_meas _).stronglyMeasurable).measurable

/-- the coefficients of the iterates are eventually constant -/
lemma mu_spec (S : Mod L A O) (h : Orb L k z) :
    ∃ N, ∀ n ≥ N, dzbar (Qm L)^[n] z = mu L z * dz (Qm L)^[n] z :=
  by
  have key :
    ∀ (m : ℂ) (N : ℕ), (∀ n ≥ N, dzbar (Qm L)^[n] z = m * dz (Qm L)^[n] z) → mu L z = m :=
    fun m N hN => by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hN n hn, mul_div_cancel_right₀ _ (dz_ne_zero (h.diff n).2)]
  suffices hs : ∃ (m : ℂ) (N : ℕ), ∀ n ≥ N, dzbar (Qm L)^[n] z = m * dz (Qm L)^[n] z
    by
    obtain ⟨m, N, hN⟩ := hs
    exact ⟨N, by rw [key m N hN]; exact hN⟩
  by_cases hA : ∀ i, (Qm L)^[i] z ∈ A
  · exact
      ⟨0, 0, fun n _ => by rw [zero_mul]; exact dz_hol (S.holA_iter fun i _ => .inl (hA i))⟩
  · push Not at hA
    obtain ⟨i, hi⟩ := hA
    have hO : (Qm L)^[i + 1] z ∈ O := by rw [Function.iterate_succ_apply']; exact S.out _ hi
    refine ⟨dzbar (Qm L)^[i + 1] z / dz (Qm L)^[i + 1] z, i + 1, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := comp_left (S.holO_iter hO j) (h.diff (i + 1)).1
    rw [← iter_add] at h1
    exact coeff_of_prop (by rw [div_mul_cancel₀ _ (dz_ne_zero (h.diff (i + 1)).2)]) h1

/-- the coefficient vanishes where the orbit stays in `A` -/
lemma mu_zero (S : Mod L A O) (hA : ∀ i, (Qm L)^[i] z ∈ A) : mu L z = 0 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun n => ?_)
  rw [dz_hol (S.holA_iter fun i _ => .inl (hA i)), zero_div]

/-- **straightening of the model map** -/
theorem straighten (S : Mod L A O) : ∃ (h : ℂ ≃ₜ ℂ) (y : ℂ), (∃ H, MQc univ h H) ∧ (∀ᵐ z,
    DifferentiableAt ℝ h z ∧ 0 < (fderiv ℝ h z).det) ∧ (∀ z, h (Qm L z) = f y (h z))
    ∧ h (L.symm 0) = 0 ∧
    ∀ᵐ z, (∀ n, (Qm L)^[n] z ∈ A) → DifferentiableAt ℂ h z := by
  obtain ⟨k, k0, k1, hg⟩ := S.ae_good
  have horb : ∀ᵐ z, Orb L k z := S.ae_orbit hg
  obtain ⟨b, hb, -⟩ := exists_beltrami (mu_meas (L := L)) k0 k1 (by
    filter_upwards [horb] with z hz
    obtain ⟨N, hN⟩ := S.mu_spec hz
    have h1 := S.bound k0 hz N
    rw [hN N le_rfl, norm_mul] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 (dz_ne_zero (hz.diff N).2)))
  obtain ⟨w, hw⟩ := mrmt_exists b
  set W : ℂ ≃ₜ ℂ := hw.1.1.homeomorph w
  have hW : IsQCAnalytic W b := hw
  obtain ⟨H, hH⟩ := mqc_global hW
  obtain ⟨⟨bL, hbL⟩, -⟩ := S.analytic
  obtain ⟨H₁, hH₁⟩ := mqc_global hbL
  have hWg : ∀ᵐ z, DifferentiableAt ℝ W z ∧ 0 < (fderiv ℝ W z).det ∧ dzbar W z = mu L z * dz W z
      := by
    filter_upwards [IsQCAnalytic.ae_differentiableAt hW, hW.1.2, hW.2.2] with z a1 a2 a3
    exact ⟨a1, a2, by rw [a3, hb]⟩
  -- the coefficient is invariant
  have hinv : ∀ᵐ z, dzbar (fun u => W (Qm L u)) z = mu L z * dz (fun u => W (Qm L u)) z := by
    filter_upwards [horb, S.ae_map hWg] with z hz ⟨a1, a2, a3⟩
    obtain ⟨N, hN⟩ := S.mu_spec hz
    obtain ⟨N', hN'⟩ := S.mu_spec hz.next
    set n := max N N' with hn
    have h1 := hN (n + 1) (by omega)
    have h2 := hN' n (by omega)
    obtain ⟨d1, d2⟩ := hz.next.diff n
    have h3 := prop_of_coeff d2 h2 a3
    have g1 : DifferentiableAt ℝ (Qm L) z := (hz 0).1
    refine coeff_of_prop h1 (c := dz W (Qm L z) / dz (Qm L)^[n] (Qm L z)) fun v => ?_
    rw [iter_succ, show fderiv ℝ (fun u => W (Qm L u)) z = _ from (a1.hasFDerivAt.comp z
        g1.hasFDerivAt).fderiv, show fderiv ℝ (fun u => (Qm L)^[n] (Qm L u)) z = _ from
        (d1.hasFDerivAt.comp z g1.hasFDerivAt).fderiv]
    exact h3 _
  -- so the conjugate map is entire
  set P : ℂ → ℂ := fun ζ => W (Qm L (W.symm ζ)) with hP
  set v : ℂ ≃ₜ ℂ := W.symm.trans L with hv
  have hv0 : v.symm 0 = W (L.symm 0) := rfl
  have hQc : Continuous (Qm L) := L.continuous.pow 2
  have hPd : ∀ ζ, ζ ≠ v.symm 0 → DifferentiableAt ℂ P ζ := fun ζ hζ => by
    set p := L (W.symm ζ) with hp
    have hp0 : p ≠ 0 := fun h => hζ (by rw [hv0, ← h, hp, L.symm_apply_apply, W.apply_symm_apply])
    obtain ⟨H₂, hH₂⟩ := comp hH (of_hol (HP_open p) (by fun_prop) (HP_inj p)) (mapsTo_univ _ _)
    obtain ⟨H₃, hH₃⟩ := comp hH₂ (mono hH₁ ((HP_open p).preimage L.continuous) (subset_univ _))
        (mapsTo_preimage _ _)
    have h1 := hol_quot hW hH₃ (by rw [hb]; exact hinv.mono fun z h _ => h)
    refine h1.differentiableAt ((W.isOpenMap _ ((HP_open p).preimage L.continuous)).mem_nhds
        ⟨W.symm ζ, mem_HP hp0, W.apply_symm_apply ζ⟩)
  obtain ⟨a, β, ha, hab⟩ := quad_of_fold (P := P) (v := v) (W.continuous.comp (hQc.comp
      W.symm.continuous)) hPd fun ζ ζ' => by
    rw [hP]
    simp only [W.injective.eq_iff, Qm]
    exact sq_eq_sq_iff_eq_or_eq_neg
  -- normalization
  set ζ₀ := v.symm 0 with hζ₀
  obtain ⟨h, hh⟩ : ∃ h : ℂ ≃ₜ ℂ, ∀ z, h z = a * (W z - ζ₀) := ⟨(W.trans (Homeomorph.subRight
      ζ₀)).trans (Homeomorph.mulLeft₀ a ha), fun z => rfl⟩
  have hhf : (h : ℂ → ℂ) = fun z => (fun w => a * (w - ζ₀)) (W z) := funext hh
  have hT : ∀ w, HasDerivAt (fun w => a * (w - ζ₀)) a w :=
    fun w => by simpa using ((hasDerivAt_id w).sub_const ζ₀).const_mul a
  refine ⟨h, a * (β - ζ₀), ?_, ?_, fun z => ?_, ?_, ?_⟩
  · rw [hhf]
    exact comp (h := fun w => a * (w - ζ₀)) (of_hol isOpen_univ (fun w _ => (hT
        w).differentiableAt.differentiableWithinAt) fun x _ y _ e => sub_left_injective
        (mul_left_cancel₀ ha e)) hH (mapsTo_univ _ _)
  · filter_upwards [hWg] with z ⟨a1, a2, _⟩
    obtain ⟨t1, -, t3⟩ := RingD.fderiv_hol (hT (W z))
    have h1 := t1.hasFDerivAt.comp z a1.hasFDerivAt
    rw [hhf]
    refine ⟨h1.differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun z => (fun w => a * (w - ζ₀)) (W z)) z = _ from h1.fderiv, det_comp, t3]
    have := norm_pos_iff.2 ha
    positivity
  · have h1 := hab (W z)
    rw [hP] at h1
    simp only [W.symm_apply_apply] at h1
    rw [hh, hh, h1, f]; ring
  · rw [hh, ← hv0, sub_self, mul_zero]
  · filter_upwards [hWg] with z ⟨a1, _, a3⟩ hA
    rw [S.mu_zero hA, zero_mul] at a3
    rw [hhf]
    exact (hT (W z)).differentiableAt.comp z (hol_of_dz a1 a3)

/-- the points whose orbits stay in `A` are mapped onto the filled Julia set -/
theorem image_K (S : Mod L A O) {h : ℂ ≃ₜ ℂ} {y : ℂ} (hc : ∀ z, h (Qm L z) = f y (h z)) :
    h '' {z | ∀ n, (Qm L)^[n] z ∈ A} =
      {z | Bornology.IsBounded (range fun n : ℕ => (f y)^[n] z)} :=
  by
  have hit : ∀ (n : ℕ) z, (f y)^[n] (h z) = h ((Qm L)^[n] z) := fun n => by
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hc, ih]
  have key :
    ∀ z,
      (∀ n, (Qm L)^[n] z ∈ A) ↔ Bornology.IsBounded (range fun n : ℕ => (f y)^[n] (h z)) :=
    fun z => by
    simp only [hit]
    constructor
    · intro hz
      have h1 : ∀ n, (Qm L)^[n] z ∈ Oᶜ := fun n => S.disj _ (hz n)
      have h2 : IsCompact (closure Oᶜ) := S.bdd.isCompact_closure
      refine (h2.image h.continuous).isBounded.subset ?_
      rintro _ ⟨n, rfl⟩
      exact mem_image_of_mem h (subset_closure (h1 n))
    · intro hb n
      by_contra hn
      have hO : (Qm L)^[n + 1] z ∈ O := by rw [Function.iterate_succ_apply']; exact S.out _ hn
      have h1 := S.esc _ hO
      have h2 :
        Tendsto (fun j : ℕ => h ((Qm L)^[j] ((Qm L)^[n + 1] z))) atTop
          (Bornology.cobounded ℂ) :=
        by
        rw [Metric.cobounded_eq_cocompact] at h1 ⊢
        exact h.isClosedEmbedding.tendsto_cocompact.comp h1
      obtain ⟨j, hj⟩ := (h2.eventually (Bornology.isBounded_def.1 hb)).exists
      exact hj ⟨j + (n + 1), by simp only [Function.iterate_add_apply]⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (key z).1 hz
  · intro hw
    exact ⟨h.symm w, (key _).2 (by rw [h.apply_symm_apply]; exact hw), h.apply_symm_apply w⟩

end Mod

end MLC.Str
