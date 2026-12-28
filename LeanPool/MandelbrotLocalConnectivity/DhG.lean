/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DhF
public import LeanPool.MandelbrotLocalConnectivity.DhC
public import LeanPool.MandelbrotLocalConnectivity.LyA

/-! # Two close maps of one class are conjugate by a principal solution with small coefficient

`Dh.lyClose : Ly.Close`. Let `h`, `h'` be near the base point of a slice, both of class `x`.
* In the coordinate `v + a² z` of the target they are pairs `q`, `q'` (`frame`); `Dh.close` gives
  a conjugacy `hHat` of the pairs, the identity for `|z| ≥ ρ₁`.
* In the coordinate of the disk `Q` this is the translation by `v' - v` near the unit circle. So
  it is followed by a homeomorphism (`shift`) that is this translation on `|u| ≤ ρ₂` and the
  identity for `|u| ≥ ρ₃`. Hence the conjugacy holds near the filled Julia set only.
* `glueT`: the result, extended by the identity, is a homeomorphism of the plane. `princ`: it is
  the principal solution of its coefficient. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Dh
open MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains
open MLC.HC (QL Kf Cls Tan fn cs Slice)

/-! ## 1. Derivatives along a conjugacy -/

/-- the chain rule for `A ∘ g = G ∘ B`, `g` and `G` holomorphic -/
lemma wir_conj {A B g G : ℂ → ℂ} {z g' G' : ℂ} (hg : HasDerivAt g g' z)
    (hG : HasDerivAt G G' (B z)) (h1 : DifferentiableAt ℝ B z)
    (h2 : DifferentiableAt ℝ A (g z)) (he : (fun u => A (g u)) =ᶠ[𝓝 z] fun u => G (B u)) :
    dz A (g z) * g' = G' * dz B z ∧ dzbar A (g z) * conj g' = G' * dzbar B z :=
  by
  have a1 : HasFDerivAt B (wir (dz B z) (dzbar B z)) z := by rw [wir_dz]; exact h1.hasFDerivAt
  have b1 : HasFDerivAt (fun u => G (B u)) (wir (G' * dz B z) (G' * dzbar B z)) z :=
    by
    have h3 :
      wir (G' * dz B z) (G' * dzbar B z) = (wir G' 0).comp (wir (dz B z) (dzbar B z)) :=
      ContinuousLinearMap.ext fun v => by
        rw [ContinuousLinearMap.comp_apply, wir_apply, wir_apply, wir_apply]; ring
    rw [h3]; exact (hol_wir hG).comp z a1
  obtain ⟨c1, c2⟩ := dz_of b1
  obtain ⟨d1, d2⟩ := comp_right h2 hg
  have e := he.fderiv_eq (𝕜 := ℝ)
  have e1 : dz (fun u => A (g u)) z = dz (fun u => G (B u)) z := by simp only [dz, e]
  have e2 : dzbar (fun u => A (g u)) z = dzbar (fun u => G (B u)) z := by
    simp only [dzbar, e]
  exact ⟨by rw [← d1, e1, c1], by rw [← d2, e2, c2]⟩

/-- the dilatation of `B` at `z` is that of `A` at `g z` -/
lemma bel_conj {A B g G : ℂ → ℂ} {k : ℝ} {z g' G' : ℂ} (hg : HasDerivAt g g' z)
    (hG : HasDerivAt G G' (B z)) (hG0 : G' ≠ 0) (h1 : DifferentiableAt ℝ B z)
    (h2 : DifferentiableAt ℝ A (g z)) (he : (fun u => A (g u)) =ᶠ[𝓝 z] fun u => G (B u))
    (hb : Bel A k (g z)) : Bel B k z :=
  by
  obtain ⟨e1, e2⟩ := wir_conj hg hG h1 h2 he
  have e1 := congrArg norm e1
  have e2 := congrArg norm e2
  rw [norm_mul, norm_mul] at e1 e2
  rw [RCLike.norm_conj] at e2
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 hG0)
  rw [← e2]
  calc
    ‖dzbar A (g z)‖ * ‖g'‖ ≤ k * ‖dz A (g z)‖ * ‖g'‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = k * (‖dz A (g z)‖ * ‖g'‖) := by ring
    _ = ‖G'‖ * (k * ‖dz B z‖) := by rw [e1]; ring

lemma bel_congr {A B : ℂ → ℂ} {k : ℝ} {z : ℂ} (h : A =ᶠ[𝓝 z] B) (hb : Bel B k z) : Bel A k z := by
  have e := h.fderiv_eq (𝕜 := ℝ)
  rw [Bel, dzbar, dz, e]; exact hb

lemma bel_id {k : ℝ} (hk : 0 ≤ k) (z : ℂ) : Bel (fun u => u) k z := by
  rw [Bel, dz_hol (h := fun u => u) differentiableAt_id, norm_zero]; positivity

/-! ## 2. Homeomorphisms -/

/-- the affine map `v + c z` -/
def Af (v c : ℂ) (hc : c ≠ 0) : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addLeft v)

lemma af_apply {v c : ℂ} {hc : c ≠ 0} (z : ℂ) : Af v c hc z = v + c * z := rfl
lemma af_symm {v c : ℂ} {hc : c ≠ 0} (z : ℂ) : (Af v c hc).symm z = (z - v) / c := by
  rw [Homeomorph.symm_apply_eq, af_apply]; field_simp; ring

lemma af_geo (v c : ℂ) (hc : c ≠ 0) : ∃ K, IsQCGeometric (Af v c hc) K := by
  obtain ⟨K, hK⟩ := geometric_mul hc
  refine ⟨K, ?_⟩
  convert geo_trans hK (v / c) using 1
  funext z
  change v + c * z = c * (z + v / c)
  field_simp; ring

/-- a homeomorphism that is a translation on `|u| ≤ ρ₂` and the identity for `|u| ≥ ρ₃` -/
lemma shift {ρ₂ ρ₃ : ℝ} {τ : ℂ} (h : ρ₂ < ρ₃) (hτ : ‖τ‖ < ρ₃ - ρ₂) :
    ∃ (S : ℂ ≃ₜ ℂ) (b : BeltramiCoeff),
      IsQCAnalytic S b ∧
        b.normInf ≤ ‖τ‖ / (ρ₃ - ρ₂) ∧
          (∀ u, ‖u‖ ≤ ρ₂ → S u = u + τ) ∧ ∀ u, ρ₃ ≤ ‖u‖ → S u = u :=
  by
  have h0 : 0 < ρ₃ - ρ₂ := by linarith
  set T : ℂ := τ * ((ρ₃ - ρ₂) / ‖τ‖ : ℝ) with hT
  have hTn : ‖T‖ ≤ ρ₃ - ρ₂ :=
    by
    rw [hT, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne τ 0 with rfl | h1
    · simp; linarith
    · have := norm_pos_iff.2 h1; field_simp; rfl
  have hs : ‖((‖τ‖ / (ρ₃ - ρ₂) : ℝ) : ℂ)‖ = ‖τ‖ / (ρ₃ - ρ₂) := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have hsT : ((‖τ‖ / (ρ₃ - ρ₂) : ℝ) : ℂ) * T = τ :=
    by
    rcases eq_or_ne τ 0 with rfl | h1
    · simp [hT]
    · have := norm_ne_zero_iff.2 h1
      rw [hT, mul_left_comm, ← ofReal_mul, div_mul_div_cancel₀ h0.ne', div_self this,
        ofReal_one, mul_one]
  obtain ⟨S, ⟨b, b1, b2⟩, c1, c2⟩ :=
    mot_ext' (D := closedBall (0 : ℂ) ρ₂) (F := fun s a => a + s * T) (ρ := ρ₃) (by simp)
      (fun a _ => by fun_prop) (fun s _ a _ b _ e => add_right_cancel e)
      (fun s hs a ha => by
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_mul]
        have h1 := mem_ball_zero_iff.1 hs
        have h2 := mem_closedBall_zero_iff.1 ha
        have h3 : ‖s‖ * ‖T‖ ≤ ‖s‖ * (ρ₃ - ρ₂) :=
          mul_le_mul_of_nonneg_left hTn (norm_nonneg _)
        nlinarith)
      (s := ((‖τ‖ / (ρ₃ - ρ₂) : ℝ) : ℂ))
      (by rw [mem_ball_zero_iff, hs, div_lt_one h0]; exact hτ)
  exact
    ⟨S, b, b2, b1.trans_eq hs, fun u hu => by rw [c1 u (mem_closedBall_zero_iff.2 hu), hsT],
      c2⟩

/-- a homeomorphism that is the identity outside a set maps the set to itself -/
lemma perm {D : ℂ ≃ₜ ℂ} {S : Set ℂ} (h : ∀ z ∉ S, D z = z) {z : ℂ} (hz : z ∈ S) : D z ∈ S := by
  by_contra h1
  have h2 := D.injective (h _ h1)
  exact h1 (by rw [h2]; exact hz)

lemma lin_lim {c l : ℂ} (h : Tendsto (fun z : ℂ => c * z) (cocompact ℂ) (𝓝 l)) : c = 0 := by
  have n2 : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  have h2 := h.comp n2
  have h3 := (h2.comp (tendsto_add_atTop_nat 1)).sub h2
  refine tendsto_nhds_unique (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ))) ?_
  rw [sub_self] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp]; push_cast; ring

/--
**a quasiconformal homeomorphism that is the identity near infinity is the principal solution of
its coefficient**
-/
theorem princ {D : ℂ ≃ₜ ℂ} {b : BeltramiCoeff} {R : ℝ} (hD : IsQCAnalytic D b)
    (hR : ∀ z, R < ‖z‖ → D z = z) (hb : ∀ z, R < ‖z‖ → b.μ z = 0) :
    IsPrincipalSolution b D :=
  by
  obtain ⟨f, hf⟩ := exists_isPrincipalSolution b hb
  have hfq := hf.isQCAnalytic
  set F : ℂ ≃ₜ ℂ := hfq.1.1.homeomorph f
  have hF : IsQCAnalytic F b := hfq
  obtain ⟨H, hH⟩ := mqc_global hD
  have h1 := hol_quot hF hH (hD.2.2.mono fun z h _ => h)
  have h2 : Differentiable ℂ fun w => D (F.symm w) := by
    rw [image_univ, F.surjective.range_eq] at h1; exact differentiableOn_univ.1 h1
  obtain ⟨α, β, hα, hab⟩ :=
    eq_affine_of_differentiable_of_injective h2 (D.injective.comp F.symm.injective)
  have h3 : ∀ z, D z = α * f z + β := fun z => by have := congrFun hab (F z); rwa
      [F.symm_apply_apply] at this
  have h4 := hf.tendsto_sub_id_cocompact
  have h5 : Tendsto (fun z : ℂ => (1 - α) * z) (cocompact ℂ) (𝓝 (α * 0 + β)) :=
    by
    refine ((h4.const_mul α).add_const β).congr' ?_
    filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with z hz
    have h6 := h3 z
    rw [hR z (by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz)] at h6
    linear_combination -h6
  have h7 : α = 1 := by linear_combination -lin_lim h5
  have h8 : β = 0 :=
    by
    simp only [h7, sub_self, zero_mul, one_mul, zero_add] at h5
    exact (tendsto_nhds_unique h5 tendsto_const_nhds)
  have h9 : (D : ℂ → ℂ) = f := by funext z; rw [h3, h7, h8]; ring
  rw [h9]; exact hf

/-! ## 3. The gluing -/

/-- the homeomorphism of the plane, from a homeomorphism `D` in the coordinate `(u - v) / a²`, `u`
the coordinate of the disk `V` -/
theorem glueE {φ χ : ℂ → ℂ} {a ρ₁ ρ₂ ρ₃ k : ℝ} {v v' c₀ : ℂ} {V : Set ℂ} (ha : 0 < a)
    (hφ : Unif φ V c₀) (c1 : DifferentiableOn ℂ χ V) (c3 : ∀ w ∈ ball (0 : ℂ) 1, χ (φ w) = w)
    (c4 : ∀ z ∈ V, φ (χ z) = z)
    {D : ℂ ≃ₜ ℂ} {b : BeltramiCoeff} (hD : IsQCAnalytic D b) (hbk : b.normInf ≤ k) (hk1 : k < 1)
        (hid : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → D z = z) (hρ₁ : ρ₁ < 1) (h2 : ‖v‖ + a ^ 2 < ρ₂) (h23 : ρ₂ < ρ₃)
        (h3 : ρ₃ < 1) (hτ : ‖v' - v‖ / (ρ₃ - ρ₂) ≤ k) :
    ∃ (E : ℂ ≃ₜ ℂ) (K : ℝ), IsQCGeometric E K ∧ (∀ᵐ z, Bel E k z) ∧ (∀ z, z ∉ φ '' ball 0 ρ₃ → E z
        = z) ∧ (∀ u : ℂ, ‖u‖ < ρ₂ → E (φ u) = φ (v' + a ^ 2 * D ((u - v) / a ^ 2))) ∧
      ∀ P : ℂ → Prop, (∀ᵐ x, P x) → ∀ᵐ z, z ∈ φ '' ball 0 ρ₃ → P ((χ z - v) / a ^ 2) := by
  have hac : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 ha.ne')
  have hna : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by rw [norm_pow, norm_real, Real.norm_of_nonneg ha.le]
  have ha2 : 0 < a ^ 2 := by positivity
  have hk0 : 0 ≤ k := b.normInf_nonneg.trans hbk
  have h30 : 0 < ρ₃ - ρ₂ := by linarith
  have hVo : IsOpen V := HC.isOpen_unif hφ
  have hχi : InjOn χ V := fun a ha b hb e => by rw [← c4 a ha, ← c4 b hb, e]
  obtain ⟨S, bS, s1, s2, s3, s4⟩ := shift (τ := v' - v)
    h23 (by rw [div_le_iff₀ h30] at hτ; nlinarith)
  set A := Af v ((a : ℂ) ^ 2) hac with hA
  obtain ⟨KA, hKA⟩ := af_geo v ((a : ℂ) ^ 2) hac
  -- the conjugacy in the coordinate of the disk
  set T : ℂ ≃ₜ ℂ := A.symm.trans (D.trans A) with hT
  have hTa : ∀ z, T (v + a ^ 2 * z) = v + a ^ 2 * D z := fun z => by
    change A (D (A.symm (A z))) = _
    rw [A.symm_apply_apply]; rfl
  have hTid : ∀ u : ℂ, u ∉ {u : ℂ | ‖u‖ < ‖v‖ + a ^ 2} → T u = u := fun u hu => by
    have h5 : u = v + a ^ 2 * ((u - v) / a ^ 2) := by rw [mul_div_cancel₀ _ hac]; ring
    have h6 : ρ₁ ≤ ‖(u - v) / (a : ℂ) ^ 2‖ := by
      rw [norm_div, hna, le_div_iff₀ ha2]
      have h7 : ‖v‖ + a ^ 2 ≤ ‖u‖ := not_lt.1 hu
      have h8 := norm_sub_norm_le u v
      nlinarith
    rw [h5, hTa, hid _ h6]
  set P : ℂ ≃ₜ ℂ := T.trans S with hP
  have hP2 : ∀ u : ℂ, ‖u‖ < ρ₂ → P u = T u + (v' - v) := fun u hu => by
    refine s3 _ ?_
    by_cases h5 : ‖u‖ < ‖v‖ + a ^ 2
    · exact ((perm hTid h5 : ‖T u‖ < ‖v‖ + a ^ 2).trans h2).le
    · exact (congrArg norm (hTid u h5)).trans_le hu.le
  have hPS : ∀ u : ℂ, ‖v‖ + a ^ 2 < ‖u‖ → P u = S u := fun u hu => by
    change S (T u) = S u; rw [hTid u (not_lt.2 hu.le)]
  have hP3 : ∀ u : ℂ, u ∉ ball (0 : ℂ) ρ₃ → P u = u := fun u hu => by
    rw [mem_ball_zero_iff, not_lt] at hu
    rw [hPS u (by linarith), s4 u hu]
  have hTg : ∃ K, IsQCGeometric T K := ⟨_, (hKA.comp (geometric hD)).comp (symm_geometric hKA)⟩
  obtain ⟨KT, hKT⟩ := hTg
  have hPg : IsQCGeometric P (bS.K * KT) := (geometric s1).comp hKT
  have hBT : ∀ᵐ u, Bel T k u := by
    filter_upwards [ae_symm hKA (bel_of hD hbk), ae_symm hKA (ae_det (geometric hD)), ae_det hKT]
        with u a1 a2 a3
    have e1 : HasDerivAt A.symm (1 / (a : ℂ) ^ 2) u := by
      have : HasDerivAt (fun z : ℂ => (z - v) / (a : ℂ) ^ 2) (1 / (a : ℂ) ^ 2) u :=
          ((hasDerivAt_id u).sub_const v).div_const _
      exact this.congr_of_eventuallyEq (.of_forall fun z => af_symm z)
    have e2 : HasDerivAt A.symm (1 / (a : ℂ) ^ 2) (T u) := by
      have : HasDerivAt (fun z : ℂ => (z - v) / (a : ℂ) ^ 2) (1 / (a : ℂ) ^ 2) (T u) :=
          ((hasDerivAt_id _).sub_const v).div_const _
      exact this.congr_of_eventuallyEq (.of_forall fun z => af_symm z)
    exact bel_conj e1 e2 (one_div_ne_zero hac) a3.1 a2.1 (.of_forall fun z => (A.symm_apply_apply
        (D (A.symm z))).symm) a1
  have hBP : ∀ᵐ u, Bel P k u := by
    filter_upwards [hBT, bel_of s1 (s2.trans hτ), ae_det hKT] with u a1 a2 a3
    rcases lt_or_ge ‖u‖ ρ₂ with h5 | h5
    · have h6 : (P : ℂ → ℂ) =ᶠ[𝓝 u] fun u => T u + (v' - v) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h5]
            with z hz using hP2 z hz
      refine bel_congr h6 ?_
      rw [Bel, dzbar, dz, fderiv_add_const]; exact a1
    · refine bel_congr (B := S) ?_ a2
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show ‖v‖ + a ^ 2 <
          ‖u‖ by linarith)] with z hz using hPS z hz
  -- the plane
  obtain ⟨r, Φ, r1, r2, ⟨KΦ, hKΦ⟩, r3⟩ := Ly.conf_ext hφ.diff hφ.inj (isCompact_closedBall (0 : ℂ)
      ρ₃) (closedBall_subset_ball h3)
  have r2' : ball (0 : ℂ) ρ₃ ⊆ ball 0 r := ball_subset_closedBall.trans r2
  have r1' : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball r1.le
  have mφ : ∀ t ∈ ball (0 : ℂ) 1, φ t ∈ V := fun t ht => by
    rw [← hφ.image]
    exact mem_image_of_mem φ ht
  have hPr : ∀ u ∈ ball (0 : ℂ) r, P u ∈ ball (0 : ℂ) r := fun u hu => perm (S := ball (0 : ℂ) r)
      (fun z hz => hP3 z fun h => hz (r2' h)) hu
  set E : ℂ ≃ₜ ℂ := Φ.symm.trans (P.trans Φ) with hE
  have hEu : ∀ u, E (Φ u) = Φ (P u) := fun u => by change Φ (P (Φ.symm (Φ u))) = _; rw
      [Φ.symm_apply_apply]
  have hEφ : ∀ u ∈ ball (0 : ℂ) r, E (φ u) = φ (P u) := fun u hu => by rw [← r3 u hu, hEu,
      r3 _ (hPr u hu)]
  have hEid : ∀ z, z ∉ φ '' ball 0 ρ₃ → E z = z := fun z hz => by
    have h5 : Φ.symm z ∉ ball (0 : ℂ) ρ₃ := fun h => hz ⟨_, h, by rw [← r3 _ (r2' h),
        Φ.apply_symm_apply]⟩
    change Φ (P (Φ.symm z)) = z
    rw [hP3 _ h5, Φ.apply_symm_apply]
  have hEg : IsQCGeometric E (KΦ * (bS.K * KT) * KΦ) := (hKΦ.comp hPg).comp (symm_geometric hKΦ)
  have hχd : ∀ z ∈ V, HasDerivAt χ (deriv χ z) z ∧ deriv χ z ≠ 0 := fun z hz =>
    ⟨(c1.differentiableAt (hVo.mem_nhds hz)).hasDerivAt, Koebe.deriv_ne_zero_of_injOn hVo c1 hχi hz⟩
  have hBo : IsOpen (φ '' ball 0 r) := IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      isOpen_ball (hφ.diff.continuousOn.mono r1') (hφ.inj.mono r1') rfl
  have hsy : ∀ u ∈ ball (0 : ℂ) r, Φ.symm (φ u) = u := fun u hu => by rw [← r3 u hu,
      Φ.symm_apply_apply]
  have hBE : ∀ᵐ z, Bel E k z := by
    filter_upwards [ae_symm hKΦ hBP, ae_symm hKΦ (ae_det hPg), ae_det hEg] with z a1 a2 a3
    by_cases hz : z ∈ φ '' ball 0 r
    · obtain ⟨u, hu, rfl⟩ := hz
      rw [hsy u hu] at a1 a2
      have h5 := c3 u (r1' hu)
      have h6 : E (φ u) ∈ V := by rw [hEφ u hu]; exact mφ _ (r1' (hPr u hu))
      refine bel_conj (A := P) (g := χ) (G := χ) (hχd _ (mφ u (r1' hu))).1 (hχd _ h6).1 (hχd _
          h6).2 a3.1 (by rw [h5]; exact a2.1) ?_ (by rw [h5]; exact a1)
      filter_upwards [hBo.mem_nhds (mem_image_of_mem φ hu)] with y hy
      obtain ⟨u', hu', rfl⟩ := hy
      rw [hEφ u' hu', c3 _ (r1' hu'), c3 _ (r1' (hPr u' hu'))]
    · have h5 : IsClosed (Φ '' closedBall 0 ρ₃) := ((isCompact_closedBall _ _).image
        Φ.continuous).isClosed
      have h6 : z ∉ Φ '' closedBall 0 ρ₃ := fun ⟨u, hu, e⟩ => hz ⟨u, r2 hu, by rw [← r3 u (r2 hu),
          e]⟩
      refine bel_congr (B := fun u => u) ?_ (bel_id hk0 z)
      filter_upwards [h5.isOpen_compl.mem_nhds h6] with y hy
      exact hEid y fun ⟨u, hu, e⟩ => hy ⟨u, ball_subset_closedBall hu, by rw [r3 u (r2' hu), e]⟩
  have hEf : ∀ u : ℂ, ‖u‖ < ρ₂ → E (φ u) = φ (v' + a ^ 2 * D ((u - v) / a ^ 2)) := fun u hu => by
    have h5 : v + (a : ℂ) ^ 2 * ((u - v) / a ^ 2) = u := by rw [mul_div_cancel₀ _ hac,
        add_sub_cancel]
    have h6 := hTa ((u - v) / a ^ 2)
    rw [h5] at h6
    rw [hEφ _ (r2' (mem_ball_zero_iff.2 (by linarith))), hP2 _ hu, h6]
    congr 1; ring
  refine ⟨E, _, hEg, hBE, hEid, hEf, fun P hP => ?_⟩
  filter_upwards [ae_symm hKΦ (ae_symm hKA hP)] with z a1 hz
  obtain ⟨u, hu, rfl⟩ := hz
  rw [hsy u (r2' hu), af_symm] at a1
  rwa [c3 u (r1' (r2' hu))]

/-- **from the coordinate of the target to the plane** -/
theorem glueT {g g' φ χ q q' : ℂ → ℂ} {a R ρ ρ₁ ρ₂ ρ₃ k s : ℝ} {v v' c₀ : ℂ} {V : Set ℂ}
    (N : Nr g φ χ a R ρ v q) (N' : Nr g' φ χ a R ρ v' q') (ha : 0 < a) (hφ : Unif φ V c₀)
    (c1 : DifferentiableOn ℂ χ V) (c3 : ∀ w ∈ ball (0 : ℂ) 1, χ (φ w) = w)
    (c4 : ∀ z ∈ V, φ (χ z) = z) {D : ℂ ≃ₜ ℂ} {b : BeltramiCoeff} (hD : IsQCAnalytic D b)
    (hbk : b.normInf ≤ k) (hk1 : k < 1) (hid : ∀ z : ℂ, ρ₁ ≤ ‖z‖ → D z = z) (hρ₁ : ρ₁ < 1)
    (h2 : ‖v‖ + a ^ 2 < ρ₂) (h23 : ρ₂ < ρ₃) (h3 : ρ₃ < 1) (hτ : ‖v' - v‖ / (ρ₃ - ρ₂) ≤ k)
    (hs : 1 < s) (hsR : s < R)
    (hdy : ∀ w : ℂ, ‖w‖ < s → ∃ w' : ℂ, ‖w'‖ < s ∧ D (q w) = q' w' ∧ w' ^ 2 = D (w ^ 2))
    (hh : ∀ᵐ z, z ∈ Kp q → DifferentiableAt ℂ D z) :
    ∃ (E : ℂ ≃ₜ ℂ) (b' : BeltramiCoeff),
      IsQCAnalytic E b' ∧
        b'.normInf ≤ k ∧
          (∀ z, z ∉ φ '' ball 0 ρ₃ → E z = z) ∧
            (∀ w ∈ ball (0 : ℂ) 1,
                ∃ w' ∈ ball (0 : ℂ) R,
                  E (φ (v + a ^ 2 * q w)) = φ (v' + a ^ 2 * q' w') ∧
                    E (g (φ (v + a ^ 2 * q w))) = g' (φ (v' + a ^ 2 * q' w'))) ∧
              ∀ᵐ z, z ∈ V → (χ z - v) / a ^ 2 ∈ Kp q → DifferentiableAt ℂ E z :=
  by
  have hac : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 ha.ne')
  have hna : ‖(a : ℂ) ^ 2‖ = a ^ 2 := by rw [norm_pow, norm_real, Real.norm_of_nonneg ha.le]
  have ha2 : 0 < a ^ 2 := by positivity
  have hk0 : 0 ≤ k := b.normInf_nonneg.trans hbk
  have hVo : IsOpen V := HC.isOpen_unif hφ
  have hχd : ∀ z ∈ V, DifferentiableAt ℂ χ z := fun z hz =>
    c1.differentiableAt (hVo.mem_nhds hz)
  obtain ⟨E, K, hEg, hBE, hEid, hEf, hae⟩ :=
    glueE (v := v) (v' := v') ha hφ c1 c3 c4 hD hbk hk1 hid hρ₁ h2 h23 h3 hτ
  obtain ⟨b', hb', hbn⟩ := of_bel hEg hk0 hk1 hBE
  have hsm : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖v + (a : ℂ) ^ 2 * x‖ ≤ ‖v‖ + a ^ 2 := fun x hx =>
    by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hna]; nlinarith
  have hEx : ∀ x : ℂ, ‖x‖ ≤ 1 → E (φ (v + a ^ 2 * x)) = φ (v' + a ^ 2 * D x) := fun x hx =>
    by
    have h5 := hsm x hx
    rw [hEf _ (by linarith), add_sub_cancel_left, mul_div_cancel_left₀ _ hac]
  have h1R : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball N.pair.one_lt.le
  refine ⟨E, b', hb', hbn, hEid, fun w hw => ?_, ?_⟩
  · have hw1 := mem_ball_zero_iff.1 hw
    obtain ⟨w', d1, d2, d3⟩ := hdy w (by linarith)
    have hw' : w' ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (by linarith)
    refine ⟨w', hw', by rw [hEx _ ((N.pair.bd w (h1R hw)).trans N.pair.lt_one.le), d2], ?_⟩
    rw [N.dyn w (h1R hw), N'.dyn w' hw',
      hEx _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw1.le), d3]
  · filter_upwards [hae _ hh] with z a1 hz hx
    have hx1 : ‖(χ z - v) / (a : ℂ) ^ 2‖ ≤ 1 :=
      by
      obtain ⟨w, hw, e⟩ := N.pair.kp_sub hx
      rw [← e]; exact (N.pair.bd w (N.pair.dkR hw)).trans N.pair.lt_one.le
    have h5 : v + (a : ℂ) ^ 2 * ((χ z - v) / a ^ 2) = χ z := by
      rw [mul_div_cancel₀ _ hac, add_sub_cancel]
    have h6 : ‖χ z‖ < ρ₂ := by have := hsm _ hx1; rw [h5] at this; linarith
    replace a1 := a1 ⟨χ z, mem_ball_zero_iff.2 (by linarith), c4 z hz⟩
    have h8 : (E : ℂ → ℂ) =ᶠ[𝓝 z] fun z => φ (v' + a ^ 2 * D ((χ z - v) / a ^ 2)) :=
      by
      filter_upwards [hVo.mem_nhds hz,
        (hχd z hz).continuousAt.norm.eventually_lt continuousAt_const h6] with y hy hy'
      conv_lhs => rw [← c4 y hy]
      exact hEf _ hy'
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h8
    have h10 : DifferentiableAt ℂ (fun z => v' + (a : ℂ) ^ 2 * D ((χ z - v) / a ^ 2)) z :=
      by
      have i1 : DifferentiableAt ℂ (fun z => (χ z - v) / (a : ℂ) ^ 2) z :=
        ((hχd z hz).sub_const v).div_const _
      have i2 : DifferentiableAt ℂ (fun z => D ((χ z - v) / (a : ℂ) ^ 2)) z :=
        DifferentiableAt.comp z (g := D) (f := fun z => (χ z - v) / (a : ℂ) ^ 2) (a1 hx) i1
      exact (i2.const_mul _).const_add _
    refine
      DifferentiableAt.comp z (g := φ) (f := fun z =>
        v' + (a : ℂ) ^ 2 * D ((χ z - v) / a ^ 2))
        (hφ.diff.differentiableAt (isOpen_ball.mem_nhds ?_)) h10
    obtain ⟨w, hw, e⟩ := N.pair.kp_sub hx
    obtain ⟨w', d1, d2, -⟩ := hdy w (by have := N.pair.dk hw; linarith)
    rw [← e, d2]
    exact N'.q_mem (mem_ball_zero_iff.2 (by linarith))

end MLC.Dh
