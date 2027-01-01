/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdI
public import LeanPool.MandelbrotLocalConnectivity.Identity
public import LeanPool.MandelbrotLocalConnectivity.RdC

/-! # Uniform constants (package B11), II: close collars

* `lip_of_local`: a map that is `C`-Lipschitz at each point is `C`-Lipschitz;
* `hm_of`: if the collars of two pieces are close, there is a homeomorphism `Hm` of the plane,
  near the identity, that maps one family to the other;
* `close`: in a sequence of pieces with fixed `r, R`, many have collars that are pairwise as close
  as desired (Montel, Hurwitz). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real NNReal

noncomputable section
namespace MLC.Rd
open MLC.PBw MLC.Gehr

lemma lip_of_local {h : ℂ → ℂ} {C : ℝ} (hh : ∀ z, ∀ᶠ z' in 𝓝 z, ‖h z' - h z‖ ≤ C * ‖z' - z‖)
    (a b : ℂ) : ‖h b - h a‖ ≤ C * ‖b - a‖ :=
  by
  have hc : Continuous h :=
    continuous_iff_continuousAt.2 fun z =>
      by
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun z' => C * ‖z' - z‖) (𝓝 z) (𝓝 0) :=
        by
        have : Continuous fun z' : ℂ => C * ‖z' - z‖ := by fun_prop
        simpa using this.tendsto z
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hh z) h1
  let γ : ℝ → ℂ := fun t => a + t * (b - a)
  have hγ : Continuous γ := by fun_prop
  have key :=
    image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => ‖h (γ t) - h a‖) (a :=
      0) (b := 1) (B := fun t => C * ‖b - a‖ * t) (B' := fun _ => C * ‖b - a‖)
      ((hc.comp hγ).sub continuous_const).norm.continuousOn (by simp [γ]) (by fun_prop)
      (fun x _ => by
        simpa using ((hasDerivAt_id x).const_mul (C * ‖b - a‖)).hasDerivWithinAt)
      (fun x _ q hq => by
        have h1 := (hγ.tendsto x).eventually (hh (γ x))
        refine Eventually.frequently ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z h2 h3
        have h3 : x < z := h3
        have h4 : ‖γ z - γ x‖ = (z - x) * ‖b - a‖ := by
          rw [show γ z - γ x = ((z - x : ℝ) : ℂ) * (b - a) by simp only [γ]; push_cast; ring,
            norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
        have h5 := norm_sub_norm_le (h (γ z) - h a) (h (γ x) - h a)
        rw [sub_sub_sub_cancel_right] at h5
        rw [slope_def_field, div_lt_iff₀ (by linarith)]
        rw [h4] at h2
        nlinarith)
      (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa [γ] using key

variable {k : ℕ} {r R : ℝ} {O O' : Set ℂ} {φ ψ : Fin (k + 1) → ℂ → ℂ}

/-- close collars -/
structure Cl (ρ₂ c ε : ℝ) (φ ψ : Fin (k + 1) → ℂ → ℂ) : Prop where
  low : ∀ i w, 1 / ρ₂ ≤ ‖w‖ → ‖w‖ ≤ ρ₂ → c ≤ ‖deriv (φ i) w‖
  e0 : ∀ i w, 1 / ρ₂ ≤ ‖w‖ → ‖w‖ ≤ ρ₂ → ‖ψ i w - φ i w‖ ≤ ε
  e1 : ∀ i w, 1 / ρ₂ ≤ ‖w‖ → ‖w‖ ≤ ρ₂ → ‖deriv (ψ i) w - deriv (φ i) w‖ ≤ ε

/-- the cutoff: `1` for `1/ρ ≤ |w| ≤ ρ`, `0` for `|w| ≥ m` and `|w| ≤ 1/m` -/
def ch (ρ m : ℝ) (w : ℂ) : ℝ := ctf (m / ρ) (max ‖w‖ ‖w‖⁻¹ / ρ)

lemma ctf_mem (r₁ t : ℝ) : 0 ≤ ctf r₁ t ∧ ctf r₁ t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma ch_lip {ρ m ρ₂ : ℝ} (hρ : 1 < ρ) (hm : ρ < m) (h2 : 1 < ρ₂) {w w' : ℂ}
    (h : 1 / ρ₂ ≤ ‖w‖) (h' : 1 / ρ₂ ≤ ‖w'‖) :
    |ch ρ m w' - ch ρ m w| ≤ ρ₂ ^ 2 / (m - ρ) * ‖w' - w‖ :=
  by
  have r0 : 0 < ρ := by linarith
  have h20 : 0 < ρ₂ := by linarith
  have p : 0 < 1 / ρ₂ := by positivity
  have hw : 0 < ‖w‖ := p.trans_le h
  have hw' : 0 < ‖w'‖ := p.trans_le h'
  have i1 : ‖w‖⁻¹ ≤ ρ₂ := by rw [inv_le_comm₀ hw h20, ← one_div]; exact h
  have i2 : ‖w'‖⁻¹ ≤ ρ₂ := by rw [inv_le_comm₀ hw' h20, ← one_div]; exact h'
  have a1 := abs_norm_sub_norm_le w' w
  have a2 : |‖w'‖⁻¹ - ‖w‖⁻¹| ≤ ρ₂ ^ 2 * ‖w' - w‖ :=
    by
    rw [show ‖w'‖⁻¹ - ‖w‖⁻¹ = -(‖w'‖⁻¹ * ‖w‖⁻¹ * (‖w'‖ - ‖w‖)) by field_simp; ring, abs_neg,
      abs_mul, abs_of_pos (by positivity)]
    calc
      _ ≤ ρ₂ * ρ₂ * ‖w' - w‖ := by gcongr
      _ = _ := by ring
  have a3 : |max ‖w'‖ ‖w'‖⁻¹ - max ‖w‖ ‖w‖⁻¹| ≤ ρ₂ ^ 2 * ‖w' - w‖ :=
    by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (a1.trans ?_) a2)
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h2.le)
  have hmr : 1 < m / ρ := by rwa [lt_div_iff₀ r0, one_mul]
  refine (ctf_lip hmr _ _).trans ?_
  have e : m / ρ - 1 = (m - ρ) / ρ := by field_simp
  rw [← sub_div, abs_div, abs_of_pos r0, e, div_div_div_cancel_right₀ r0.ne',
    div_mul_eq_mul_div]
  have : 0 < m - ρ := by linarith
  gcongr

lemma ch_one {ρ m : ℝ} (hρ : 1 < ρ) (hm : ρ < m) {w : ℂ} (h : 1 / ρ ≤ ‖w‖) (h' : ‖w‖ ≤ ρ) :
    ch ρ m w = 1 := by
  have r0 : 0 < ρ := by linarith
  have hw : 0 < ‖w‖ := (by positivity : 0 < 1 / ρ).trans_le h
  refine ctf_low (by rwa [lt_div_iff₀ r0, one_mul]) ?_
  rw [div_le_one r0]
  exact max_le h' (by rw [inv_le_comm₀ hw r0, ← one_div]; exact h)

lemma ch_zero {ρ m : ℝ} (hρ : 1 < ρ) (hm : ρ < m) {w : ℂ} (h0 : w ≠ 0)
    (h : ¬(1 / m ≤ ‖w‖ ∧ ‖w‖ ≤ m)) : ch ρ m w = 0 :=
  by
  have r0 : 0 < ρ := by linarith
  have m0 : 0 < m := by linarith
  refine ctf_high (by rwa [lt_div_iff₀ r0, one_mul]) ?_
  refine div_le_div_of_nonneg_right ?_ r0.le
  by_contra h1
  rw [not_le, max_lt_iff] at h1
  exact h ⟨by rw [one_div, inv_le_comm₀ m0 (norm_pos_iff.2 h0)]; exact h1.2.le, h1.1.le⟩

theorem hm_of {ρ ρ₂ c : ℝ} (hρ : 1 < ρ) (hρ2 : ρ < ρ₂) (h2r : ρ₂ < r) (hc : 0 < c) :
    ∃ ε₀ > 0,
      ∀ (R : ℝ) (O O' : Set ℂ) (φ ψ : Fin (k + 1) → ℂ → ℂ),
        Pie r R O φ → Pie r R O' ψ → Cl ρ₂ c ε₀ φ ψ → ∃ D, Hm ρ φ ψ D :=
  by
  classical
  obtain ⟨m, hm1, hm2⟩ := exists_between hρ2
  set L : ℝ := ρ₂ ^ 2 / (m - ρ) with hL
  have hL0 : 0 ≤ L := div_nonneg (sq_nonneg _) (by linarith)
  have r20 : 0 < ρ₂ := by linarith
  have m0 : 0 < m := by linarith
  have ir : 1 / r < 1 / ρ₂ := one_div_lt_one_div_of_lt r20 h2r
  have im : 1 / ρ₂ < 1 / m := one_div_lt_one_div_of_lt m0 hm2
  have irm : 1 / m < 1 / ρ := one_div_lt_one_div_of_lt (by linarith) hm1
  have ip : 0 < 1 / ρ₂ := by positivity
  refine ⟨c / (4 * (L + 2)), by positivity, fun R O O' φ ψ h h' hC => ?_⟩
  set ε : ℝ := c / (4 * (L + 2)) with hε
  have ε0 : 0 < ε := by positivity
  have hCr : Cr ρ₂ ⊆ Cr r := fun w hw => ⟨ir.trans hw.1, hw.2.trans h2r⟩
  let G : Fin (k + 1) → ℂ → ℂ := fun i w => (ch ρ m w : ℂ) * (ψ i w - φ i w)
  let H : ℂ → ℂ := fun z =>
    if hx : ∃ q : Fin (k + 1) × ℂ, q.2 ∈ Cr ρ₂ ∧ φ q.1 q.2 = z then
      G hx.choose.1 hx.choose.2
    else 0
  have H1 : ∀ i, ∀ w ∈ Cr ρ₂, H (φ i w) = G i w := fun i w hw =>
    by
    have hx : ∃ q : Fin (k + 1) × ℂ, q.2 ∈ Cr ρ₂ ∧ φ q.1 q.2 = φ i w := ⟨(i, w), hw, rfl⟩
    obtain ⟨e1, e2⟩ := hx.choose_spec
    obtain ⟨e3, e4⟩ := h.eq (hCr e1) (hCr hw) e2
    simp only [H, hx, dite_true]
    rw [e3, e4]
  have H2 : ∀ z, (∀ i, z ∉ φ i '' {w | 1 / m ≤ ‖w‖ ∧ ‖w‖ ≤ m}) → H z = 0 := fun z hz =>
    by
    by_cases hx : ∃ q : Fin (k + 1) × ℂ, q.2 ∈ Cr ρ₂ ∧ φ q.1 q.2 = z
    · obtain ⟨⟨i, w⟩, hw, rfl⟩ := hx
      rw [H1 i w hw]
      simp only [G]
      rw [ch_zero hρ hm1 (norm_pos_iff.1 (ip.trans hw.1)) fun h1 => hz i ⟨w, h1, rfl⟩,
        ofReal_zero, zero_mul]
    · simp only [H, hx, dite_false]
  have loc : ∀ z, ∀ᶠ z' in 𝓝 z, ‖H z' - H z‖ ≤ 1 / 2 * ‖z' - z‖ := fun z =>
    by
    by_cases hz : ∀ i, z ∉ φ i '' {w | 1 / m ≤ ‖w‖ ∧ ‖w‖ ≤ m}
    · have hcl : IsClosed (⋃ i, φ i '' {w | 1 / m ≤ ‖w‖ ∧ ‖w‖ ≤ m}) :=
        isClosed_iUnion_of_finite fun i =>
          ((shell_cpt (1 / m) m).image_of_continuousOn
              ((h.holo i).continuousOn.mono fun w hw =>
                ⟨by linarith [hw.1], by linarith [hw.2]⟩)).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds
          (show z ∈ (⋃ i, φ i '' {w | 1 / m ≤ ‖w‖ ∧ ‖w‖ ≤ m})ᶜ from fun h1 => by
            obtain ⟨i, hi⟩ := mem_iUnion.1 h1; exact hz i hi)] with
        z' hz'
      rw [H2 z hz, H2 z' fun i hi => hz' (mem_iUnion.2 ⟨i, hi⟩), sub_zero, norm_zero];
      positivity
    · push Not at hz
      obtain ⟨i, w, hw, rfl⟩ := hz
      have hwC : w ∈ Cr ρ₂ := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have dφ := ((h.holo i).differentiableAt ((cr_open r).mem_nhds (hCr hwC))).hasDerivAt
      have dψ := ((h'.holo i).differentiableAt ((cr_open r).mem_nhds (hCr hwC))).hasDerivAt
      have c1 := hC.low i w hwC.1.le hwC.2.le
      have c2 := hC.e1 i w hwC.1.le hwC.2.le
      have e1 :
        ∀ᶠ w' in 𝓝 w, ‖φ i w' - φ i w - (w' - w) • deriv (φ i) w‖ ≤ c / 2 * ‖w' - w‖ :=
        (hasDerivAt_iff_isLittleO.1 dφ).bound (by positivity)
      have e2 :
        ∀ᶠ w' in 𝓝 w,
          ‖(ψ i w' - φ i w') - (ψ i w - φ i w) -
                (w' - w) • (deriv (ψ i) w - deriv (φ i) w)‖ ≤
            ε * ‖w' - w‖ :=
        (hasDerivAt_iff_isLittleO.1 (dψ.sub dφ)).bound ε0
      have e3 : ∀ᶠ w' in 𝓝 w, ‖H (φ i w') - H (φ i w)‖ ≤ 1 / 2 * ‖φ i w' - φ i w‖ :=
        by
        filter_upwards [e1, e2, (cr_open ρ₂).mem_nhds hwC] with w' b1 b2 b3
        have b4 : c / 2 * ‖w' - w‖ ≤ ‖φ i w' - φ i w‖ :=
          by
          have :=
            norm_sub_norm_le ((w' - w) • deriv (φ i) w)
              ((w' - w) • deriv (φ i) w - (φ i w' - φ i w))
          rw [sub_sub_cancel, norm_smul, norm_sub_rev ((w' - w) • deriv (φ i) w)] at this
          nlinarith [norm_nonneg (w' - w)]
        have b5 : ‖(ψ i w' - φ i w') - (ψ i w - φ i w)‖ ≤ 2 * ε * ‖w' - w‖ :=
          by
          have :=
            norm_le_norm_add_norm_sub' ((ψ i w' - φ i w') - (ψ i w - φ i w))
              ((w' - w) • (deriv (ψ i) w - deriv (φ i) w))
          rw [norm_smul] at this
          nlinarith [norm_nonneg (w' - w)]
        rw [H1 i w' b3, H1 i w hwC]
        have b6 :
          G i w' - G i w =
            ((ch ρ m w' - ch ρ m w : ℝ) : ℂ) * (ψ i w' - φ i w') +
              (ch ρ m w : ℂ) * ((ψ i w' - φ i w') - (ψ i w - φ i w)) :=
          by simp only [G]; push_cast; ring
        have b7 := ch_lip hρ hm1 (by linarith : 1 < ρ₂) hwC.1.le b3.1.le
        have b8 : 0 ≤ ch ρ m w ∧ ch ρ m w ≤ 1 := ctf_mem (m / ρ) (max ‖w‖ ‖w‖⁻¹ / ρ)
        have b9 : ‖G i w' - G i w‖ ≤ L * ‖w' - w‖ * ε + 1 * (2 * ε * ‖w' - w‖) :=
          by
          rw [b6]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_real, Real.norm_eq_abs]
            exact mul_le_mul b7 (hC.e0 i w' b3.1.le b3.2.le) (norm_nonneg _) (by positivity)
          · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg b8.1]
            exact mul_le_mul b8.2 b5 (norm_nonneg _) zero_le_one
        have b10 : (L + 2) * ε = c / 4 := by rw [hε]; field_simp
        calc
          _ ≤ (L + 2) * ε * ‖w' - w‖ := by linarith
          _ = 1 / 2 * (c / 2 * ‖w' - w‖) := by rw [b10]; ring
          _ ≤ _ := by gcongr
      have hd : deriv (φ i) w ≠ 0 := norm_pos_iff.1 (hc.trans_le c1)
      have hs := ((h.holo i).analyticAt ((cr_open r).mem_nhds (hCr hwC))).hasStrictDerivAt
      rw [← hs.map_nhds_eq hd, eventually_map]
      exact e3
  have hA :
    ApproximatesLinearOn (fun z => z + H z)
      ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) univ (1 / 2 : ℝ≥0) :=
    fun x _ y _ => by
    have := lip_of_local loc y x
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    rw [show x + H x - (y + H y) - (x - y) = H x - H y by ring]
    simpa using this
  have hn : ‖((ContinuousLinearEquiv.refl ℂ ℂ).symm : ℂ →L[ℂ] ℂ)‖₊ = 1 :=
    by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
    exact NNReal.eq (by simp)
  let D : ℂ ≃ₜ ℂ :=
    hA.toHomeomorph _ (Or.inr (by rw [hn, inv_one]; exact NNReal.half_lt_self one_ne_zero))
  have hD : ∀ z, D z = z + H z := fun z => rfl
  have hl : ∀ a b, ‖H a - H b‖ ≤ 1 / 2 * ‖a - b‖ := fun a b => lip_of_local loc b a
  refine ⟨D, fun i w h1 h3 => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [hD, H1 i w ⟨by linarith, by linarith⟩]
    simp only [G]
    rw [ch_one hρ hm1 h1 h3, ofReal_one, one_mul]; ring
  · rw [hD, hD, dist_eq_norm, dist_eq_norm,
      show a + H a - (b + H b) = (a - b) + (H a - H b) by ring]
    have := norm_add_le (a - b) (H a - H b); have := hl a b; have := norm_nonneg (a - b);
    linarith
  · rw [hD, hD, dist_eq_norm, dist_eq_norm,
      show a + H a - (b + H b) = (a - b) + (H a - H b) by ring]
    have h1 := norm_sub_norm_le (a - b) (-(H a - H b))
    rw [sub_neg_eq_add, norm_neg] at h1
    have := hl a b; linarith

/-- **many pieces have close collars** -/
theorem close (hr : 1 < r) {O : ℕ → Set ℂ} {φ : ℕ → Fin (k + 1) → ℂ → ℂ}
    (hP : ∀ j, Pie r R (O j) (φ j)) (𝒰 : Ultrafilter ℕ) {ρ₂ : ℝ} (h2 : 1 < ρ₂)
    (h2r : ρ₂ < r) : ∃ c > 0, ∀ ε > 0, ∃ E ∈ 𝒰, ∀ j ∈ E, ∀ l ∈ E, Cl ρ₂ c ε (φ j) (φ l) :=
  by
  have r0 : 0 < r := by linarith
  have r20 : 0 < ρ₂ := by linarith
  have ir : 1 / r < 1 / ρ₂ := one_div_lt_one_div_of_lt r20 h2r
  have ir1 : 1 / r < 1 := by rw [div_lt_one r0]; exact hr
  have ho := cr_open r
  have hcon : IsPreconnected (Cr r) :=
    (ring_connected (one_div_pos.2 r0) (ir1.trans hr)).isPreconnected
  have hR : 0 < R := by
    obtain ⟨x, hx⟩ := (hP 0).opn.2.1.nonempty
    exact (norm_nonneg x).trans_lt (mem_ball_zero_iff.1 ((hP 0).opn.2.2 hx))
  have hK : {w : ℂ | 1 / ρ₂ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ₂} ⊆ Cr r := fun w hw =>
    ⟨ir.trans_le hw.1, hw.2.trans_lt h2r⟩
  have hKc := shell_cpt (1 / ρ₂) ρ₂
  have hKn : {w : ℂ | 1 / ρ₂ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ₂}.Nonempty :=
    ⟨1, by rw [mem_ofPred_eq, norm_one, div_le_one r20]; exact ⟨h2.le, h2.le⟩⟩
  have key :
    ∀ i : Fin (k + 1),
      ∃ c > 0,
        ∀ ε > 0,
          ∃ E ∈ 𝒰,
            ∀ j ∈ E,
              ∀ l ∈ E,
                ∀ w,
                  1 / ρ₂ ≤ ‖w‖ →
                    ‖w‖ ≤ ρ₂ →
                      c ≤ ‖deriv (φ j i) w‖ ∧
                        ‖φ l i w - φ j i w‖ ≤ ε ∧ ‖deriv (φ l i) w - deriv (φ j i) w‖ ≤ ε :=
    fun i =>
    by
    obtain ⟨g, g1, g2⟩ :=
      Ident.montel (𝒰 := 𝒰) ho (F := fun j => φ j i) fun x hx =>
        by
        obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.1 ho x hx
        exact
          ⟨s, hs, R,
            Eventually.of_forall fun j =>
              ⟨((hP j).holo i).mono hb, fun w hw =>
                (mem_ball_zero_iff.1 ((hP j).opn.2.2 ((hP j).mem (hb hw)))).le⟩⟩
    have g3 := g2.deriv (Eventually.of_forall fun j => (hP j).holo i) ho
    have g4 : ∀ x ∈ Cr r, deriv g x ≠ 0 :=
      by
      refine
        (Ident.hurwitz ho hcon g3 (g1.deriv ho) fun x hx => ?_).resolve_right fun h0 => ?_
      · obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.1 ho x hx
        exact
          ⟨s, hs,
            Eventually.of_forall fun j =>
              ⟨(((hP j).holo i).deriv ho).mono hb, fun w hw =>
                Koebe.deriv_ne_zero_of_injOn ho ((hP j).holo i) ((hP j).inj i) (hb hw)⟩⟩
      · -- a constant limit: the curves are not small
        have hs1 : sphere (0 : ℂ) 1 ⊆ Cr r := fun w hw => by
          rw [mem_sphere_zero_iff_norm] at hw;
          exact ⟨by rw [hw]; exact ir1, by rw [hw]; exact hr⟩
        have hcst : ∀ x ∈ Cr r, ∀ y ∈ Cr r, g x = g y := fun x hx y hy =>
          ho.is_const_of_deriv_eq_zero hcon g1 (fun z hz => h0 z hz) hx hy
        have hu :=
          (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).1 g2 _ hs1
            (isCompact_sphere 0 1)
        rw [Metric.tendstoUniformlyOn_iff] at hu
        obtain ⟨j, hj⟩ := (hu (1 / (4 * R)) (by positivity)).exists
        have h1 : diam (φ j i '' sphere 0 1) ≤ 1 / (2 * R) :=
          by
          refine diam_le_of_forall_dist_le (by positivity) ?_
          rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
          have a1 := hj w hw
          have a2 := hj w' hw'
          rw [hcst w' (hs1 hw') w (hs1 hw)] at a2
          have a3 := dist_triangle_left (φ j i w) (φ j i w') (g w)
          have : 1 / (4 * R) + 1 / (4 * R) = 1 / (2 * R) := by field_simp; norm_num
          linarith
        have h2 := (hP j).big i
        have : 1 / (2 * R) < 1 / R := one_div_lt_one_div_of_lt hR (by linarith)
        linarith
    obtain ⟨w₀, w1, w2⟩ :=
      hKc.exists_isMinOn hKn (((g1.deriv ho).continuousOn.mono hK).norm)
    have c0 : 0 < ‖deriv g w₀‖ := norm_pos_iff.2 (g4 _ (hK w1))
    have u0 := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).1 g2 _ hK hKc
    have u1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).1 g3 _ hK hKc
    rw [Metric.tendstoUniformlyOn_iff] at u0 u1
    refine
      ⟨‖deriv g w₀‖ / 2, by positivity, fun ε hε =>
        ⟨_,
          ((u0 (ε / 2) (by positivity)).and
            ((u1 (ε / 2) (by positivity)).and (u1 (‖deriv g w₀‖ / 2) (by positivity)))),
          ?_⟩⟩
    rintro j ⟨j1, j2, j3⟩ l ⟨l1, l2, -⟩ w a1 a2
    refine ⟨?_, ?_, ?_⟩
    · have b1 := j3 w ⟨a1, a2⟩
      have b2 : ‖deriv g w₀‖ ≤ ‖deriv g w‖ :=
        w2 (⟨a1, a2⟩ : w ∈ {w : ℂ | 1 / ρ₂ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ₂})
      rw [dist_eq_norm, Function.comp_apply] at b1
      have := norm_sub_norm_le (deriv g w) (deriv (φ j i) w)
      linarith
    · have b1 := j1 w ⟨a1, a2⟩; have b2 := l1 w ⟨a1, a2⟩
      have := dist_triangle_left (φ l i w) (φ j i w) (g w)
      rw [← dist_eq_norm]; linarith
    · have b1 := j2 w ⟨a1, a2⟩; have b2 := l2 w ⟨a1, a2⟩
      rw [Function.comp_apply] at b1 b2
      have := dist_triangle_left (deriv (φ l i) w) (deriv (φ j i) w) (deriv g w)
      rw [← dist_eq_norm]; linarith
  choose c c0 hc using key
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min c
  refine ⟨c i₀, c0 i₀, fun ε hε => ?_⟩
  choose E hE hE' using fun i => hc i ε hε
  refine ⟨⋂ i, E i, (iInter_mem (f := (𝒰 : Filter ℕ))).2 hE, fun j hj l hl => ?_⟩
  have := fun i => hE' i j (mem_iInter.1 hj i) l (mem_iInter.1 hl i)
  exact
    ⟨fun i w h1 h3 => (hi₀ i).trans (this i w h1 h3).1, fun i w h1 h3 =>
      (this i w h1 h3).2.1, fun i w h1 h3 => (this i w h1 h3).2.2⟩

end MLC.Rd
