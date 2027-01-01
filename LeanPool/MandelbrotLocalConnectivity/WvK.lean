/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlC
public import LeanPool.MandelbrotLocalConnectivity.LcA
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-!
# A series law without disjoint supports

`notes-review/WaveBd-blueprint.md`, A3 (`DL-waves.md`, Lemma 4). `q` embeds the rectangle `(0, K)
× (0, 1)`. Each curve of `𝒢` has a part of length at least 1 in the rectangle, and, earlier, a
part in `Γ`; between the two it leaves
the rectangle. If `𝒢` has almost the width `K`, then `Γ` is wide: **`series`: `K / (100 δ) ≤ pw
Γ`**. The curves of `Γ` can enter the rectangle.

*Proof.* `m = |dφ|`, `φ = q⁻¹`, and `σ` is admissible for `Γ`. The metric `m + η σ`, with `σ` left
out at the points of the rectangle at distance `≥ η` from its boundary, gives the curves of `𝒢` a
length `≥ 1 + η` (`exit_rect`).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory Function
open scoped ENNReal

namespace MLC.Wv
open MLC.Funnel MLC.CanonProof MLC.Pw MLC.Lc MLC.Surf MLC.Sd

/-- the part of the rectangle at distance `≥ η` from the boundary -/
def Rin (K η : ℝ) : Set ℂ := Icc η (K - η) ×ℂ Icc η (1 - η)

/-- the metric `|dφ|`, `φ = q⁻¹` -/
noncomputable def mq (q : ℂ → ℂ) (K : ℝ) : ℂ → ℝ≥0∞ :=
  (q '' Bx K).indicator fun w => ENNReal.ofReal ‖deriv q (invFunOn q (Bx K) w)‖⁻¹

section
variable {K : ℝ} {q : ℂ → ℂ} (hd : DifferentiableOn ℂ q (Bx K)) (hi : InjOn q (Bx K))
include hd hi

lemma inv_facts :
    IsOpen (q '' Bx K) ∧
      DifferentiableOn ℂ (invFunOn q (Bx K)) (q '' Bx K) ∧
        (∀ z ∈ Bx K, invFunOn q (Bx K) (q z) = z) ∧
          (∀ z ∈ Bx K, deriv q z ≠ 0) ∧
            ∀ w ∈ q '' Bx K,
              deriv (invFunOn q (Bx K)) w = (deriv q (invFunOn q (Bx K) w))⁻¹ :=
  by
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv isOpen_Bx hd hi
  have e1 : ∀ z ∈ Bx K, invFunOn q (Bx K) (q z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have e2 : DifferentiableOn ℂ (invFunOn q (Bx K)) (q '' Bx K) :=
    s2.congr fun w hw => by obtain ⟨z, hz, rfl⟩ := hw; rw [e1 z hz, s5 z hz]
  have e3 : ∀ z ∈ Bx K, deriv q z ≠ 0 := fun z hz =>
    Koebe.deriv_ne_zero_of_injOn isOpen_Bx hd hi hz
  refine ⟨s1, e2, e1, e3, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 :=
    (e2.differentiableAt (s1.mem_nhds (mem_image_of_mem q hz))).hasDerivAt.comp z
      (hd.differentiableAt (isOpen_Bx.mem_nhds hz)).hasDerivAt
  have h2 : (invFunOn q (Bx K)) ∘ q =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_Bx.mem_nhds hz] with y hy using e1 y hy
  rw [e1 z hz]
  exact
    eq_inv_of_mul_eq_one_left ((h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_id z))

lemma mq_meas : Measurable (mq q K) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_facts hd hi
  have e :
    mq q K =
      (q '' Bx K).piecewise (fun w => ENNReal.ofReal ‖deriv (invFunOn q (Bx K)) w‖) 0 :=
    by
    ext w; by_cases hw : w ∈ q '' Bx K
    · rw [mq, indicator_of_mem hw, piecewise_eq_of_mem _ _ _ hw, h5 w hw, norm_inv]
    · rw [mq, indicator_of_notMem hw, piecewise_eq_of_notMem _ _ _ hw]; rfl
  rw [e]
  exact
    (ENNReal.continuous_ofReal.comp_continuousOn
          (h2.deriv h1).continuousOn.norm).measurable_piecewise
      continuousOn_const h1.measurableSet

/-- the area for `|dφ|` -/
lemma mq_area {E : Set ℂ} (hE : MeasurableSet E) (hEB : E ⊆ Bx K) :
    ∫⁻ w in q '' E, mq q K w ^ 2 ≤ volume E :=
  by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_facts hd hi
  obtain ⟨ρ, r1, r2, r3⟩ :=
    push_metric isOpen_Bx hd hE hEB (σ := fun _ => 1) measurable_const
  refine
    le_trans (lintegral_mono_ae ?_)
      ((setLIntegral_le_lintegral _ _).trans (r2.trans (by simp)))
  have hm : MeasurableSet (q '' E) :=
    hE.image_of_continuousOn_injOn (hd.continuousOn.mono hEB) (hi.mono hEB)
  filter_upwards [ae_restrict_mem hm] with w hw
  obtain ⟨z, hz, rfl⟩ := hw
  have h6 := r3 z hz (h4 z (hEB hz))
  rw [mq, indicator_of_mem (mem_image_of_mem q (hEB hz)), h3 z (hEB hz)]
  gcongr
  have hp : 0 < ‖deriv q z‖ := norm_pos_iff.2 (h4 z (hEB hz))
  rw [ENNReal.ofReal_inv_of_pos hp]
  exact
    ENNReal.inv_le_iff_le_mul (fun _ => (ENNReal.ofReal_pos.2 hp).ne')
        (fun h => absurd h ENNReal.ofReal_ne_top) |>.2
      (by rw [mul_comm]; exact h6)

/-- a part of a curve in the rectangle is at least as long as the way in the rectangle -/
lemma mq_len (c : Cv) {r τ : ℝ} (hr : r ∈ Ioo c.a c.b) (hτ : τ ∈ Ioo c.a c.b) (hrτ : r < τ)
    (hD : ∀ x ∈ Icc r τ, c.γ x ∈ q '' Bx K) {κ : ℂ} (hκ : ‖κ‖ = 1) :
    ENNReal.ofReal
        ((κ * invFunOn q (Bx K) (c.γ τ)).im - (κ * invFunOn q (Bx K) (c.γ r)).im) ≤
      ∫⁻ x in Ioo r τ, mq q K (c.γ x) * ENNReal.ofReal ‖c.γ' x‖ :=
  by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_facts hd hi
  have hsub : Icc r τ ⊆ Ioo c.a c.b := fun x hx => ⟨hr.1.trans_le hx.1, hx.2.trans_lt hτ.2⟩
  have hF : DifferentiableOn ℂ (fun w => κ * invFunOn q (Bx K) w) (q '' Bx K) :=
    h2.const_mul κ
  have hcF : ContinuousOn (fun x => (κ * invFunOn q (Bx K) (c.γ x)).im) (Icc r τ) :=
    continuous_im.comp_continuousOn (hF.continuousOn.comp (c.cont.mono hsub) hD)
  have h6 :=
    (cut c hrτ hr hτ).im_le_len h1 hF (fun x hx => hD x (Ioo_subset_Icc_self hx))
      (((hcF r ⟨le_rfl, hrτ.le⟩).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE hrτ)).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self))
      (((hcF τ ⟨hrτ.le, le_rfl⟩).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLE hrτ)).tendsto.mono_left
        (nhdsWithin_mono _ Iio_subset_Iic_self))
  refine h6.trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_))
  have hx' := hD x (Ioo_subset_Icc_self hx)
  change ENNReal.ofReal ‖deriv (fun w => κ * invFunOn q (Bx K) w) (c.γ x)‖ * _ = _
  rw [deriv_const_mul _ (h2.differentiableAt (h1.mem_nhds hx')), norm_mul, hκ, one_mul,
    h5 _ hx', norm_inv, mq, indicator_of_mem hx']
  rfl

/--
**A curve from a point deep in the rectangle to a point outside has length at least `η`.**
-/
theorem exit_rect (c : Cv) {η r s : ℝ} (hr : r ∈ Ioo c.a c.b) (hs : s ∈ Ioo c.a c.b)
    (hrs : r < s) (hin : c.γ r ∈ q '' (Rin K η ∩ Bx K)) (hout : c.γ s ∉ q '' Bx K) :
    ENNReal.ofReal η ≤ ∫⁻ x in Ioo c.a s, mq q K (c.γ x) * ENNReal.ofReal ‖c.γ' x‖ :=
  by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_facts hd hi
  obtain ⟨z, ⟨hzR, hzB⟩, hz⟩ := hin
  have hsub : Icc r s ⊆ Ioo c.a c.b := fun x hx =>
    ⟨hr.1.trans_le hx.1, hx.2.trans_lt hs.2⟩
      -- the first time outside
  obtain ⟨e, ⟨he, he1⟩, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset
          ((c.cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc h1.isClosed_compl)
          inter_subset_left).exists_isLeast
      ⟨s, ⟨hrs.le, le_rfl⟩, hout⟩
  have hre : r < e :=
    he.1.lt_of_ne fun h => he1 (by rw [← h, ← hz]; exact mem_image_of_mem q hzB)
  have hD : ∀ x ∈ Ico r e, c.γ x ∈ q '' Bx K := fun x hx => by
    by_contra hcon
    exact absurd (hmin ⟨⟨hx.1, hx.2.le.trans he.2⟩, hcon⟩) (not_le.2 hx.2)
  have key :
    ∀ ε > 0,
      ENNReal.ofReal (η - ε) ≤
        ∫⁻ x in Ioo c.a s, mq q K (c.γ x) * ENNReal.ofReal ‖c.γ' x‖ :=
    fun ε hε =>
    by
    obtain ⟨τ, hτ, hτ1⟩ : ∃ τ ∈ Ioo r e, invFunOn q (Bx K) (c.γ τ) ∉ Rin K ε :=
      by
      by_contra! hcon
      have hR : IsCompact (Rin K ε) := isCompact_Icc.reProdIm isCompact_Icc
      have hRB : Rin K ε ⊆ Bx K := fun w hw =>
        ⟨⟨hε.trans_le hw.1.1, by linarith [hw.1.2]⟩, hε.trans_le hw.2.1, by
          linarith [hw.2.2]⟩
      have hcl : IsClosed (q '' Rin K ε) :=
        (hR.image_of_continuousOn (hd.continuousOn.mono hRB)).isClosed
      have ht : Tendsto c.γ (𝓝[<] e) (𝓝 (c.γ e)) :=
        (c.cont.continuousAt (Ioo_mem_nhds (hsub he).1 (hsub he).2)).tendsto.mono_left
          nhdsWithin_le_nhds
      refine he1 (image_mono hRB (hcl.mem_of_tendsto ht ?_))
      filter_upwards [Ioo_mem_nhdsLT hre] with x hx
      obtain ⟨w, hw, e1⟩ := hD x ⟨hx.1.le, hx.2⟩
      refine ⟨w, ?_, e1⟩
      have := hcon x hx; rwa [← e1, h3 w hw] at this
    have hτs : τ ∈ Icc r s := ⟨hτ.1.le, hτ.2.le.trans he.2⟩
    have hlen := fun κ hκ =>
      mq_len hd hi c hr (hsub hτs) hτ.1 (fun x hx => hD x ⟨hx.1, hx.2.trans_lt hτ.2⟩) (κ :=
        κ) hκ
    have hmono :
      ∫⁻ x in Ioo r τ, mq q K (c.γ x) * ENNReal.ofReal ‖c.γ' x‖ ≤
        ∫⁻ x in Ioo c.a s, mq q K (c.γ x) * ENNReal.ofReal ‖c.γ' x‖ :=
      lintegral_mono_set (Ioo_subset_Ioo hr.1.le hτs.2)
    have e0 : invFunOn q (Bx K) (c.γ r) = z := by rw [← hz, h3 z hzB]
    rw [e0] at hlen
    set w := invFunOn q (Bx K) (c.γ τ)
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hzR
    have hcase : w.re < ε ∨ K - ε < w.re ∨ w.im < ε ∨ 1 - ε < w.im := by
      by_contra! h; exact hτ1 ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩
    refine le_trans ?_ hmono
    rcases hcase with h | h | h | h
    · exact (ENNReal.ofReal_le_ofReal (by simp; linarith)).trans (hlen (-I) (by simp))
    · exact (ENNReal.ofReal_le_ofReal (by simp; linarith)).trans (hlen I (by simp))
    · exact (ENNReal.ofReal_le_ofReal (by simp; linarith)).trans (hlen (-1) (by simp))
    · exact (ENNReal.ofReal_le_ofReal (by simp; linarith)).trans (hlen 1 (by simp))
  refine
    le_of_tendsto (f := fun ε : ℝ => ENNReal.ofReal (η - ε)) (x := 𝓝[>] 0) ?_
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  have h7 : Continuous fun ε : ℝ => ENNReal.ofReal (η - ε) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  simpa using (h7.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
end

/-! ## The estimate -/

lemma sq_split {m σ : ℝ≥0∞} {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    (m + ENNReal.ofReal η * σ) ^ 2 ≤
      m ^ 2 + ENNReal.ofReal (η * t) * m ^ 2 + ENNReal.ofReal (η / t + η ^ 2) * σ ^ 2 :=
  by
  have h1 : 0 < η / t + η ^ 2 := by positivity
  rcases eq_or_ne m ⊤ with rfl | hm
  · simp
  rcases eq_or_ne σ ⊤ with rfl | hσ
  · rw [ENNReal.top_pow two_ne_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 h1).ne',
      add_top];
    exact le_top
  lift m to NNReal using hm
  lift σ to NNReal using hσ
  rw [← ENNReal.ofReal_coe_nnreal (p := m), ← ENNReal.ofReal_coe_nnreal (p := σ)]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = m := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = σ := ⟨_, rfl⟩
  have a1 : 0 ≤ x := hx ▸ m.val_nonneg
  have a2 : 0 ≤ z := hz ▸ σ.val_nonneg
  rw [← hx, ← hz]
  rw [← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_add a1 (by positivity), ←
    ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow a1, ← ENNReal.ofReal_pow a2, ←
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h1.le, ←
    ENNReal.ofReal_add (by positivity) (by positivity), ←
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 0 ≤ η * (t * x - z) ^ 2 / t := by positivity
  have h3 : η * (t * x - z) ^ 2 / t = η * t * x ^ 2 - 2 * η * x * z + η / t * z ^ 2 := by
    field_simp; ring
  rw [h3] at h2
  nlinarith

/-- the arithmetic at the end -/
lemma ser_real {K δ A : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hA : 0 ≤ A)
    (H :
      ∀ η t : ℝ,
        0 < η →
          η ≤ 1 / 2 →
            0 < t →
              (1 - δ) * K * (1 + η) ^ 2 ≤ K + η * t * (4 * η * K) + (η / t + η ^ 2) * A) :
    K / (100 * δ) ≤ A := by
  have hK0 : 0 < K := by linarith
  obtain ⟨C, rfl⟩ : ∃ C, A = C * K := ⟨A / K, by field_simp⟩
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hA hK0
  have H' :
    ∀ η t : ℝ,
      0 < η →
        η ≤ 1 / 2 →
          0 < t → (1 - δ) * (1 + η) ^ 2 ≤ 1 + 4 * η ^ 2 * t + (η / t + η ^ 2) * C :=
    fun η t h1 h2 h3 => by
    refine le_of_mul_le_mul_right ?_ hK0
    linarith [H η t h1 h2 h3]
  rw [div_le_iff₀ (by positivity)]
  suffices h : 1 ≤ C * (100 * δ) by nlinarith
  rcases lt_or_ge C (1 / 32) with h | h
  · have := H' (1 / 2) (1 / 8) (by norm_num) le_rfl (by norm_num)
    norm_num at this; nlinarith
  · have hC0 : 0 < C := by linarith
    have h1 :=
      H' (1 / (64 * C)) (4 * C) (by positivity)
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) (by positivity)
    set η := 1 / (64 * C) with hη
    have e1 : η * C = 1 / 64 := by rw [hη]; field_simp
    have hη0 : 0 < η := by positivity
    have hη2 : η ≤ 1 / 2 := by rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have e2 : 4 * η ^ 2 * (4 * C) = η / 4 := by linear_combination 16 * η * e1
    have e3 : (η / (4 * C) + η ^ 2) * C = η / 4 + η / 64 :=
      by
      have : η / (4 * C) * C = η / 4 := by field_simp
      linear_combination this + η * e1
    rw [e2, e3] at h1
    have h2 : η * (95 / 64) ≤ δ * (9 / 4) := by
      nlinarith [mul_nonneg hδ.le (sub_nonneg.2 hη2),
        mul_nonneg (mul_nonneg hδ.le hη0.le) (sub_nonneg.2 hη2)]
    have h3 : C * η ≤ C * (δ * (9 / 4) * (64 / 95)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC
    nlinarith [mul_pos hC0 hδ]

/-- the boundary layer is small -/
lemma layer_vol {K η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hK : 1 ≤ K) :
    volume (Bx K \ Rin K η) ≤ ENNReal.ofReal (4 * η * K) :=
  by
  have hsub : Rin K η ∩ Bx K ⊆ Bx K := inter_subset_right
  have h1 : volume (Bx K) = ENNReal.ofReal K := by
    rw [Bx, vol_rect measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo];
    simp
  have h2 :
    volume (Ioo η (K - η) ×ℂ Ioo η (1 - η)) = ENNReal.ofReal ((K - 2 * η) * (1 - 2 * η)) :=
    by
    rw [vol_rect measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.ofReal_mul (by linarith)];
    congr 2 <;> ring
  have h3 : Ioo η (K - η) ×ℂ Ioo η (1 - η) ⊆ Bx K := fun z hz =>
    ⟨⟨hη.trans hz.1.1, by linarith [hz.1.2]⟩, hη.trans hz.2.1, by linarith [hz.2.2]⟩
  have h4 : Bx K \ Rin K η ⊆ Bx K \ (Ioo η (K - η) ×ℂ Ioo η (1 - η)) :=
    sdiff_subset_sdiff_right fun z hz =>
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  refine (measure_mono h4).trans ?_
  rw [measure_sdiff h3
      ((measurableSet_Ioo.preimage measurable_re).inter
          (measurableSet_Ioo.preimage measurable_im)).nullMeasurableSet
      (by rw [h2]; exact ENNReal.ofReal_ne_top),
    h1, h2, ← ENNReal.ofReal_sub _ (mul_nonneg (by linarith) (by linarith))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **A series law without disjoint supports** (`DL-waves.md`, Lemma 4). -/
theorem series {K δ : ℝ} {q : ℂ → ℂ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hd : DifferentiableOn ℂ q (Bx K)) (hi : InjOn q (Bx K)) {Γ 𝒢 : Set Cv}
    (hG : ENNReal.ofReal ((1 - δ) * K) ≤ pw 𝒢)
    (H :
      ∀ c ∈ 𝒢,
        ∃ s ∈ Ioo c.a c.b,
          c.γ s ∉ q '' Bx K ∧
            (∃ l ∈ Γ, Part l c ∧ l.b ≤ s) ∧
              1 ≤ ∫⁻ t in Ioo s c.b, mq q K (c.γ t) * ENNReal.ofReal ‖c.γ' t‖) :
    ENNReal.ofReal (K / (100 * δ)) ≤ pw Γ :=
  by
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv_facts hd hi
  have hK0 : 0 < K := by linarith
  refine le_pw fun σ hσ => ?_
  set A := ∫⁻ z, σ z ^ 2 with hA
  rcases eq_or_ne A ⊤ with hAt | hAt
  · rw [hAt]; exact le_top
  refine
    ENNReal.ofReal_le_of_le_toReal
      (ser_real hK hδ hδ' ENNReal.toReal_nonneg fun η t hη hη' ht => ?_)
  have hRm : MeasurableSet (Rin K η ∩ Bx K) :=
    ((measurableSet_Icc.preimage measurable_re).inter
          (measurableSet_Icc.preimage measurable_im)).inter
      isOpen_Bx.measurableSet
  have him : ∀ E, MeasurableSet E → E ⊆ Bx K → MeasurableSet (q '' E) := fun E hE hEB =>
    hE.image_of_continuousOn_injOn (hd.continuousOn.mono hEB) (hi.mono hEB)
  set G := q '' (Rin K η ∩ Bx K) with hGd
  have hGm : MeasurableSet G := him _ hRm inter_subset_right
  have hm := mq_meas hd hi
  set τ := Gᶜ.indicator σ with hτ
  have hτm : Measurable τ := hσ.1.indicator hGm.compl
  set ρ : ℂ → ℝ≥0∞ := fun z => mq q K z + ENNReal.ofReal η * τ z with hρ
  have hρm : Measurable ρ :=
    hm.add
      (hτm.const_mul _)
        -- lengths
  have len : ∀ c ∈ 𝒢, ENNReal.ofReal (1 + η) ≤ c.len ρ := fun c hc =>
    by
    obtain ⟨s, hs, hout, ⟨l, hl, hp, hls⟩, hlong⟩ := H c hc
    have e1 : ENNReal.ofReal η ≤ ∫⁻ x in Ioo c.a s, ρ (c.γ x) * ENNReal.ofReal ‖c.γ' x‖ :=
      by
      by_cases hin : ∃ r ∈ Ioo l.a l.b, c.γ r ∈ G
      · obtain ⟨r, hr, hrG⟩ := hin
        refine
          (exit_rect hd hi c (hp.1 hr) hs (hr.2.trans_le hls) hrG hout).trans
            (lintegral_mono fun x => ?_)
        gcongr; exact le_self_add
      · push Not at hin
        have e2 : ENNReal.ofReal η ≤ l.len fun z => ENNReal.ofReal η * τ z :=
          by
          have : l.len (fun z => ENNReal.ofReal η * τ z) = ENNReal.ofReal η * l.len σ :=
            by
            simp only [Cv.len, mul_assoc]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
            have h6 : l.γ x ∈ Gᶜ := by rw [hp.2 hx]; exact hin x hx
            simp only [hτ, indicator_of_mem h6]
          rw [this]; exact le_mul_of_one_le_right zero_le (hσ.2 l hl)
        have hsc : s ≤ c.b := hs.2.le
        have hp' :
          Part l
            { c with
              b := s
              lt := hs.1
              cont := c.cont.mono (Ioo_subset_Ioo_right hsc)
              der := fun x hx => c.der x ⟨⟨hx.1.1, hx.1.2.trans hs.2⟩, hx.2⟩ } :=
          ⟨fun x hx => ⟨(hp.1 hx).1, hx.2.trans_le hls⟩, hp.2⟩
        refine e2.trans ((hp'.len_le _).trans (lintegral_mono fun x => ?_))
        change _ * _ ≤ _ * _
        gcongr; exact le_add_self
    have e3 : (1 : ℝ≥0∞) ≤ ∫⁻ x in Ioo s c.b, ρ (c.γ x) * ENNReal.ofReal ‖c.γ' x‖ :=
      hlong.trans (lintegral_mono fun x => by gcongr; exact le_self_add)
    have e4 : Disjoint (Ioo c.a s) (Ioo s c.b) :=
      Set.disjoint_left.2 fun x hx hx' => lt_asymm hx.2 hx'.1
    rw [add_comm, ENNReal.ofReal_add hη.le zero_le_one, ENNReal.ofReal_one]
    refine (add_le_add e1 e3).trans ?_
    rw [← lintegral_union measurableSet_Ioo e4]
    exact
      lintegral_mono_set
        (union_subset (Ioo_subset_Ioo_right hs.2.le) (Ioo_subset_Ioo_left hs.1.le))
          -- the width
  have w1 : pw 𝒢 * ENNReal.ofReal ((1 + η) ^ 2) ≤ ∫⁻ z, ρ z ^ 2 :=
    by
    have hp : 0 < 1 + η := by linarith
    have ad : Adm (fun z => ENNReal.ofReal (1 + η)⁻¹ * ρ z) 𝒢 :=
      ⟨hρm.const_mul _, fun c hc =>
        by
        have :
          c.len (fun z => ENNReal.ofReal (1 + η)⁻¹ * ρ z) =
            ENNReal.ofReal (1 + η)⁻¹ * c.len ρ :=
          by
          simp only [Cv.len, mul_assoc]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        rw [this]
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (len c hc) _)
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne',
          ENNReal.ofReal_one]⟩
    have h6 := pw_le ad
    simp only [mul_pow] at h6
    rw [lintegral_const_mul' _ _ (by simp)] at h6
    calc
      _ ≤ (ENNReal.ofReal (1 + η)⁻¹ ^ 2 * ∫⁻ z, ρ z ^ 2) * ENNReal.ofReal ((1 + η) ^ 2) :=
        by gcongr
      _ = (ENNReal.ofReal (1 + η)⁻¹ ^ 2 * ENNReal.ofReal ((1 + η) ^ 2)) * ∫⁻ z, ρ z ^ 2 :=
        by ring
      _ = _ := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ←
          mul_pow, inv_mul_cancel₀ hp.ne'];
        simp
          -- the area
  set O := q '' (Bx K \ (Rin K η ∩ Bx K)) with hO
  have hOm : MeasurableSet O := him _ (isOpen_Bx.measurableSet.diff hRm) sdiff_subset
  have a0 :
    ∀ E,
      MeasurableSet E →
        E ⊆ Bx K → ∫⁻ z, (q '' E).indicator (fun z => mq q K z ^ 2) z ≤ volume E :=
    fun E hE hEB => by rw [lintegral_indicator (him E hE hEB)]; exact mq_area hd hi hE hEB
  have pt :
    ∀ z,
      ρ z ^ 2 ≤
        (q '' Bx K).indicator (fun z => mq q K z ^ 2) z +
            ENNReal.ofReal (η * t) * O.indicator (fun z => mq q K z ^ 2) z +
          ENNReal.ofReal (η / t + η ^ 2) * σ z ^ 2 :=
    fun z => by
    have hτσ : τ z ≤ σ z := indicator_le_self _ _ _
    by_cases hz : z ∈ q '' Bx K
    · rw [indicator_of_mem hz]
      by_cases hzG : z ∈ G
      · have : ρ z = mq q K z := by simp [hρ, hτ, hzG]
        rw [this, add_assoc]; exact le_self_add
      · have hzO : z ∈ O := by
          obtain ⟨y, hy, rfl⟩ := hz
          exact ⟨y, ⟨hy, fun h => hzG ⟨y, h, rfl⟩⟩, rfl⟩
        rw [indicator_of_mem hzO]
        refine (sq_split hη ht).trans ?_
        gcongr
    · have : mq q K z = 0 := indicator_of_notMem hz _
      refine le_trans ?_ le_add_self
      simp only [hρ, this, zero_add]
      rw [mul_pow, ← ENNReal.ofReal_pow hη.le]
      gcongr
      have : 0 ≤ η / t := by positivity
      linarith
  have w2 :
    ∫⁻ z, ρ z ^ 2 ≤
      ENNReal.ofReal K + ENNReal.ofReal (η * t) * ENNReal.ofReal (4 * η * K) +
        ENNReal.ofReal (η / t + η ^ 2) * A :=
    by
    refine (lintegral_mono pt).trans ?_
    have m1 : ∀ E, MeasurableSet E → Measurable (E.indicator fun z => mq q K z ^ 2) :=
      fun E hE => (hm.pow_const 2).indicator hE
    have m2 := m1 _ (him _ isOpen_Bx.measurableSet Subset.rfl)
    have m3 :
      Measurable fun z =>
        (q '' Bx K).indicator (fun z => mq q K z ^ 2) z +
          ENNReal.ofReal (η * t) * O.indicator (fun z => mq q K z ^ 2) z :=
      m2.add ((m1 _ hOm).const_mul _)
    rw [lintegral_add_left m3, lintegral_add_left m2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    · refine (a0 _ isOpen_Bx.measurableSet Subset.rfl).trans (le_of_eq ?_)
      rw [Bx, vol_rect measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo,
        Real.volume_Ioo];
      simp
    · refine (a0 _ (isOpen_Bx.measurableSet.diff hRm) sdiff_subset).trans ?_
      rw [sdiff_inter_self_eq_sdiff]
      exact layer_vol hη hη' hK
  have w3 :
    ENNReal.ofReal ((1 - δ) * K * (1 + η) ^ 2) ≤
      ENNReal.ofReal (K + η * t * (4 * η * K) + (η / t + η ^ 2) * A.toReal) :=
    by
    rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) hK0.le),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hK0.le (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ η * t),
      ENNReal.ofReal_mul (by positivity : 0 ≤ η / t + η ^ 2), ENNReal.ofReal_toReal hAt]
    exact ((mul_le_mul_left hG _).trans w1).trans w2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 w3

end MLC.Wv
